(* Trusted full-session state/search orchestration for individual targets.
   Ordered heuristics follow albertqjiang/draft_sketch_prove commit 647aa65.
   See ../UPSTREAM_LICENSE.txt for attribution. *)
structure DSP_Native =
struct

exception Failure of string * string;
exception Candidate_Timeout of Time.time;
exception Terminal_Timeout of Time.time;
val allowed = space_explode " "
  "proof qed by apply apply_end done prefer defer back supply using unfolding have show thus hence assume presume fix obtain guess let note from with then next case moreover ultimately also finally interpret include including write consider define subgoal { } . ..";

(* Token.source_of is compact internal text with DEL padding for removed
   delimiters. Token.unparse restores executable strings/cartouches and comments. *)
fun source_text span = implode (map Token.unparse span);
fun goal_of state = #goal (Proof.goal (Toplevel.proof_of state));
fun subgoal_count state = Thm.nprems_of (goal_of state);
fun has_pair_binder state =
  member (op =) (Term.add_const_names (Thm.prop_of (goal_of state)) [])
    \<^const_name>\<open>Product_Type.prod.case_prod\<close>;
fun closes_obligation saved next =
  not (Toplevel.is_proof next) orelse Toplevel.proof_level next < Toplevel.proof_level saved;

fun fail category message = raise Failure (category, message);

(* Isabelle raises Interrupt_Breakdown for an interrupt that is neither a stop nor a timeout, for instance if a
   method has used up the memory or the stack. The error of a command and those of parallel tasks contain it. *)
fun is_breakdown (Runtime.EXCURSION_FAIL (exn, _)) = is_breakdown exn
  | is_breakdown exn =
      (case Par_Exn.dest exn of
        SOME exns => exists is_breakdown exns
      | NONE => Exn.is_interrupt_breakdown exn);

(* A theorem that has more breakdowns than this has a real problem, for example with the memory. *)
val breakdown_limit = 2;

(* Isabelle ignores sub-millisecond timeouts: never turn an almost exhausted
   whole-target budget into an unbounded operation. *)
fun checked_timeout seconds f arg =
  let val timeout = Time.fromReal seconds
  in if seconds <= 0.0 orelse Timeout.ignored timeout then
       fail "timeout" "native budget below Isabelle's one-millisecond timeout resolution"
     else Timeout.apply timeout f arg
  end;

(* Optional methods run transactionally from the saved proof state. A local
   timeout rejects only that candidate; structural source commands still use
   checked_timeout and abort. Only Timeout.TIMEOUT is converted: external
   interrupts and an exhausted whole-target budget must never become retries. *)
fun candidate_timeout remaining seconds f arg =
  let val budget = Real.min (seconds, remaining ())
  in checked_timeout budget f arg
    handle Timeout.TIMEOUT elapsed =>
      if remaining () < 0.001 then fail "timeout" "whole-target deadline exceeded"
      else raise Candidate_Timeout elapsed
  end;

(* A terminal by method is also transactional. Keep its timeout distinct from
   optional candidates and catch it only at the proof_step repair boundary. *)
fun terminal_timeout remaining seconds f arg =
  candidate_timeout remaining seconds f arg
    handle Candidate_Timeout elapsed => raise Terminal_Timeout elapsed;

fun take_proper 0 toks = ([], toks)
  | take_proper _ [] = ([], [])
  | take_proper n (tok :: toks) =
      take_proper (if Token.is_proper tok then n - 1 else n) toks |>> cons tok;

(* The methods of `by m1 m2` as separate apply commands. *)
fun apply_commands span =
  let
    val (_, methods) = take_proper 1 span;
    val proper = filter Token.is_proper methods;
    val (_, rest) = Scan.finite Token.stopper Method.parse proper;
    val (first, second) = take_proper (length proper - length rest) methods;
  in map (fn toks => "apply" ^ source_text toks) (first :: (if null rest then [] else [second])) end;

(* Avoid known optional candidates whose methods/facts are absent from imports.
   Source commands are never filtered; missing source names remain errors. *)
fun heuristic_available state command =
  let
    val ctxt = Toplevel.context_of state;
    val (methods, facts) =
      (case command of
        "by sos" => (["sos"], [])
      | "by real_asymp" => (["real_asymp"], [])
      | "by (simp only: case_prod_beta' norm_sum)" => ([], ["case_prod_beta'", "norm_sum"])
      | "by (simp only: norm_scaleR; metis abs_of_nonneg mult_right_mono mult.commute)" =>
          ([], ["norm_scaleR", "abs_of_nonneg", "mult_right_mono", "mult.commute"])
      | _ => ([], []));
  in forall (fn name => can (Method.check_name ctxt) (name, Position.none)) methods andalso
     forall (can (Proof_Context.get_thms ctxt)) facts end;

(* Inspect decoded Isabelle names, not their surface spelling. Quoting or
   qualifying a method must not bypass the no-ML/no-admission policy. *)
fun check_proof_tokens span =
  let
    val forbidden = space_explode " "
      "tactic raw_tactic Skip_Proof skip_proof cheat quick_and_dirty smt_oracle";
    fun check token =
      if member (op =) [Token.Ident, Token.Long_Ident, Token.String] (Token.kind_of token)
         andalso Long_Name.is_identifier (Token.content_of token)
         andalso member (op =) forbidden (Long_Name.base_name (Token.content_of token))
      then fail "rejected_proof" ("forbidden proof method or setting: " ^ Token.content_of token)
      else ();
  in List.app check span end;

(* Reject a copy of a theory already loaded through a parent/import, before
   duplicate declarations or inherited target facts can affect the prefix. *)
fun check_imported_target driver_theory name =
  if exists (fn thy => Context.theory_base_name thy = name) (Theory.ancestors_of driver_theory)
  then fail "context_error"
    ("selected target theory is already inherited from the parent/imports: " ^ name)
  else ();

(* Whitespace/comments between reconstructed commands produce <ignored>
   transitions, not an empty command name. Never broaden the command allowlist
   to malformed or arbitrary outer syntax. *)
fun check_reconstruction_transition tr =
  if Toplevel.is_ignored tr orelse
     member (op =) ["using", "unfolding", "by", "apply", "prefer", "done"] (Toplevel.name_of tr)
  then ()
  else fail "missing_reconstruction"
    ("unsafe reconstructed command: " ^ quote (Toplevel.name_of tr));

fun elem name attrs body = XML.Elem ((name, attrs), body);
fun clean value = XML.content_of (YXML.parse_body value);
fun text name value = elem name [] [XML.Text (clean value)];
(* Retry only ordinary terminal-method failure. Parse/name/type errors, rejected
   commands, interrupts and Isar structural errors remain fatal. Local terminal
   timeouts take the separate typed Terminal_Timeout path, never text matching. *)
fun recoverable_terminal_error message =
  exists (fn prefix => String.isPrefix prefix (clean message))
    ["Failed to apply initial proof method", "Failed to apply terminal proof method",
     "Failed to finish proof"];
fun attr attrs name =
  (case AList.lookup (op =) attrs name of SOME s => s | NONE => fail "protocol_error" ("missing " ^ name));
fun optional_child nodes name =
  (case filter (fn XML.Elem ((n, _), _) => n = name | _ => false) nodes of
    [] => NONE
  | [XML.Elem (_, body)] => SOME body
  | _ => fail "protocol_error" ("repeated field " ^ name));
fun child nodes name =
  (case optional_child nodes name of SOME body => body
  | NONE => fail "protocol_error" ("missing field " ^ name));
fun value nodes name = XML.content_of (child nodes name);
fun values nodes name = map (fn XML.Elem (("item", _), body) => XML.content_of body
  | _ => fail "protocol_error" "bad item") (child nodes name);
fun number nodes name =
  (case Real.fromString (value nodes name) of SOME n => n | NONE => fail "protocol_error" ("bad " ^ name));
fun integer nodes name =
  (case Int.fromString (value nodes name) of SOME n => n | NONE => fail "protocol_error" ("bad " ^ name));

(* A fresh theory must use its job's source directory. Theory.begin_theory
   alone inherits the first parent's master directory (the infrastructure heap),
   which makes relative ML_file loads fail even when their files are staged. *)
fun begin_context_theory driver_theory prefix =
  let
    val header = Thy_Header.read Position.none prefix;
    val (name, pos) = #name header;
    val directory = Resources.master_directory driver_theory;
    val source: Resources.thy =
      {name = {node = Path.implode (directory + Path.basic (name ^ ".thy")),
               master_dir = directory, theory = name},
       pos = pos, imports = [], options = [], keywords = #keywords header,
       condition_bad = (false, ""), errors = [], initiators = []};
  in Resources.begin_theory source (Theory.parents_of driver_theory) end;

(* Resolve named static facts at the target boundary. Fact names are data and
   never become Isar commands, attributes, literal propositions, or ML code. *)
fun inspect_fact ctxt forbidden requested =
  let
    val generic = Context.Proof ctxt;
    val print_ctxt = ctxt |> Config.put Printer.show_types true |> Config.put Printer.show_sorts true;
    fun excluded name = member (op =) forbidden (Long_Name.base_name name);
    fun row status name scope propositions =
      elem "fact" [("requested", requested), ("status", status), ("name", name), ("scope", scope)]
        (map (text "proposition") propositions);
    fun skipped status = row status "" "" [];
    fun resolve (scope, table) =
      Option.map (fn name => (scope, table, name))
        (try (Facts.check generic table) (requested, Position.none));
  in
    if excluded requested then skipped "excluded"
    else
      (case get_first resolve
          [("local", Proof_Context.facts_of ctxt),
           ("global", Global_Theory.facts_of (Proof_Context.theory_of ctxt))] of
        NONE => skipped "not_resolved"
      | SOME (scope, table, name) =>
          if excluded name then skipped "excluded"
          else if Facts.is_dynamic table name then skipped "dynamic"
          else
            (case Facts.lookup generic table name of
              NONE => skipped "not_resolved"
            | SOME {thms, ...} =>
                if null thms then skipped "not_resolved"
                else if exists (excluded o #1 o Thm.get_name_hint) thms then skipped "excluded"
                else if length thms > 32 then skipped "signature_too_large"
                else
                  let val propositions = map (clean o Thm.string_of_thm print_ctxt) thms
                  in if fold (fn prop => fn n => n + size prop) propositions 0 > 6000
                     then skipped "signature_too_large"
                     else row "resolved" name scope propositions end))
  end;

fun proof_state_fields state =
  let
    val proof = Toplevel.proof_of state;
    val {context, facts, goal} = Proof.goal proof;
    val ctxt = Config.put Printer.show_types true context;
    (* Between the steps of a block these are the goals of the block. Its facts are not chained to the next step. *)
    val chained =
      if can Proof.assert_backward proof then facts else these (try (Proof.the_facts o Proof.assert_chain) proof);
    fun items name render values = elem name [] (map (text "item" o render) values);
  in
    [items "goals" (Syntax.string_of_term ctxt) (take 8 (Thm.prems_of goal)),
     items "chained_facts" (Thm.string_of_thm ctxt) (take 24 chained)]
  end;

fun command_fields span =
  let val line = get_first (fn tok =>
    if Token.is_proper tok then Position.line_of (Token.pos_of tok) else NONE) span
  in [text "line" (the_default "" (Option.map string_of_int line)), text "command" (source_text span)] end;

fun command_name span = (case filter Token.is_proper span of [] => "" | tok :: _ => Token.content_of tok);
fun proves_goal state = can (Proof.assert_backward o Toplevel.proof_of) state;

(* The steps that prove a goal, up to their by, done or qed, and the steps after them. The first part is
   empty if the steps do not begin with such a proof. *)
fun split_proof steps =
  let
    fun go _ _ [] = NONE
      | go depth proof (span :: rest) =
          let
            val name = command_name span;
            val depth' = if name = "proof" then depth + 1 else if name = "qed" then depth - 1 else depth;
            val more = (rev (span :: proof), rest);
          in
            if depth' = 0 andalso member (op =) ["by", "done", "qed", ".", "..", "sledgehammer"] name then SOME more
            else if depth' > 0 orelse
              member (op =) ["", "using", "unfolding", "supply", "apply", "defer", "prefer", "back"] name
            then go depth' (span :: proof) rest
            else NONE
          end;
  in the_default ([], steps) (go 0 [] steps) end;

(* What a model can replace when Isabelle rejects a step: the step, a proof that still serves a corrected
   version of it, and the rest. A step that should prove the goal of the state goes with all steps of that
   proof. It is empty if the Sketch has no proof there. Any other step is a command of a block. *)
fun rejected_step state span rest =
  if proves_goal state then
    let val (proof, after) = split_proof (span :: rest) in (proof, [], after) end
  else if member (op =) ["have", "hence", "show", "thus", "obtain", "consider", "interpret"] (command_name span)
  then let val (proof, after) = split_proof rest in ([span], proof, after) end
  else ([span], [], rest);

(* The patch boundary is the original obligation before any search transformations. *)
fun completion_site state state_fields before_text span (step, own_proof, after) =
  let val source = implode o map source_text in
    elem "completion_site" []
      ([hd (command_fields span), text "command" (source step),
        text "step_kind" (if proves_goal state then "proof" else "command"),
        text "proof_before" before_text, text "own_proof" (source own_proof), text "proof_after" (source after)]
       @ state_fields)
  end;

fun run driver_theory request_file result_file =
  let
    val (attrs, nodes) =
      (case XML.parse (File.read (Path.explode request_file)) of
        XML.Elem (("dsp_request", attrs), nodes) => (attrs, nodes)
      | _ => fail "protocol_error" "bad request root");
    val _ = if attr attrs "schema" = "dsp_native_request_v1" then ()
            else fail "protocol_error" "unsupported request version";
    val id = attr attrs "request_id";
    val digest = attr attrs "input_sha256";
    val action = attr attrs "action";
    val _ = if member (op =) ["context", "search", "inspect_facts", "complete"] action
            then () else fail "protocol_error" "bad action";
    (* Only search_steps on the suffix can emit a new site during completion.
       It runs after local_proof has accepted the patch. *)
    val capture_site =
      (action = "search" orelse
       (action = "complete" andalso is_some (optional_child nodes "completion_prefix"))) andalso
      Option.map XML.content_of (optional_child nodes "capture_completion_site") = SOME "true";
    val failed_site = Unsynchronized.ref (NONE: XML.tree option);
    val patch_feedback = Unsynchronized.ref (NONE: XML.tree option);
    val attempts = Unsynchronized.ref ([]: XML.tree list);
    val inspected = Unsynchronized.ref ([]: XML.tree list);
    val settings = Unsynchronized.ref ([]: (string * string) list);
    val serial = Unsynchronized.ref 0;
    val state_serial = Unsynchronized.ref 0;
    val target_closed = Unsynchronized.ref false;
    val reconstructed = Unsynchronized.ref "";
    val stage = Unsynchronized.ref "context_error";
    val timer = Timer.startRealTimer ();
    (* From outside the job ends at this time without a result. End before that, so that the site of an open
       gap and all that is known about it are not lost. *)
    val whole_budget =
      let val budget = Real.min (number nodes "remaining_s", number nodes "expires_at" - Time.toReal (Time.now ()))
      in budget - Real.min (10.0, 0.1 * budget) end;
    val step_budget = number nodes "step_timeout_s";
    val context_budget = number nodes "context_step_timeout_s";
    val reconstruction_limit =
      (case optional_child nodes "reconstruction_timeout_s" of
        NONE => SOME step_budget
      | SOME [] => NONE
      | SOME _ => SOME (number nodes "reconstruction_timeout_s"));
    val hammer_timeout = number nodes "hammer_timeout_s";
    (* The optional steps before Sledgehammer leave it this much time, with a reconstruction. *)
    val hammer_reserve = hammer_timeout + step_budget + the_default step_budget reconstruction_limit;
    val last_error = Unsynchronized.ref "";
    (* For the search a breakdown is like a method that fails, so it goes on with the next one. *)
    val breakdowns = Unsynchronized.ref 0;
    fun may_go_on () = !breakdowns <= breakdown_limit;
    (* A breakdown in the context keeps the category of the context. *)
    fun breakdown_category () = if !stage = "sketch_step_failure" then "interrupt_breakdown" else !stage;
    fun fail_breakdown () =
      fail (breakdown_category ())
        ("Isabelle broke off this step (Interrupt_Breakdown), for example because its memory or stack was full" ^
         (if may_go_on () then "" else "; the search ended after " ^ string_of_int (!breakdowns) ^ " breakdowns"));
    fun note_breakdown () =
      (breakdowns := !breakdowns + 1; if may_go_on () then () else fail_breakdown ());
    (* A method that helps at all usually does so at once. Only those that need longer get a second try,
       after the search for fitting facts. *)
    val quick_limit = 0.05 * step_budget;
    val slow_limit = 0.2 * step_budget;
    (* The facts that were there before the proof began. *)
    val outer_facts = Unsynchronized.ref ([]: Facts.T list);
    (* The same facts, prepared for the search. This takes about a second, so do it once for a proof. *)
    val outer_library = Unsynchronized.ref (Lazy.value DSP_Rules.empty_library);
    fun library_of ctxt = DSP_Rules.extend ctxt (!outer_facts) (Lazy.force (!outer_library));
    (* The assumptions named "that" which an obtain hides, with the proof level of the obtain. *)
    val hidden_that = Unsynchronized.ref ([]: (int * thm list) list);
    (* A claim can leave its type open. It then says more than intended and often has no proof, but
       the printed goal does not show it. Name the type variables that the target does not have. *)
    val target_context = Unsynchronized.ref (NONE: Proof.context option);
    fun open_types state =
      (case !target_context of
        SOME ctxt => Term.add_tfree_names (Thm.prop_of (goal_of state)) []
          |> filter (fn a => is_none (Variable.def_sort ctxt (a, ~1)))
      | NONE => []);
    (* The number types that the target speaks about, and the open types of the claims around a gap for
       which there is a version with one of these number types, each with the proof level of the claim. *)
    val target_numbers = Unsynchronized.ref ([]: string list);
    val typed_later = Unsynchronized.ref ([]: (int * string) list);
    fun note_open_types state =
      (case open_types state of
        [] => I
      | names => map (fn ("goal_before_search", goal) =>
            ("goal_before_search", goal ^ "\nopen type: " ^ commas names ^ " (the target does not have it)")
          | setting => setting));
    fun remaining () = whole_budget - Time.toReal (Timer.checkRealTimer timer);
    fun reconstruction_budget () =
      (case reconstruction_limit of NONE => remaining () | SOME limit => limit);
    (* What a model needs that goes on from a state. The search for library facts takes some seconds, so it
       must leave the most of the time. *)
    fun completion_state state =
      let
        val proof = Toplevel.proof_of state;
        val ctxt = Proof.context_of proof;
        fun items name values = elem name [] (map (text "item") values);
        fun with_name (name, prop) =
          if String.isPrefix Symbol.open_ name then name else name ^ ": " ^ Syntax.string_of_term ctxt prop;
        val own = DSP_Rules.cited_facts ctxt (!outer_facts) (the (!target_context));
        val seconds = Real.min (step_budget, 0.25 * remaining ());
        val close =
          if seconds < 1.0 then []
          else these (DSP_Rules.within seconds (fn () =>
            SOME (DSP_Sledgehammer.close_facts (library_of ctxt) (map #2 own) proof)) ());
      in
        proof_state_fields state @
        [items "open_types" (open_types state),
         items "variables" (map (fn (x, T) => x ^ " :: " ^ Syntax.string_of_typ ctxt T) (DSP_Rules.variables ctxt)),
         items "local_facts" (map with_name own),
         items "library_facts" (map with_name close)]
      end;
    fun state_fields state =
      (case try completion_state state of
        SOME fields => fields
      | NONE => the_default [] (try proof_state_fields state));
    fun bounded seconds f arg =
      let val budget = Real.min (seconds, remaining ())
      in if budget <= 0.0 then fail "timeout" "whole-target deadline exceeded"
         else checked_timeout budget f arg end;
    fun init () =
      {skip_theory = false,
       theory = begin_context_theory driver_theory (value nodes "prefix")};
    fun spans_at pos state source =
      let
        val thy = if Toplevel.is_toplevel state then driver_theory else Toplevel.theory_of state;
        val keywords = Thy_Header.get_keywords thy;
      in Token.explode keywords pos source
         |> Outer_Syntax.parse_spans (Keyword.command_kind keywords)
         |> map Command_Span.content end;
    val spans = spans_at Position.start;
    fun transition state span =
      let val thy = if Toplevel.is_toplevel state then driver_theory else Toplevel.theory_of state
      in Outer_Syntax.parse_span thy init span end;
    fun record_attempt mode command line source_state duration success error_message extra_attrs =
      let
        val _ = serial := !serial + 1;
        val row = elem "attempt"
          ([("mode", mode), ("success", Bool.toString success), ("index", string_of_int (!serial)),
            ("line", string_of_int line), ("source_state", string_of_int source_state),
            ("duration_seconds", Time.toString duration)] @ extra_attrs)
          [text "command" command, text "error" error_message];
      in attempts := row :: !attempts end;
    fun attempt mode command line execute =
      let
        val started = Timer.startRealTimer ();
        val source_state = !state_serial;
        val result = Exn.capture execute ();
        val success = (case result of Exn.Res _ => true | _ => false);
        val error_message = (case result of
            Exn.Exn (Candidate_Timeout elapsed) => Timeout.message elapsed
          | Exn.Exn (Terminal_Timeout elapsed) => Timeout.message elapsed
          | Exn.Exn exn => Runtime.exn_message exn | _ => "");
        val timeout_attrs = (case result of
            Exn.Exn (Candidate_Timeout _) => [("timeout_scope", "candidate")]
          | Exn.Exn (Terminal_Timeout _) => [("timeout_scope", "terminal_method")]
          | Exn.Exn DSP_Sledgehammer.Hammer_Timeout => [("timeout_scope", "hammer")]
          | Exn.Exn (Timeout.TIMEOUT _) => [("timeout_scope", "operation")]
          | Exn.Exn (Failure ("timeout", _)) => [("timeout_scope", "target")]
          | _ => []);
        val _ = last_error := error_message;
        val _ = record_attempt mode command line source_state (Timer.checkRealTimer started)
          success error_message timeout_attrs;
      in
        (case result of
          Exn.Res state => SOME state
        | Exn.Exn (Candidate_Timeout _) => NONE
        | Exn.Exn (exn as Terminal_Timeout _) => Exn.reraise exn
        | Exn.Exn (Failure ("timeout", message)) => fail "timeout" message
        | Exn.Exn (Timeout.TIMEOUT _) => fail "timeout" "native operation timed out; isolated job aborted"
        | Exn.Exn DSP_Sledgehammer.Hammer_Timeout => fail "timeout" "native Sledgehammer timed out"
        | Exn.Exn (DSP_Sledgehammer.No_Reconstruction message) => fail "missing_reconstruction" message
        | Exn.Exn exn =>
            if is_breakdown exn then
              (note_breakdown ();
               (* The others are commands of the source, and Sledgehammer, which other searches follow. *)
               if member (op =) ["normalization", "facts", "reconstruction", "remaining_goals", "simplification"] mode
               then NONE else fail_breakdown ())
            else if Exn.is_interrupt exn then Exn.reraise exn else NONE)
      end;
    fun execute mode state span =
      let
        val tr = transition state span;
        val command = source_text span;
        val line = the_default 1 (Position.line_of (Toplevel.pos_of tr));
        val run_command =
          if mode = "search" andalso Toplevel.name_of tr = "by" andalso Toplevel.is_proof state
          then terminal_timeout remaining step_budget
          else if mode = "completion" andalso
             member (op =) ["by", "apply", "apply_end", "proof", "qed", "done"] (Toplevel.name_of tr)
          then bounded (reconstruction_budget ())
          else bounded (if mode = "context" then context_budget else step_budget);
        (* A show that fits no goal fails only when its proof ends, after a search that cannot help. As in the
           editor, Isabelle can check it at once. *)
        val run = Toplevel.command_exception tr
          |> (mode <> "context" andalso member (op =) ["show", "thus"] (Toplevel.name_of tr)) ? Interactive.setmp true;
      in
        (case attempt mode command line (fn () => run_command run state) of
          SOME next => (state_serial := !state_serial + 1; next)
        | NONE => fail (!stage) ("failed command: " ^ command ^ "\n" ^ !last_error))
      end;
    fun execute_text mode state source = fold (fn span => fn st => execute mode st span) (spans state source) state;
    fun ensure_real state =
      if Toplevel.is_skipped state orelse Toplevel.is_skipped_proof state
      then fail "rejected_proof" "skipped target/intermediate proof" else state;
    fun apply_candidate mode seconds allow_partial saved proof =
      let
        val level = Toplevel.proof_level saved;
        fun step span st =
          let
            val _ = check_proof_tokens span;
            val tr = transition st span;
            val _ = check_reconstruction_transition tr;
          in ensure_real (Toplevel.command_exception tr st) end;
        val next = candidate_timeout remaining seconds
          (fn () => fold step (spans saved proof) saved) ();
        (* Only the fixed normalization below may retain a changed goal with
           the same subgoal count. Heuristics must still close it; ordinary
           reconstructions must still strictly reduce the pending obligations. *)
        fun changed limit = Toplevel.is_proof next andalso
          Toplevel.proof_level next = level andalso subgoal_count next <= limit andalso
          not (Thm.eq_thm_prop (goal_of saved, goal_of next));
        val normalized = mode = "normalization" andalso changed (subgoal_count saved);
        (* A method that split its goal into many has not brought the proof closer. *)
        val reduced = member (op =) ["remaining_goals", "simplification"] mode andalso changed 4;
        val progress = closes_obligation saved next orelse normalized orelse reduced orelse
          (allow_partial andalso Toplevel.is_proof next andalso
           Toplevel.proof_level next = level andalso subgoal_count next < subgoal_count saved);
        val _ = if progress then ()
                else fail "incomplete_obligation" "candidate made no permitted progress on the pending obligation";
      in next end;
    fun candidate mode allow_partial saved proof =
      let val seconds = if mode = "reconstruction" then reconstruction_budget () else step_budget
      in attempt mode proof 0 (fn () => apply_candidate mode seconds allow_partial saved proof) end;
    fun choose mode allow_partial state =
      get_first (fn proof => Option.map (pair proof) (candidate mode allow_partial state proof));
    (* The fixed methods, on all threads at the same time: the first that closes the obligation, and
       those that needed more time. *)
    fun fixed_methods seconds state commands =
      let
        val source_state = !state_serial;
        val finished = Synchronized.var "DSP_Native.finished" ([]: (string * Time.time * exn option) list);
        fun run command =
          let
            val timer = Timer.startRealTimer ();
            val result = Exn.capture (apply_candidate "heuristic" seconds false state) command;
            fun finish problem =
              Synchronized.change finished (cons (command, Timer.checkRealTimer timer, problem));
          in
            (case result of
              Exn.Res next => (finish NONE; SOME (command, next))
            | Exn.Exn (exn as Failure ("timeout", _)) => Exn.reraise exn
            | Exn.Exn exn =>
                if Exn.is_interrupt exn andalso not (is_breakdown exn) then Exn.reraise exn
                else (finish (SOME exn); NONE))
          end;
        val selected = Par_List.get_some run commands;
        val results = rev (Synchronized.value finished);
        val _ = results |> List.app (fn (command, duration, problem) =>
          (case problem of
            NONE => record_attempt "heuristic" command 0 source_state duration true "" []
          | SOME (Candidate_Timeout elapsed) =>
              record_attempt "heuristic" command 0 source_state duration false (Timeout.message elapsed)
                [("timeout_scope", "candidate")]
          | SOME exn =>
              record_attempt "heuristic" command 0 source_state duration false (Runtime.exn_message exn) []));
        (* The methods share the memory, so what happens in one round counts once. *)
        val _ =
          if is_none selected andalso exists (fn (_, _, SOME exn) => is_breakdown exn | _ => false) results
          then note_breakdown () else ();
        val late = map_filter (fn (command, _, SOME (Candidate_Timeout _)) => SOME command | _ => NONE) results;
      in (selected, late) end;
    fun normalize_for_hammer state =
      if has_pair_binder state then
        (* Use the kernel-checked apply command, and retain it in the final proof.
           This changes only pair syntax; scalar norms are intentionally untouched.
           apply also consumes chained facts normally, without losing their premises. *)
        choose "normalization" false state ["apply (simp only: case_prod_beta')"]
      else NONE;
    (* Searches for a proof from facts that fit the goal (dsp_rules.ML). They do not change the state. The
       proof that one of them finds then runs like one from Sledgehammer. *)
    fun facts_step state searches =
      let
        (* The searches take the chained facts as premises, and "-" makes them premises. *)
        fun proof methods =
          (if subgoal_count state = 1 then "by - (" else "apply -\napply (") ^ commas methods ^ ")";
        fun search (description, find) =
          let
            val found = Unsynchronized.ref (NONE: string option);
            fun run () = Option.map proof (find ());
            val _ = attempt "facts" description 0 (fn () =>
              (found := candidate_timeout remaining (2.0 * step_budget) run ();
               if is_some (!found) then state else error "Found no proof"));
          in Option.mapPartial (fn proof => choose "reconstruction" true state [proof]) (!found) end;
      in get_first search searches end;
    fun hammer_step seconds cited state =
      let
        (* After its own timeout Sledgehammer starts no prover, but it can still be replaying a
           proof. It tries over twenty methods, so this is enough for one proof with four threads. *)
        val limit = seconds + 6.0 * number nodes "preplay_timeout_s";
        val proof = Toplevel.proof_of state;
        val ctxt = Proof.context_of proof;
        val hints = map (Facts.named o #1) cited @ these (try (DSP_Rules.hints ctxt (library_of ctxt)) proof);
        fun run minimize stop_at_first =
          let
            val config = {provers = values nodes "provers",
                          hammer_timeout = seconds,
                          preplay_timeout = number nodes "preplay_timeout_s",
                          time_limit = limit, stop_at_first = stop_at_first, minimize = minimize,
                          hints = hints};
            val returned = Unsynchronized.ref
              (NONE: {candidates: string list, settings: (string * string) list} option);
            fun search () = attempt "hammer" "native Sledgehammer" 0 (fn () =>
              (returned := SOME (bounded (limit + 10.0)
                  (DSP_Sledgehammer.search
                    (fn params => settings := note_open_types state params) config) state); state));
          in
            (case (Exn.capture search (), !returned) of
              (Exn.Res (SOME _), SOME {candidates, settings = found}) =>
                (settings := note_open_types state found;
                 (* Isabelle emits apply, not by, when more than one subgoal
                    remains. Accept only strict progress, then solve the rest;
                    the placeholder succeeds only when its entire obligation closes. *)
                 case choose "reconstruction" true state candidates of
                   SOME selected => selected
                 | NONE =>
                     (* The proof that ended the search does not run here: look for all others. *)
                     if not minimize then run true false
                     else fail "missing_reconstruction" "all native reconstructions failed to make progress")
            | (Exn.Exn (exn as Failure ("missing_reconstruction", _)), _) =>
                (* The provers have found proofs, but with too many facts for a replay. *)
                if not minimize andalso AList.lookup (op =) (!settings) "native_outcome" = SOME "some"
                then run true true else Exn.reraise exn
            | (Exn.Exn exn, _) => Exn.reraise exn
            | _ => fail "hammer_failure" "native Sledgehammer returned no executable reconstruction")
          end;
      in run false true end;
    (* The provers do not split a goal, and they are weak on definitions of functions. What auto leaves
       can be easier for them. *)
    fun simplify state =
      let
        val ctxt = Toplevel.context_of state;
        val goal = Logic.get_goal (Thm.prop_of (goal_of state)) 1;
        val names = map #1 (DSP_Rules.definitions_for ctxt (library_of ctxt) DSP_Rules.Everything goal);
        val definitions = space_implode " " names;
      in
        choose "simplification" false state
          (if null names then ["apply auto"]
           else ["apply (auto simp: " ^ definitions ^ ")", "apply (unfold " ^ definitions ^ ")", "apply auto"])
      end;
    (* Close the obligation of a state. The cited facts are those that a failed method names. If nothing
       works, a second round starts from what auto leaves of the goal. *)
    fun gap second_round cited initial =
      let
        val _ = Proof.assert_backward (Toplevel.proof_of initial);
        val (fitting_facts, methods) =
          List.partition (fn name => name = "fitting facts") (values nodes "heuristics");
        (* With little time left, most of it is for Sledgehammer. Fast methods come first even then. *)
        fun time_for seconds = remaining () - Real.min (hammer_reserve, 0.7 * remaining ()) > seconds;
        fun solve simplified state chunks =
          if closes_obligation initial state then (cat_lines (rev chunks), state)
          else
            let
              (* Do not report a previous gap's hammer success for this state. *)
              val _ = settings := [];
              fun continue simplified (proof, next) =
                (state_serial := !state_serial + 1; solve simplified next (proof :: chunks));
              val late = Unsynchronized.ref (filter (heuristic_available state) methods);
              fun fixed seconds () =
                if null (!late) orelse not (time_for step_budget) then NONE
                else let val (selected, more) = fixed_methods seconds state (!late) in late := more; selected end;
              val searches = Lazy.lazy (fn () =>
                if null fitting_facts then ([], [])
                else
                  let val ctxt = Toplevel.context_of state
                  in the_default ([], []) (try (DSP_Rules.searches ctxt (library_of ctxt) (!outer_facts) cited)
                    (Toplevel.proof_of state)) end);
              fun fitting which () =
                if time_for (2.0 * step_budget) then facts_step state (which (Lazy.force searches)) else NONE;
              (* A claim that has a version with a number type may still have a general proof. *)
              val general = inter (op =) (open_types initial) (map #2 (!typed_later));
              val hammer_seconds = if null general then hammer_timeout else 0.25 * hammer_timeout;
            in
              if subgoal_count state = 0 then
                (* An apply command may solve every subgoal without ending the proof. *)
                (case choose "reconstruction" false state ["done"] of
                  SOME selected => continue simplified selected
                | NONE => fail "incomplete_obligation" "could not finish the solved obligation")
              else
                (case get_first (fn step => step ())
                    [fixed quick_limit, fn () => normalize_for_hammer state, fitting #1, fixed slow_limit] of
                  SOME selected => continue simplified selected
                | NONE =>
                    (case Exn.capture (hammer_step hammer_seconds cited) state of
                      Exn.Res selected => continue simplified selected
                    | Exn.Exn exn =>
                        let
                          val _ = if null general orelse Exn.is_interrupt exn orelse not (may_go_on ()) then ()
                            else fail "open_type" (space_implode " " general);
                          val first_settings = !settings;
                          val again =
                            (case exn of
                              Failure ("interrupt_breakdown", _) => may_go_on ()
                            | Failure (category, _) => member (op =) ["timeout", "missing_reconstruction"] category
                            | _ => false);
                          fun start_again () =
                            (case (if again andalso not simplified andalso time_for step_budget
                                   then simplify state else NONE) of
                              NONE => Exn.reraise exn
                            | SOME selected =>
                                (case Exn.capture (continue true) selected of
                                  Exn.Res result => result
                                | Exn.Exn exn' =>
                                    (* Report the goal of the Sketch, not the simplified one. *)
                                    if Exn.is_interrupt exn' then Exn.reraise exn'
                                    else (settings := first_settings; Exn.reraise (if may_go_on () then exn else exn'))));
                        in
                          (case (if again then fitting #2 () else NONE) of
                            SOME selected => continue simplified selected
                          | NONE => start_again ())
                        end))
            end;
      in solve (not second_round) initial [] end;
    (* A by whose methods succeed and leave goals has done part of the work. Run the same
       methods as apply commands and return the goals they reach, or NONE if the first fails. *)
    fun remaining_goals span state =
      let
        fun step command (reached, commands) =
          candidate "remaining_goals" false reached command
          |> Option.map (fn next => (next, commands @ [command]));
      in
        (case apply_commands span of
          [] => NONE
        | first :: rest =>
            step first (state, []) |> Option.map (fn reached =>
              fold (fn command => fn result => the_default result (step command result)) rest reached))
      end;
    fun check_proof_span span =
      let val _ = check_proof_tokens span; val name = command_name span in
        (* The search has its own provers and limits, so ignore any parameters. *)
        if name = "sledgehammer" then true
        else if name = "" orelse member (op =) allowed name then false
        else fail "rejected_proof" ("forbidden proof command: " ^ name)
      end;

    (* Inside the proof of an obtain, "that" is the rule of this obtain. A Sketch often means the
       assumption of the "if" around it, which has no name there. *)
    fun meant_by_that state =
      (case try (Proof_Context.get_thms (Toplevel.context_of state)) "that" of
        SOME thms =>
          if exists (DSP_Rules.is_obtain_rule o Thm.prop_of) thms
          then (case !hidden_that of (_, hidden) :: _ => (hidden, true) | [] => ([], false)) else (thms, false)
      | NONE => ([], false));
    fun enter_obtain state next =
      if Toplevel.is_proof next then
        hidden_that := (Toplevel.proof_level next, #1 (meant_by_that state)) :: !hidden_that
      else ();
    (* Forget what belongs to blocks that are closed now. Another claim can use the same type names. *)
    fun leave_blocks state =
      let fun is_open (level, _) = level <= Toplevel.proof_level state in
        hidden_that := filter is_open (!hidden_that);
        typed_later := filter is_open (!typed_later)
      end;

    (* The facts that these tokens name, without selections and attributes. A name at the start of a method
       or an attribute, or before a colon, belongs to the method: there is also a fact "split". *)
    fun named_facts state start toks =
      let
        val ctxt = Toplevel.context_of state;
        fun arguments previous (tok :: rest) =
              let
                val next = (case rest of tok' :: _ => Token.content_of tok' | [] => "");
                val skip = member (op =) ["(", "[", ",", ";", "|"] previous orelse member (op =) [":", "!", "?"] next;
              in (if skip then [] else [tok]) @ arguments (Token.content_of tok) rest end
          | arguments _ [] = [];
        fun named tok =
          if not (member (op =) [Token.Ident, Token.Long_Ident, Token.String] (Token.kind_of tok)) then []
          else
            (case (Token.content_of tok, meant_by_that state) of
              ("that", (hidden, true)) => map (fn thm => (DSP_Rules.literal_fact ctxt thm, [thm])) hidden
            | (name, _) =>
                (case try (Proof_Context.get_thms ctxt) name of
                  SOME (thms as _ :: _) => [(Token.unparse tok, thms)]
                | _ => []));
      in distinct (eq_fst (op =)) (maps named (arguments start (filter Token.is_proper toks))) end;
    (* The facts after a command such as using, as source text. In place of one that Isabelle rejects,
       for example because of a wrong OF, come the facts that it names. *)
    fun accepted_facts state span =
      let
        val ctxt = Toplevel.context_of state;
        fun split [] = []
          | split (toks as tok :: rest) =
              if Token.content_of tok = "and" then split rest
              else
                (case try (Scan.finite Token.stopper Parse.thm) toks of
                  SOME (fact, more) => (fact, take (length toks - length more) toks) :: split more
                | NONE => []);
        fun accepted fact =
          (case Exn.capture (fn () => Timeout.apply (Time.fromReal 5.0) (Attrib.eval_thms ctxt) [fact]) () of
            Exn.Res _ => true
          | Exn.Exn exn => if Exn.is_interrupt_proper exn then Exn.reraise exn else false);
        fun texts (fact as (reference, attributes), toks) =
          (case (reference, attributes, meant_by_that state) of
            (Facts.Named (("that", _), selection), [], (hidden, true)) =>
              (if is_none selection then ["that"] else []) @
              map (DSP_Rules.literal_fact ctxt) (the_default hidden (try (Facts.select reference) hidden))
          | _ =>
              if accepted fact then [space_implode " " (map Token.unparse toks)]
              else map #1 (named_facts state "" toks));
      in maps texts (split (tl (filter Token.is_proper span))) end;
    (* A claim that leaves its type open, as "0 \<le> mangoldt d" does, speaks about all types of a sort and
       can be false. The result is the command with a number type for one constant, variable or number of
       the claim, and the names of the open types. A type without numbers can stay open, because a claim
       about, say, all finite sets is usually meant like that. *)
    fun with_number_types span state next =
      let
        val ctxt = Toplevel.context_of next;
        val thy = Proof_Context.theory_of ctxt;
        fun has_numbers S = exists (fn c => Sign.subsort thy (S, [c]))
          [\<^class>\<open>Groups.zero\<close>, \<^class>\<open>Groups.one\<close>, \<^class>\<open>Groups.plus\<close>];
        fun new_types st = Term.add_tfrees (Thm.prop_of (goal_of st)) []
          |> filter (fn (a, S) =>
              is_none (Variable.def_sort (Toplevel.context_of state) (a, ~1)) andalso has_numbers S);
        fun run source =
          (case Exn.capture (bounded step_budget (fn () =>
              fold (fn span => fn st =>
                (check_proof_tokens span; Toplevel.command_exception (transition st span) st)) (spans state source) state)) () of
            Exn.Res st => SOME st
          | Exn.Exn exn => if Exn.is_interrupt_proper exn then Exn.reraise exn else NONE);
        (* The n-th occurrence of a name in the text of a command. *)
        fun replace n name typed text =
          let
            fun go _ [] = NONE
              | go n symbols =
                  let
                    val (other, rest) = chop_prefix (not o Symbol.is_letdig) symbols;
                    val (word, rest') = chop_prefix Symbol.is_letdig rest;
                    val same = implode word = name;
                  in
                    if null word then NONE
                    else if same andalso n = 0 then SOME (implode other ^ typed ^ implode rest')
                    else Option.map (prefix (implode (other @ word))) (go (if same then n - 1 else n) rest')
                  end;
          in go n (Symbol.explode text) end;
        fun parts t =
          (case try HOLogic.dest_number t of
            SOME (T, n) => if n < 0 then [] else [(string_of_int n, T)]
          | NONE =>
              (case t of
                t1 $ t2 => parts t1 @ parts t2
              | Abs (_, _, body) => parts body
              | Const (c, T) => [(Long_Name.base_name c, T)]
              | Free (x, T) => [(Variable.revert_fixed ctxt x, T)]
              | _ => []));
        fun typed (a, S) st source =
          let
            val numbers = distinct (op =) (!target_numbers @ ["Real.real"])
              |> filter (Sign.declared_tyname thy) |> map (fn c => Type (c, []))
              |> filter (fn T => Sign.of_sort thy (T, S));
            val occurrences = parts (Thm.prop_of (goal_of st)) |> distinct (op =)
              |> filter (Term.exists_subtype (fn TFree (b, _) => a = b | _ => false) o #2);
            fun version T (name, U) n =
              let
                val U' = Term.map_type_tfree (fn (b, S') => if a = b then T else TFree (b, S')) U;
                val text = Print_Mode.setmp [] (fn () => Syntax.string_of_typ ctxt U') ();
              in replace n name ("(" ^ name ^ " :: " ^ XML.content_of (YXML.parse_body text) ^ ")") source end;
          in
            maps (fn T => maps (fn occurrence => map (version T occurrence) [0, 1, 2]) occurrences) numbers
            |> map_filter I |> take 20
            |> get_first (fn source' => run source' |> Option.mapPartial (fn st' =>
                if length (new_types st') < length (new_types st) then SOME (source', st') else NONE))
          end;
        fun all_typed (source, st) =
          (case new_types st of
            [] => source
          | open_type :: _ => (case typed open_type st source of NONE => source | SOME better => all_typed better));
        val source = source_text span;
        val result = if null (new_types next) then source else all_typed (source, next);
      in if result = source then NONE else SOME (map #1 (new_types next), result ^ "\n") end;
    (* "define f where f x = t" without "for x" gives the equation for one x only. *)
    fun general_definition span state next =
      let
        val ctxt = Toplevel.context_of next;
        val loose =
          Facts.dest_static false [Proof_Context.facts_of (Toplevel.context_of state)] (Proof_Context.facts_of ctxt)
          |> (fn facts => fold (fold (Term.add_free_names o Thm.prop_of) o #2) facts [])
          |> filter_out (Variable.is_fixed ctxt) |> rev;
        val has_for = exists (fn tok => Token.is_proper tok andalso Token.content_of tok = "for") span;
      in
        if null loose then NONE
        else SOME (source_text span ^ (if has_for then " " else " for ") ^ space_implode " " loose ^ "\n")
      end;

    fun proof_step span (state, chunks) =
      if (leave_blocks state; check_proof_span span) then
        let val (proof, next) = gap true [] state
        in (ensure_real next, chunks @ [proof ^ "\n"]) end
      else
        let
          val name = command_name span;
          val command = source_text span;
          val position = (case span of tok :: _ => Token.pos_of tok | [] => Position.none);
          val line = the_default 1 (Position.line_of position);
          val takes_facts = member (op =) ["using", "unfolding", "from", "with"] name;
          fun run source =
            fold (fn span => fn st => ensure_real (execute "search" st span)) (spans_at position state source) state;
          fun run_with_facts facts =
            (case (name, facts) of
              ("with", []) => (run "then", chunks @ ["then\n"])
            | (_, []) => (state, chunks)
            | _ =>
                let val source = name ^ " " ^ space_implode " " facts ^ "\n" in
                  (case Exn.capture run source of
                    Exn.Res next => (next, chunks @ [source])
                  | Exn.Exn (exn as Failure ("interrupt_breakdown", _)) => without_facts exn
                  | Exn.Exn exn => Exn.reraise exn)
                end)
          (* An equation such as "x = f x" can be unfolded forever. The search can still use it as a fact. *)
          and without_facts exn = if may_go_on () then run_with_facts [] else Exn.reraise exn;
          (* gap must close the exact obligation of the failed by before the next source span. *)
          fun repair_from start reason cited saved =
            let
              val started = Timer.startRealTimer ();
              val source_state = !state_serial;
              (* After the goals that the methods left, the original goal is next. *)
              val outcome = Exn.capture (gap (start = "original_goal") cited) saved;
              val success = (case outcome of Exn.Res _ => true | _ => false);
              val message = (case outcome of Exn.Exn exn => Runtime.exn_message exn | _ => "");
              val _ = record_attempt "terminal_repair" command line source_state
                (Timer.checkRealTimer started) success message [("repair_reason", reason), ("repair_from", start)];
            in outcome end;
          fun repair reason =
            let
              (* A collection such as algebra_simps is for a method, not a premise. *)
              val cited = named_facts state "(" (tl (filter Token.is_proper span))
                |> filter (fn (_, thms) => length thms <= 5);
              (* First the goals that its methods left, then the immutable saved state. *)
              val partial =
                if reason = "method_failure" andalso remaining () > 2.0 * hammer_reserve
                then remaining_goals span state else NONE;
              val continued =
                Option.map (fn (reached, commands) =>
                  (state_serial := !state_serial + 1;
                   repair_from "remaining_goals" reason cited reached
                   |> Exn.map_res (fn (proof, next) => (cat_lines (commands @ [proof]), next)))) partial;
              val outcome =
                (case continued of
                  SOME (result as Exn.Res _) => result
                | SOME (result as Exn.Exn exn) =>
                    if Exn.is_interrupt exn orelse not (may_go_on ()) orelse remaining () <= hammer_reserve orelse
                      (case exn of Failure ("open_type", _) => true | _ => false)
                    then result
                    else (state_serial := !state_serial + 1; repair_from "original_goal" reason cited state)
                | NONE => repair_from "original_goal" reason cited state);
              val (proof, next) = Exn.release outcome;
            in (ensure_real next, chunks @ [proof ^ "\n"]) end;
          val is_terminal = name = "by" andalso proves_goal state;
        in
          if takes_facts andalso #2 (meant_by_that state) andalso
            exists (fn tok => Token.content_of tok = "that") span
          then run_with_facts (accepted_facts state span)
          else
            (case Exn.capture (fn () => ensure_real (execute "search" state span)) () of
              Exn.Res next =>
                (if member (op =) ["obtain", "consider"] name then enter_obtain state next else ();
                 case (if name = "define" then general_definition span state next else NONE) of
                   NONE => (next, chunks @ [command])
                 | SOME source =>
                     (case Exn.capture run source of
                       Exn.Res next' => (next', chunks @ [source])
                     | Exn.Exn exn => if Exn.is_interrupt exn then Exn.reraise exn else (next, chunks @ [command])))
            | Exn.Exn (exn as Failure ("sketch_step_failure", _)) =>
                (* A method that fails, or a wrong name in it, leaves a gap. *)
                if is_terminal then
                  repair (if recoverable_terminal_error (!last_error) then "method_failure" else "method_error")
                else if takes_facts then run_with_facts (accepted_facts state span)
                else Exn.reraise exn
            | Exn.Exn (exn as Failure ("interrupt_breakdown", _)) =>
                if is_terminal andalso may_go_on () then repair "method_breakdown"
                else if takes_facts then without_facts exn
                else Exn.reraise exn
            (* Do not retry the expensive source method. *)
            | Exn.Exn (Terminal_Timeout _) => repair "method_timeout"
            | Exn.Exn exn => Exn.reraise exn)
        end;
    (* A step can also be rejected because a claim around it has left its type open. A fact for real does not
       fit such a claim, and no other step in its proof can change that. Like a gap, it needs the version of
       the claim with a number type. *)
    fun name_open_type state exn =
      (case exn of
        Failure ("sketch_step_failure", _) =>
          (case inter (op =) (these (try open_types state)) (map #2 (!typed_later)) of
            [] => exn
          | names => Failure ("open_type", space_implode " " names))
      | _ => exn);
    fun search_steps [] result = result
      | search_steps (span :: rest) (result as (state, chunks)) =
          (case Exn.capture (proof_step span) result |> Exn.map_exn (name_open_type state) of
            Exn.Res next =>
              (case (if member (op =) ["have", "hence", "show", "thus", "obtain", "consider"] (command_name span)
                  andalso not (null (open_types (#1 next)))
                then with_number_types span state (#1 next) else NONE) of
                NONE => search_steps rest next
              | SOME (names, source) =>
                  (* Only if its proof has a gap that stays open or a rejected step, start again from the claim
                     with a number type. *)
                  let
                    val (others, hidden) = (!typed_later, !hidden_that);
                    val _ = typed_later := map (pair (Toplevel.proof_level (#1 next))) names @ others;
                  in
                    (case Exn.capture (search_steps rest) next of
                      Exn.Exn (exn as Failure ("open_type", message)) =>
                        if null (inter (op =) names (space_explode " " message)) then Exn.reraise exn
                        else
                          let
                            val _ = (typed_later := others; hidden_that := hidden; state_serial := !state_serial + 1);
                            val state' = fold (fn span => fn st => ensure_real (execute "search" st span))
                              (spans state source) state;
                          in search_steps rest (state', chunks @ [source]) end
                    | outcome => Exn.release outcome)
                  end)
          | Exn.Exn exn =>
              let
                val replaced = (case exn of
                    Failure ("timeout", _) => SOME ([span], [], rest)
                  | Failure ("missing_reconstruction", _) => SOME ([span], [], rest)
                  | Failure ("interrupt_breakdown", _) =>
                      (* If Sledgehammer broke off, the gap is as open as after its timeout. A theorem with too
                         many breakdowns, or with one in another command, has nothing to go on with. *)
                      if may_go_on () andalso member (op =) ["sledgehammer", "by"] (command_name span)
                      then SOME ([span], [], rest) else NONE
                  | Failure ("sketch_step_failure", _) => SOME (rejected_step state span rest)
                  | _ => NONE);
                val _ = if capture_site andalso is_some replaced andalso Toplevel.is_proof state then
                    failed_site :=
                      SOME (completion_site state (state_fields state) (implode chunks) span (the replaced))
                  else ();
              in Exn.reraise exn end);
    fun explicit_step span current =
      let
        val _ = leave_blocks current;
        val _ = if check_proof_span span then fail "rejected_proof" "completion cannot invoke Sledgehammer" else ();
        val next = ensure_real (execute "completion" current span);
        val _ = if member (op =) ["obtain", "consider"] (command_name span) then enter_obtain current next else ();
      in next end;
    fun explicit_proof state source = fold explicit_step (spans state source) state;

    (* Only failures inside the generated fragment are repairable here.
       The diagnostic state is never used as the next execution boundary.
       The result also says whether the fragment ends with a claim that the Sketch's own proof can prove. *)
    fun local_proof saved source has_own_proof =
      let
        fun feedback current span =
          if capture_site then
            patch_feedback := SOME (elem "completion_feedback" []
              (command_fields span @ state_fields current))
          else ();
        (* Isabelle/ML refuses to compile catch-all handlers. Capture the failure,
           record where it happened, and raise it again unchanged. *)
        fun reporting current span f x =
          (case Exn.capture f x of
            Exn.Res result => result
          | Exn.Exn exn =>
              (if Exn.is_interrupt exn then () else feedback current span; Exn.reraise exn));
        fun step span current = reporting current span (explicit_step span) current;
        val commands = reporting saved [] (spans saved) source;
        val next = fold step commands saved;
        val open_levels = Toplevel.proof_level next - Toplevel.proof_level saved;
      in
        if closes_obligation saved next then (next, false)
        else if proves_goal saved then
          (feedback next [];
           fail "incomplete_obligation" "completion did not close the selected obligation")
        else if open_levels = 0 then (next, false)
        else if open_levels = 1 andalso has_own_proof andalso proves_goal next then (next, true)
        else
          (feedback next [];
           fail "incomplete_obligation" "completion left a claim or a block of its own open")
      end;
    fun complete opened source =
      (case optional_child nodes "completion_prefix" of
        NONE => (explicit_proof opened source, [source])
      | SOME prefix =>
          let
            val before_text = XML.content_of prefix;
            val saved = explicit_proof opened before_text;
            val _ = if Toplevel.is_proof saved then ()
                    else fail "incomplete_proof" "completion prefix does not leave an open obligation";
            val own_proof = the_default "" (Option.map XML.content_of (optional_child nodes "completion_own_proof"));
            val (next, claim_is_open) = local_proof saved source (own_proof <> "");
            (* The suffix begins with that proof. *)
            val suffix = spans next (value nodes "completion_suffix");
            val rest = if claim_is_open then suffix else drop (length (spans next own_proof)) suffix;
          in search_steps rest (next, [before_text ^ "\n", source ^ "\n"]) end);
    fun work () =
      let
        val prefix = value nodes "prefix";
        val original_name = #1 (#name (Thy_Header.read Position.none prefix));
        val _ = check_imported_target driver_theory original_name;
        val prefix_spans = spans (Toplevel.make_state NONE) prefix;
        (* The library can have lost a constant that an older theory hides. Hide only the others. *)
        fun hide_constants span state =
          let
            val has_option = map Token.content_of (filter Token.is_proper span) |> (fn _ :: "(" :: _ => true | _ => false);
            val (command, names) = take_proper (if has_option then 4 else 1) span;
            fun known tok = not (Token.is_proper tok) orelse
              can (Proof_Context.read_const {proper = true, strict = false} (Toplevel.context_of state))
                (Token.content_of tok);
            val kept = filter known names;
          in if exists Token.is_proper kept then execute "context" state (command @ kept) else state end;
        fun prepare span state =
          (case Toplevel.name_of (transition state span) of
            "theory" => execute_text "context" (execute "context" state span)
              "declare [[quick_and_dirty = true]]"
          | "hide_const" => hide_constants span state
          | _ => execute "context" state span);
        val context = fold prepare prefix_spans (Toplevel.make_state NONE);
        val _ = if Toplevel.is_proof context then fail "context_error" "prefix leaves an open proof" else ();
        (* Detect the target and unambiguous later names already present in context.
           The request excludes later basenames also used by earlier scoped helpers;
           no later source is executed, and the ancestor guard above still applies. *)
        val ctxt = Toplevel.context_of context;
        val forbidden = values nodes "forbidden_names";
        val _ = List.app (fn name =>
          let val qualified = distinct (op =) [original_name ^ "." ^ name,
                                              Proof_Context.full_name ctxt (Binding.name name)]
          in if exists (can (Proof_Context.get_thms ctxt)) qualified then
               fail "context_error" ("target or later fact leaked into the input context: " ^ name)
             else () end) forbidden;
        val clean = execute_text "context" context "declare [[quick_and_dirty = false, smt_oracle = false]]";
        val _ = outer_facts :=
          [Global_Theory.facts_of (Toplevel.theory_of clean), Proof_Context.facts_of (Toplevel.context_of clean)];
        val _ = outer_library := Lazy.lazy (fn () => DSP_Rules.library (Toplevel.context_of clean));
        val opened = execute_text "target" clean (value nodes "statement" ^ "\n" ^ value nodes "proof_prefix");
        val _ = if Toplevel.is_proof opened andalso not (Toplevel.is_skipped opened) then ()
                else fail "context_error" "oracle did not open a real target proof";
        val _ = target_context := SOME (Toplevel.context_of opened);
        val _ = target_numbers :=
          (let
            fun type_names (Type (c, Ts)) = c :: maps type_names Ts | type_names _ = [];
            val props = map Thm.prop_of (goal_of opened :: Assumption.all_prems_of (Toplevel.context_of opened));
            val used = fold (Term.fold_types (fold (insert (op =)) o type_names)) props [];
          in filter (member (op =) used) ["Real.real", "Complex.complex", "Int.int", "Nat.nat"] end);
      in
        if action = "context" then ()
        else if action = "inspect_facts" then
          let
            val names = values nodes "fact_names";
            val _ = if length names <= 32 andalso distinct (op =) names = names then ()
                    else fail "protocol_error" "invalid fact inspection shortlist";
            val inspect = inspect_fact (Toplevel.context_of clean) forbidden;
          in inspected := bounded context_budget (map inspect) names end
        else
          let
            val _ = stage := "sketch_step_failure";
            val source = value nodes "sketch";
            val (finished, chunks) =
              if action = "complete" then complete opened source
              else search_steps (spans opened source) (opened, []);
            val _ = if Toplevel.is_proof finished orelse Toplevel.is_skipped finished then
                      fail "incomplete_proof" "selected target did not finish its own proof" else ();
            val _ = reconstructed := implode chunks;
            val closed = fold (fn _ => fn st => execute_text "close_scope" st "end")
              (1 upto integer nodes "depth") finished;
            val _ = if Toplevel.is_end_theory closed then ()
                    else fail "incomplete_proof" "original scopes did not close";
          in target_closed := true end
      end;
    val outcome = Exn.capture work ();
    val (success, category, message) =
      (case outcome of
        Exn.Res _ => (true, "", "")
      | Exn.Exn (Failure (category, message)) => (false, category, message)
      | Exn.Exn (Timeout.TIMEOUT _) => (false, "timeout", "native deadline exceeded")
      | Exn.Exn DSP_Sledgehammer.Hammer_Timeout => (false, "timeout", "native Sledgehammer timeout")
      | Exn.Exn exn =>
          (false, if is_breakdown exn then breakdown_category () else !stage, Runtime.exn_message exn));
    val result = elem "dsp_result"
      [("schema", "dsp_native_result_v1"), ("request_id", id), ("input_sha256", digest),
       ("action", action), ("success", Bool.toString success),
       ("target_closed", Bool.toString (!target_closed))]
      ([text "proof" (!reconstructed), text "category" category, text "error" message,
       elem "attempts" [] (rev (!attempts)),
       elem "settings" [] (map (fn (name, value) => elem "param" [("name", name)] [XML.Text value]) (!settings))] @ (if action = "inspect_facts" then
        [elem "facts" [("schema", "dsp_native_fact_inspection_v1"), ("boundary", "before_oracle")] (!inspected)]
        else []) @ the_list (!failed_site) @ the_list (!patch_feedback));
    val _ = File.write (Path.explode result_file) (XML.string_of result);
  in () end;

end;
