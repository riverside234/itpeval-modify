(* Isabelle2026 adapter. API/source hashes are checked by runtime.py.
   Use native proof results and sendback XML, never English output or PISA delimiters. *)
structure DSP_Sledgehammer =
struct

exception No_Reconstruction of string;
exception Hammer_Timeout;
exception Replayed;  (* Stops the other provers. It never leaves search. *)

fun sendbacks trees =
  maps (fn XML.Elem ((name, _), body) =>
          if name = Markup.sendbackN then [XML.content_of body] else sendbacks body
        | XML.Text _ => []) trees;

(* Active.sendback_markup_command omits its wrapper outside PIDE print mode.
   Enable it only while serializing the native command, then restore the caller's mode. *)
fun proof_commands render =
  Print_Mode.setmp [Print_Mode.PIDE] render () |> YXML.parse_body |> sendbacks;

fun preplayed_commands count (meth, (played as Sledgehammer_Proof_Methods.Played _, facts)) =
      proof_commands (fn () =>
        Sledgehammer_Proof_Methods.one_line_proof_text ((facts, (meth, played)), "", 1, count))
  | preplayed_commands _ _ = [];

fun reconstructions count (Sledgehammer.SH_Some (result, preplayed)) =
      (* Native tactic provers have already executed their proof method and deliberately
         return preferred_methss = (method, []) with no separate preplay results.
         Preserve their own structured command, including any selected local facts.
         DSP_Native still executes it from the saved state and requires target closure. *)
      if null preplayed andalso null (snd (#preferred_methss result)) andalso
         is_none (#outcome result)
      then (proof_commands (fn () => (#message result) NONE), "native_tactic")
      else (maps (preplayed_commands count) preplayed, "preplayed")
  | reconstructions _ _ = ([], "none");

(* Small, goal-driven hints from already available library facts. Keep normal
   fact selection (only=false); do not import theories or manufacture premises.
   Missing names are omitted, and no dataset/target names occur in this policy. *)
fun search_goal proof = Logic.get_goal (Thm.prop_of (#goal (Proof.goal proof))) 1;

fun fact_hints proof =
  let
    val ctxt = Proof.context_of proof;
    val names = Term.add_const_names (search_goal proof) []
      |> map Long_Name.base_name;
    fun has name = member (op =) names name;
    val wanted =
      (if has "sum" then ["sum_mono", "sum_distrib_left", "sum_distrib_right"] else []) @
      (if has "sum" andalso has "norm" then ["norm_sum", "sum_norm_le"] else []) @
      (if has "case_prod" then ["case_prod_beta'"] else []) @
      (if has "scaleR" andalso has "norm" then ["norm_scaleR"] else []);
  in filter (can (Proof_Context.get_thms ctxt)) wanted end;

(* Facts to show to a model for the first subgoal: the closest rules and equations, and the first facts of
   Isabelle's relevance filter. The original proofs of five theories cite 742 library facts in 367 steps.
   Such a list of 40 has 46 percent of them, and at least one in 64 percent of the steps. Apart from
   definitions, what Isabelle keeps from Sledgehammer is of no use to a reader either. *)
fun close_facts library own proof =
  let
    val {context = ctxt, facts = chained, goal} = Proof.goal proof;
    val (_, hyps, concl) = ATP_Util.strip_subgoal goal 1 ctxt;
    val all = Sledgehammer_Fact.nearly_all_facts_of_context ctxt false Sledgehammer_Fact.no_fact_override
      chained hyps concl;
    val usual = Termtab.make_set (map (Thm.full_prop_of o #2) all);
    val known = Termtab.make_set own;
    val params = Sledgehammer_Commands.default_params (Proof_Context.theory_of ctxt) [];
    val relevant = Sledgehammer_MePo.mepo_suggested_facts ctxt params 60 NONE hyps concl all
      |> map (fn ((name, _), thm) => (name, Thm.full_prop_of thm));
    val (rules, equations) = DSP_Rules.closest_facts ctxt library proof;
    fun suitable (name, prop) =
      (String.isSuffix "_def" name orelse Termtab.defined usual prop) andalso
      not (Termtab.defined known prop) andalso
      not (String.isPrefix Symbol.open_ name) andalso size_of_term prop <= 80;
    fun first n = take n o distinct (op aconv o apply2 #2) o filter suitable;
  in distinct (op aconv o apply2 #2) (first 5 rules @ first 10 equations @ first 25 relevant) end;

(* The command in "cvc5: Try this: by (metis foo) (12 ms)", which reports a proof that
   Isabelle has replayed. The line of a failed or timed-out replay ends in another way. *)
fun replayed_command message =
  (case first_field "Try this: " message of
    SOME (_, line) =>
      if String.isSuffix " ms)" line orelse String.isSuffix " s)" line then
        Substring.full line
        |> Substring.dropr (fn c => c <> #"(") |> Substring.dropr (member (op =) [#"(", #" "])
        |> Substring.string |> SOME
      else NONE
  | NONE => NONE);

(* The result of a search that was not stopped: every reconstruction that Isabelle replayed. *)
fun all_reconstructions report proof diagnostics (outcome, message) =
  let
    val count = Thm.nprems_of (#goal (Proof.goal proof));
    val preplayed =
      (case outcome of
        Sledgehammer.SH_Some (_, results) => results
      | _ => []);
    val played_count = length (filter (fn (_, (Sledgehammer_Proof_Methods.Played _, _)) => true
      | _ => false) preplayed);
    val native_outcome = Sledgehammer.short_string_of_sledgehammer_outcome outcome;
    val before_reconstruction = diagnostics @
      [("native_outcome", native_outcome), ("native_message", message),
       ("preplay_count", string_of_int (length preplayed)),
       ("preplayed_count", string_of_int played_count),
       ("preplay_results", cat_lines (map (fn (meth, (played, _)) =>
         Sledgehammer_Proof_Methods.string_of_proof_method [] meth ^ ": " ^
         Sledgehammer_Proof_Methods.string_of_play_outcome played) preplayed))];
    val _ = report before_reconstruction;
    val (raw_candidates, source) = reconstructions count outcome;
    val candidates = distinct (op =) raw_candidates;
    val settings = before_reconstruction @
      [("reconstruction_source", source), ("candidate_count", string_of_int (length candidates))];
    val _ = report settings;
    val _ = (case outcome of Sledgehammer.SH_TimeOut => raise Hammer_Timeout | _ => ());
    val _ = if null candidates then raise No_Reconstruction
      ("native Sledgehammer returned no usable reconstruction; outcome=" ^ native_outcome ^
       ", preplays=" ^ string_of_int (length preplayed) ^
       ", played=" ^ string_of_int played_count ^ ", source=" ^ source) else ();
  in
    {candidates = candidates, settings = settings}
  end;

(* With "minimize", Isabelle runs a prover and the replay again and again to get a proof with fewer facts.
   This can take longer than the search itself. *)
fun search report {provers, hammer_timeout, preplay_timeout, time_limit, stop_at_first, minimize, hints} state =
  let
    val proof = Toplevel.proof_of state;
    (* With one thread Isabelle runs the provers in sequence and cannot stop them. *)
    val stop = stop_at_first andalso Future.relevant [(), ()];
    val added = map Facts.named (fact_hints proof) @ hints
      |> filter (can (Proof_Context.get_fact (Proof.context_of proof)));
    val fact_override: Sledgehammer_Fact.fact_override =
      {add = map (rpair []) added, del = [], only = false};
    val raw = [("timeout", Real.toString hammer_timeout),
               ("preplay_timeout", Real.toString preplay_timeout),
               (* Isabelle's own number of slices is fixed when HOL is compiled, for the threads of that
                  build. With fewer threads every prover would get a fraction of a second. Here a slice
                  lasts 2.5 seconds, unless that leaves less than Isabelle's 24 slices per thread. *)
               ("slices", string_of_int (Multithreading.max_threads () *
                 Int.max (24, Real.round (hammer_timeout / 2.5)))),
               (* Imported theory defaults must not switch a proof gap to falsification/abduction. *)
               ("falsify", "false"), ("abduce", "0"),
               ("try0", "false"), ("learn", "false"), ("fact_filter", "mepo"),
               ("isar_proofs", "false"),
               ("minimize", Bool.toString minimize),
               (* The count includes proofs that Isabelle cannot replay. *)
               ("max_proofs", if stop then "16" else "4")]
      @ (if null provers then [] else [("provers", space_implode " " provers)]);
    val params = Sledgehammer_Commands.default_params (Proof.theory_of proof) raw;
    val goal_text = Syntax.string_of_term (Proof.context_of proof) (search_goal proof)
      |> YXML.parse_body |> XML.content_of;
    val initial =
      [("resolved_provers", space_implode " " (#provers params)),
       ("added_fact_hints", space_implode " " (map Facts.string_of_ref added)),
       ("fact_hint_policy", "available_sum_norm_facts_and_fitting_rules_v2"),
       ("goal_before_search", goal_text),
       ("native_parameters", Sledgehammer_Prover.string_of_params params),
       ("caller_pide_enabled", Bool.toString (Print_Mode.PIDE_enabled ()))];
    val _ = report initial;
    val messages = Synchronized.var "DSP_Sledgehammer.messages" ([]: string list);
    val replayed = Synchronized.var "DSP_Sledgehammer.replayed" (NONE: (string * string) option);
    fun clean message = XML.content_of (YXML.parse_body message);
    fun capture raw_message =
      let val message = clean raw_message in
        Synchronized.change messages (fn previous =>
          if length previous < 32 then message :: previous else previous);
        (case (stop, replayed_command message) of
          (true, SOME command) =>
            (Synchronized.change replayed (fn NONE => SOME (message, command) | found => found);
             raise Replayed)
        | _ => ())
      end;
    val returned = Exn.capture (Timeout.apply (Time.fromReal time_limit) (fn () =>
      Sledgehammer.run_sledgehammer params
        Sledgehammer_Prover.Normal (SOME capture) 1 fact_override proof)) ();
    val captured = initial @ [("native_messages", cat_lines (rev (Synchronized.value messages)))];
    val _ = report captured;
  in
    (case (returned, Synchronized.value replayed) of
      (Exn.Exn exn, SOME (message, command)) =>
        let
          (* The provers that were stopped can hide Replayed behind an exception of their own. *)
          val _ = if Exn.is_interrupt_proper exn then Exn.reraise exn else ();
          val prover = (case first_field ": " message of SOME (name, _) => name | NONE => "");
          val (source, preplays) =
            if Sledgehammer_Prover_Tactic.is_tactic_prover prover then ("native_tactic", "0")
            else ("preplayed", "1");
          val settings = captured @
            [("native_outcome", "some"), ("native_message", message), ("preplay_count", preplays),
             ("preplayed_count", preplays), ("reconstruction_source", source), ("candidate_count", "1")];
        in {candidates = [command], settings = settings} end
    | (Exn.Exn (Timeout.TIMEOUT _), NONE) => raise Hammer_Timeout
    | _ =>
        let val (_, (outcome, message)) = Exn.release returned
        in all_reconstructions report proof captured (outcome, clean message) end)
  end;

end;
