(* Facts that fit a goal. Sledgehammer selects facts by the constants that they share with the goal, so
   among many facts about sums or limits it often misses the one that applies. The searches here try
   the fitting facts one after another with fast tactics, and return the proof as source text. *)
structure DSP_Rules =
struct

(* With no constant beside these, a fact fits every goal of its kind. *)
val relations =
 [\<^const_name>\<open>Trueprop\<close>, \<^const_name>\<open>HOL.eq\<close>, \<^const_name>\<open>Not\<close>, \<^const_name>\<open>less_eq\<close>, \<^const_name>\<open>less\<close>,
  \<^const_name>\<open>Set.member\<close>, \<^const_name>\<open>Ex\<close>, \<^const_name>\<open>All\<close>, \<^const_name>\<open>conj\<close>, \<^const_name>\<open>implies\<close>];

fun extern_name ctxt = #2 o Proof_Context.markup_extern_fact ctxt;

fun source_name ctxt (thm_name as (name, _)) =
  Thy_Header.print_name' ctxt (extern_name ctxt name) ^ Thm_Name.print_suffix thm_name;

(* A theory can hide a fact, for example by "private". No text can name it then. *)
fun hidden ctxt (name, _: int) = Long_Name.is_hidden (extern_name ctxt name);

fun head_name t = (case head_of t of Const (c, _) => SOME c | _ => NONE);

(* The first result of a tactic, or NONE if it fails or needs more time. *)
fun first_result seconds tac st =
  (case Exn.capture (fn () => Timeout.apply (Time.fromReal seconds)
      (fn () => Option.map #1 (Seq.pull (tac st))) ()) () of
    Exn.Res result => result
  | Exn.Exn exn => if Exn.is_interrupt_proper exn then Exn.reraise exn else NONE);

fun solves seconds tac st = is_some (first_result seconds (SOLVED' tac 1) st);

type library =
 {context: Proof.context,
  facts: (Thm_Name.T * thm) list,  (* of the library, the theory and the proof *)
  mentions: int Symtab.table};  (* the number of facts that mention a constant *)

(* Without the higher members of a collection, such as continuous_intros(81): they have their own names. *)
fun library ctxt : library =
  let
    val facts = filter (fn ((_, i), _) => i <= 5) (Find_Theorems.all_facts_of ctxt);
    fun count (_, thm) = fold (fn c => Symtab.map_default (c, 0) (fn n => n + 1))
      (Term.add_const_names (Thm.prop_of thm) []);
  in {context = ctxt, facts = facts, mentions = fold count facts Symtab.empty} end;

fun mentions ({mentions, ...}: library) c = the_default 0 (Symtab.lookup mentions c);

(* The first subgoal as a goal of its own, with the chained facts as premises. The goal of an obtain
   becomes an existential statement, because the library states its facts in this form. *)
fun start proof =
  let
    val {context = ctxt, facts, goal} = Proof.goal proof;
    val inserted = the_default goal (first_result 1.0 (Method.insert_tac ctxt facts 1) goal);
  in
    (case first_result 1.0 (Atomize_Elim.atomize_elim_tac ctxt 1) inserted of
      SOME st => if Thm.eq_thm_prop (st, inserted) then ([], inserted) else (["atomize_elim"], st)
    | NONE => ([], inserted))
    |> apsnd (fn st => Thm.cprem_of st 1)
  end;


(** the facts of the proof itself **)

(* All claims that the proof has established so far, and the definitions of the constants that connect
   the conclusion to the chained facts: those that only the conclusion has. A constant with many
   facts is better known by these than by its definition. *)
fun own_facts outer (library as {context = ctxt, ...}: library) goal =
  let
    val claims = Facts.dest_static true outer (Proof_Context.facts_of ctxt)
      |> map (fn (name, _) => source_name ctxt (name, 0));
    fun has_definition c =
      mentions library c <= 150 andalso can (Proof_Context.get_thm ctxt) (c ^ "_def");
    val defined = filter has_definition (Term.add_const_names (Logic.strip_assums_concl goal) []);
    val in_facts = fold Term.add_const_names (Logic.strip_assums_hyp goal) [];
    val definitions = (case subtract (op =) in_facts defined of [] => defined | new => new);
  in
    {claims = distinct (op =) claims,
     definitions = map (fn c => source_name ctxt (c ^ "_def", 0)) definitions}
  end;


(** chains of rules **)

(* A fact as a rule for one goal. Its text for the rule method is the name with a suffix. *)
type rule = {name: Thm_Name.T, suffix: string, thm: unit -> thm, pattern: term, open_vars: int};

fun statement_head ctxt = head_name o Object_Logic.drop_judgment ctxt;

(* The rules by the head constant of their conclusion. An equivalence is also a rule for each side that
   is not smaller than the other one, so that it does not lead to a harder goal. *)
fun rules_of ({context = ctxt, facts, ...}: library) : rule list Symtab.table =
  let
    val [iffD1, iffD2] = map (Global_Theory.get_thm (Proof_Context.theory_of ctxt)) ["HOL.iffD1", "HOL.iffD2"];
    fun add (name, thm) =
      let
        val prop = Thm.full_prop_of thm;
        val concl = Logic.strip_imp_concl prop;
        fun rule pattern suffix make =
          (case statement_head ctxt pattern of
            SOME c =>
              if subset (op =) (Term.add_const_names pattern [], relations) then I
              else Symtab.cons_list (c, {name = name, suffix = suffix, thm = make, pattern = pattern,
                open_vars = length (subtract (op =) (Term.add_var_names pattern []) (Term.add_var_names prop []))})
          | NONE => I);
        fun side this other suffix dest =
          if size_of_term this < size_of_term other then I
          else rule (HOLogic.mk_Trueprop this) suffix (fn () => thm RS dest);
      in
        rule concl "" (fn () => thm) #>
        (case try HOLogic.dest_Trueprop concl of
          SOME (Const (\<^const_name>\<open>HOL.eq\<close>, Type (_, [Type (\<^type_name>\<open>bool\<close>, _), _])) $ left $ right) =>
            side left right "[THEN iffD2]" iffD2 #> side right left "[THEN iffD1]" iffD1
        | _ => I)
      end;
  in fold add facts Symtab.empty end;

(* The rules whose conclusion has the given one as an instance. The closest come first: little is left
   to instantiate, and no variable occurs in premises only. *)
fun fitting ctxt rules concl =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun closeness (rule as {pattern, open_vars, ...}: rule) =
      let
        val (_, instance) = Pattern.match thy (pattern, concl) (Vartab.empty, Vartab.empty);
        val instantiated = Vartab.fold (fn (_, (_, t)) => fn n => size_of_term t + n) instance 0;
      in SOME (instantiated + 20 * open_vars, rule) end
      handle Pattern.MATCH => NONE | TERM _ => NONE | TYPE _ => NONE;
  in
    these (Option.map (Symtab.lookup_list rules) (statement_head ctxt concl))
    |> map_filter closeness |> filter_out (fn (_, {name, ...}) => hidden ctxt name)
    |> sort (int_ord o apply2 #1) |> map #2
  end;

(* What a statement is about: a predicate such as continuous_on or finite, or the set of a membership.
   NONE for equations and inequalities. *)
fun predicate ctxt statement =
  (case Object_Logic.drop_judgment ctxt (Logic.strip_assums_concl statement) of
    Const (\<^const_name>\<open>Set.member\<close>, _) $ _ $ set => head_name set
  | t => (case head_name t of SOME c => if member (op =) relations c then NONE else SOME c | NONE => NONE));

(* Whether a premise states the same about a smaller expression, as for the continuity of a sum. *)
fun smaller ctxt premise goal =
  is_some (predicate ctxt premise) andalso predicate ctxt premise = predicate ctxt goal andalso
  size_of_term (Logic.strip_assums_concl premise) < size_of_term (Logic.strip_assums_concl goal);

(* Backward search. Apply a fitting rule, close its premises with simple methods, and go on in the
   same way with at most two that stay open. A chain has up to three rules, and short ones come
   first. Rules that only take an expression apart do not count. The result is one proof method for
   each step; all of them work on the first subgoal. *)
fun rule_chain seconds (library as {context = ctxt, ...}: library) goal =
  let
    val timer = Timer.startRealTimer ();
    fun late () = Time.toReal (Timer.checkRealTimer timer) > seconds;
    val rules = rules_of library;
    (* The rules of these collections have the derivative or the limit in a premise. No single one fits a
       goal, so auto gets all of them. *)
    val collections = ["derivative_eq_intros", "tendsto_eq_intros"] |> map_filter (fn name =>
      try (Proof_Context.get_thms ctxt) name |> Option.map (fn thms =>
        (distinct (op =) (map_filter (statement_head ctxt o Logic.strip_imp_concl o Thm.prop_of) thms), name, thms)));
    fun collected c (heads, name, thms) =
      if member (op =) heads c then
        [[], ["field_simps", "power2_eq_square"]] |> map (fn simps =>
          ("(auto intro!: " ^ name ^ (if null simps then "" else " simp: " ^ space_implode " " simps) ^ "; fail)[1]",
            SELECT_GOAL (auto_tac
              (Simplifier.add_simps (maps (Proof_Context.get_thms ctxt) simps) (ctxt addSIs thms)))))
      else [];
    fun methods st =
      [("assumption", assume_tac ctxt), ("(auto; fail)[1]", SELECT_GOAL (auto_tac ctxt)),
       ("fastforce", fast_force_tac ctxt)] @
      (case statement_head ctxt (Logic.concl_of_goal (Thm.prop_of st) 1) of
        SOME c => maps (collected c) collections
      | NONE => []);
    fun close st =
      get_first (fn (text, tac) =>
          if late () then NONE else Option.map (pair text) (first_result 0.5 (SOLVED' tac 1) st))
        (methods st);
    fun close_all st =
      if Thm.nprems_of st = 0 then SOME []
      else Option.mapPartial (fn (text, st') => Option.map (cons text) (close_all st')) (close st);
    (* Many rules have the same premises. *)
    val seen = Unsynchronized.ref (Termtab.empty: string option Termtab.table);
    fun close_premise premise =
      (case Termtab.lookup (!seen) (Thm.term_of premise) of
        SOME result => result
      | NONE =>
          let val result = Option.map #1 (close (Goal.init premise))
          in Unsynchronized.change seen (Termtab.update (Thm.term_of premise, result)); result end);
    fun apply_rule depth parents goal ({name, suffix, thm, open_vars, ...}: rule) =
      let
        fun via suffix make prove_premises =
          first_result 0.5 (fn st => Method.rule_tac ctxt [make ()] [] 1 st) (Goal.init goal)
          |> Option.mapPartial prove_premises
          |> Option.map (cons ("rule " ^ source_name ctxt name ^ suffix));
      in
        if open_vars = 0 then via suffix thm (close_or_search depth parents goal)
        else
          (* Premises that share an unknown depend on each other: close them in order. The second one
             can be the one that determines it, as in "bounded T ==> S <= T ==> bounded S". *)
          (case via suffix thm close_all of
            NONE =>
              if suffix = "" andalso Thm.nprems_of (thm ()) > 1
              then via "[rotated]" (rotate_prems 1 o thm) close_all else NONE
          | result => result)
      end
    and close_or_search depth parents goal st =
      let
        val premises = map (Thm.cprem_of st) (1 upto Thm.nprems_of st)
          |> map (fn premise => (premise, close_premise premise));
        val still_open = map #1 (filter (is_none o #2) premises);
        fun depth_of premise =
          if smaller ctxt (Thm.term_of premise) (Thm.term_of goal) then depth else depth - 1;
        fun steps (_, SOME text) = SOME [text]
          | steps (premise, NONE) = search (depth_of premise) (Thm.term_of goal :: parents) premise;
        fun all_steps [] = SOME []
          | all_steps (premise :: rest) =
              steps premise |> Option.mapPartial (fn texts => Option.map (append texts) (all_steps rest));
      in
        if length still_open > 2 orelse exists (fn premise => depth_of premise = 0) still_open
        then NONE else all_steps premises
      end
    and search depth parents goal =
      if member (op aconv) parents (Thm.term_of goal) then NONE
      else
        fitting ctxt rules (Logic.concl_of_goal (Thm.prop_of (Goal.init goal)) 1)
        |> take (if null parents then 60 else 12)
        |> get_first (fn rule => if late () then NONE else apply_rule depth parents goal rule);
  in
    (case close_premise goal of
      SOME text => SOME [text]
    | NONE => get_first (fn depth => search depth [] goal) [1, 2, 3])
  end;


(** single equations **)

fun subterms (t as Abs _) = subterms (#2 (Term.dest_abs_global t))
  | subterms t = t :: maps subterms (#2 (strip_comb t));

(* An equation of the library that simp does not use by itself, and with which auto solves the goal.
   One of its sides must fit a part of the goal, either as it is or as simp leaves it. Those about
   rare constants come first. Each is tried without and with algebra_simps, which can also reorder
   the terms so that the equation no longer fits. The result is the text after "simp:". *)
fun equation seconds (library as {context = ctxt, facts, ...}: library) goal =
  let
    val timer = Timer.startRealTimer ();
    val thy = Proof_Context.theory_of ctxt;
    val symmetric = Global_Theory.get_thm thy "HOL.sym";
    val st = Goal.init goal;
    val goals = Thm.term_of goal ::
      these (Option.map Thm.prems_of (first_result 2.0 (asm_full_simp_tac ctxt 1) st));
    val parts = fold (fn t => (case head_name t of SOME c => Symtab.cons_list (c, t) | NONE => I))
      (distinct (op aconv) (maps subterms goals)) Symtab.empty;
    val known = Symtab.make_set (fold Term.add_const_names goals []);
    val simp_rules = Symtab.make_set (distinct (op =)
      (map (Thm_Name.print o #1) (Raw_Simplifier.dest_simps (simpset_of ctxt))));
    fun fits pattern other =
      forall (Symtab.defined known) (Term.add_const_names pattern []) andalso
      subset (op =) (Term.add_var_names other [], Term.add_var_names pattern []) andalso
      exists (fn part => Pattern.matches thy (pattern, part))
        (these (Option.map (Symtab.lookup_list parts) (head_name pattern)));
    fun oriented (name as (base, _), thm) =
      if String.isPrefix "local." base orelse Symtab.defined simp_rules (Thm_Name.print name) then []
      else
        (case try HOLogic.dest_Trueprop (Logic.strip_imp_concl (Thm.full_prop_of thm)) of
          SOME (Const (\<^const_name>\<open>HOL.eq\<close>, _) $ left $ right) =>
            let
              val unknown = length (filter_out (Symtab.defined known) (Term.add_const_names (Thm.prop_of thm) []));
              fun candidate pattern suffix rule =
                let
                  val constants = subtract (op =) relations (Term.add_const_names pattern []);
                  val rarest = fold (fn c => fn n => Int.min (mentions library c, n)) constants 1000000;
                in ((rarest, (unknown - length constants, size_of_term (Thm.prop_of thm))),
                    (source_name ctxt name ^ suffix, rule)) end;
              val candidates =
                (if fits left right then [candidate left "" thm] else []) @
                (if fits right left then [candidate right "[symmetric]" (thm RS symmetric)] else []);
            in if null candidates orelse hidden ctxt name then [] else candidates end
        | _ => []);
    val algebra = Named_Theorems.get ctxt \<^named_theorems>\<open>algebra_simps\<close>;
    fun works rules =
      Time.toReal (Timer.checkRealTimer timer) < seconds andalso
      solves 0.5 (SELECT_GOAL (auto_tac (Simplifier.add_simps rules ctxt))) st;
  in
    maps oriented facts
    |> sort (prod_ord int_ord (prod_ord int_ord int_ord) o apply2 #1)
    |> get_first (fn (_, (name, rule)) =>
        if works [rule] then SOME name
        else if works (rule :: algebra) then SOME (name ^ " algebra_simps") else NONE)
  end;

end;
