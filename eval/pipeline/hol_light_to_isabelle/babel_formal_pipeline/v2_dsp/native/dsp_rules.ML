(* Facts that fit a goal. Sledgehammer selects facts by the constants that they share with the goal, so
   among many facts about sums or limits it often misses the one that applies, and its provers are weak
   on facts about functions. The searches here try the fitting facts with fast tactics, several at the
   same time, and return the proof as source text. *)
structure DSP_Rules =
struct

(* With no constant beside these, a fact fits every goal of its kind. The worker is compiled after the
   imports of the target, where a short name can mean something else: FOL_Syntax of the AFP has its own "Not".
   So the worker writes every constant, type and class with its full name. *)
val relations =
 [\<^const_name>\<open>HOL.Trueprop\<close>, \<^const_name>\<open>HOL.eq\<close>, \<^const_name>\<open>HOL.Not\<close>,
  \<^const_name>\<open>Orderings.ord_class.less_eq\<close>, \<^const_name>\<open>Orderings.ord_class.less\<close>,
  \<^const_name>\<open>Set.member\<close>, \<^const_name>\<open>HOL.Ex\<close>, \<^const_name>\<open>HOL.All\<close>,
  \<^const_name>\<open>HOL.conj\<close>, \<^const_name>\<open>HOL.implies\<close>];

(* Take every theorem from the context of the goal. One that is compiled into this file belongs to the theory
   that loads it, and Isabelle does not combine it with a goal of another theory. *)
fun theorem ctxt = Global_Theory.get_thm (Proof_Context.theory_of ctxt);

fun extern_name ctxt = #2 o Proof_Context.markup_extern_fact ctxt;

fun source_name ctxt (thm_name as (name, _)) =
  Thy_Header.print_name' ctxt (extern_name ctxt name) ^ Thm_Name.print_suffix thm_name;

(* A theory can hide a fact, for example by "private". No text can name it then. *)
fun hidden ctxt (name, _: int) = Long_Name.is_hidden (extern_name ctxt name);

fun term_text ctxt t =
  Print_Mode.setmp [] (fn () => Syntax.string_of_term ctxt t) () |> YXML.parse_body |> XML.content_of
  |> space_explode "\n" |> map (perhaps (try (unprefix " "))) |> space_implode " " |> cartouche;

fun head_name t = (case head_of t of Const (c, _) => SOME c | _ => NONE);
fun statement_head ctxt = head_name o Object_Logic.drop_judgment ctxt;
fun constants t = Term.add_const_names t [];
fun characteristic t = subtract (op =) relations (constants t);

(* The value of a search step, or NONE if it fails or needs more time. *)
fun within seconds f x =
  (case Exn.capture (fn () => Timeout.apply (Time.fromReal seconds) f x) () of
    Exn.Res result => result
  | Exn.Exn exn => if Exn.is_interrupt_proper exn then Exn.reraise exn else NONE);

(* A step can narrow an unknown type to a sort that no type has, for instance an inner product space with a
   least element. Isabelle rejects such a proof at its end, so do not go on with it. *)
fun possible st =
  let
    val t = Thm.prop_of st;
    val known = map (fn (a, S) => (TFree (a, S), S)) (Term.add_tfrees t []);
    val sorts = Sorts.union (Sorts.make (map #2 (Term.add_tvars t []))) (Thm.extra_shyps st);
  in null sorts orelse null (#2 (Sign.witness_sorts (Thm.theory_of_thm st) known sorts)) end;

fun first_result seconds tac = within seconds (Option.map #1 o Seq.pull o Seq.filter possible o tac);

fun solves seconds tac st = is_some (first_result seconds (SOLVED' tac 1) st);

fun stopwatch seconds =
  let val timer = Timer.startRealTimer ()
  in fn () => Time.toReal (Timer.checkRealTimer timer) > seconds end;


(** the library **)

(* A fact as a rule for one goal. Its text for the rule method is the name with attributes. The distance is
   what its premises add: variables that do not occur in the conclusion, or a longer statement. *)
type rule =
 {name: Thm_Name.T, attributes: string list, thm: unit -> thm, prop: term, pattern: term,
  open_vars: int, distance: int};

(* A fact as an equation for rewriting the pattern, which is its left side or, if symmetric, its right one. *)
type equation = {name: Thm_Name.T, thm: thm, pattern: term, symmetric: bool};

type library =
 {mentions: int Symtab.table,  (* the number of facts that mention a constant *)
  rules: rule Net.net,  (* by their conclusion *)
  eliminations: (rule * string list) list,  (* facts of the form "obtains x where P x", with the constants of P *)
  definitions: (term * (Thm_Name.T * thm)) list Symtab.table,  (* left sides, by their head *)
  equations: equation list Symtab.table};  (* by the head of the pattern *)

val empty_library : library =
  {mentions = Symtab.empty, rules = Net.empty, eliminations = [], definitions = Symtab.empty,
   equations = Symtab.empty};

(* The constant or the variable of the proof that an equation x_def defines. *)
fun defined_head t =
  (case head_of t of Const (c, _) => SOME c | Free (x, _) => SOME ("free " ^ x) | _ => NONE);

(* The distribution proves the facts about its own constants. A definition that it gives for one type only,
   such as minus_real_def, leads away from them. *)
fun definition ctxt (name as (base, _), thm) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val from_distribution = exists (fn s => String.isPrefix s (Thm.theory_long_name thm)) ["HOL", "Pure", "Main"];
    fun for_one_type (Const (c, T)) = not (Sign.typ_instance thy (Sign.the_const_type thy c, T))
      | for_one_type _ = false;
    fun define left right =
      defined_head left |> Option.mapPartial (fn head =>
        if (from_distribution andalso for_one_type (head_of left)) orelse
          exists_subterm (fn t => head_of t = t andalso defined_head t = SOME head) right
        then NONE else SOME (head, (left, (name, thm))));
  in
    if not (String.isSuffix "_def" base) then NONE
    else
      (case Thm.prop_of thm of
        Const (\<^const_name>\<open>Pure.eq\<close>, _) $ left $ right => define left right
      | Const (\<^const_name>\<open>HOL.Trueprop\<close>, _) $ (Const (\<^const_name>\<open>HOL.eq\<close>, _) $ left $ right) => define left right
      | _ => NONE)
  end;

(* An equivalence is also a rule for each side. *)
fun rules_of_fact ctxt (name, thm) : rule list =
  let
    val [iffD1, iffD2] = map (theorem ctxt) ["HOL.iffD1", "HOL.iffD2"];
    val prop = Thm.full_prop_of thm;
    val concl = Logic.strip_imp_concl prop;
    fun rule pattern attributes growth make =
      if is_none (statement_head ctxt pattern) orelse null (characteristic pattern) then []
      else
        let val open_vars = length (subtract (op =) (Term.add_var_names pattern []) (Term.add_var_names prop []))
        in
          [{name = name, attributes = attributes, thm = make, prop = prop, pattern = pattern,
            open_vars = open_vars, distance = 20 * open_vars + growth}]
        end;
    fun side this other attribute dest =
      rule (HOLogic.mk_Trueprop this) [attribute] (Int.max (0, size_of_term other - size_of_term this))
        (fn () => thm RS dest);
  in
    rule concl [] 0 (fn () => thm) @
    (case try HOLogic.dest_Trueprop concl of
      SOME (Const (\<^const_name>\<open>HOL.eq\<close>, Type (_, [Type (\<^type_name>\<open>HOL.bool\<close>, _), _])) $ left $ right) =>
        side left right "THEN iffD2" iffD2 @ side right left "THEN iffD1" iffD1
    | _ => [])
  end;

fun elimination (name, thm) =
  let
    val prop = Thm.full_prop_of thm;
    val thesis = Logic.strip_imp_concl prop;
    fun assumed premise =
      if Logic.strip_assums_concl premise = thesis then
        (case Logic.strip_assums_hyp premise of [] => NONE | hyps => SOME (distinct (op =) (maps characteristic hyps)))
      else NONE;
  in
    (case try HOLogic.dest_Trueprop thesis of
      SOME (Var _) =>
        (case map_filter assumed (Logic.strip_imp_prems prop) of
          [cs as _ :: _] =>
            SOME ({name = name, attributes = [], thm = fn () => thm, prop = prop, pattern = thesis,
              open_vars = 1, distance = 0}: rule, cs)
        | _ => NONE)
    | _ => NONE)
  end;

(* One side of an equation can be rewritten to the other if it determines all variables. The assumptions
   of a proof are in the simpset or in the goal already. *)
fun equations_of (name as (base, _), thm) =
  (case try HOLogic.dest_Trueprop (Logic.strip_imp_concl (Thm.full_prop_of thm)) of
    SOME (Const (\<^const_name>\<open>HOL.eq\<close>, _) $ left $ right) =>
      let
        fun side symmetric this other =
          (case head_name this of
            SOME c =>
              if subset (op =) (Term.add_var_names other [], Term.add_var_names this [])
              then [(c, {name = name, thm = thm, pattern = this, symmetric = symmetric}: equation)] else []
          | NONE => []);
      in if String.isPrefix "local." base then [] else side false left right @ side true right left end
  | _ => []);

fun add_fact ctxt (fact as (_, thm)) ({mentions, rules, eliminations, definitions, equations}: library) : library =
  {mentions = fold (fn c => Symtab.map_default (c, 0) (fn n => n + 1)) (constants (Thm.prop_of thm)) mentions,
   rules = fold (fn rule => Net.insert_term (K false) (#pattern rule, rule)) (rules_of_fact ctxt fact) rules,
   eliminations = the_list (elimination fact) @ eliminations,
   definitions = fold Symtab.cons_list (the_list (definition ctxt fact)) definitions,
   equations = fold Symtab.cons_list (equations_of fact) equations};

(* The facts of the proof itself that are not in the given tables. "this" changes with every step. *)
fun own_facts ctxt earlier =
  Facts.dest_static false earlier (Proof_Context.facts_of ctxt)
  |> filter_out (fn (name, _) => Long_Name.base_name name = Auto_Bind.thisN)
  |> map (apsnd (map (Thm.transfer' ctxt)));

(* All facts of a context. A collection such as continuous_intros counts with its first members only: the
   others have their own names. *)
fun library ctxt =
  Find_Theorems.all_facts_of ctxt
  |> filter (fn ((name, i), _) => i <= 5 andalso Long_Name.base_name name <> Auto_Bind.thisN)
  |> (fn facts => fold (add_fact ctxt) facts empty_library);

(* The same with the facts that the proof has added since. *)
fun extend ctxt earlier = own_facts ctxt earlier |> maps Thm_Name.make_list |> fold (add_fact ctxt);

fun mentions ({mentions, ...}: library) c = the_default 0 (Symtab.lookup mentions c);


(** the goal **)

(* A goal for the searches, and the methods that lead to it. *)
type goal = {preparation: string list, goal: cterm};

(* The first subgoal as a goal of its own, with the chained facts as premises. The goal of an obtain
   becomes an existential statement, because the library states its facts in this form. *)
fun start proof : goal =
  let
    val {context = ctxt, facts, goal} = Proof.goal proof;
    val inserted = the_default goal (first_result 1.0 (Method.insert_tac ctxt facts 1) goal);
  in
    (case first_result 1.0 (Atomize_Elim.atomize_elim_tac ctxt 1) inserted of
      SOME st => if Thm.eq_thm_prop (st, inserted) then ([], inserted) else (["atomize_elim"], st)
    | NONE => ([], inserted))
    |> (fn (preparation, st) => {preparation = preparation, goal = Thm.cprem_of st 1})
  end;

(* The rule "that" of an obtain. It says nothing about the goal. *)
fun is_obtain_rule prop =
  (case try HOLogic.dest_Trueprop (Logic.strip_imp_concl (Term.strip_all_body prop)) of
    SOME (Free (x, _)) => String.isPrefix Auto_Bind.thesisN x
  | SOME (Var _) => true
  | SOME (Bound _) => true
  | _ => false);

fun literal_fact ctxt thm = term_text ctxt (Thm.prop_of (Thm.forall_intr_vars thm));

(* The goal with further facts, given with their source text, as premises. *)
fun insert_facts ctxt facts ({preparation, goal}: goal) : goal option =
  let
    val hyps = Logic.strip_assums_hyp (Thm.term_of goal);
    fun useful prop = not (is_obtain_rule prop orelse can Logic.dest_equals prop orelse member (op aconv) hyps prop);
    val new = facts |> filter (exists (useful o Thm.prop_of) o #2) |> distinct (eq_fst (op =));
  in
    if null new then NONE
    else
      first_result 1.0 (Method.insert_tac ctxt (maps #2 new) 1) (Goal.init goal) |> Option.map (fn st =>
        {preparation = preparation @ ["insert " ^ space_implode " " (map #1 new)], goal = Thm.cprem_of st 1})
  end;

fun fact_text ctxt (name, _: thm list) = source_name ctxt (name, 0);

(* The assumptions of the enclosing blocks. One can be without a name: inside an obtain, "that" is the rule
   of this obtain and no longer the "if" around it. *)
fun assumptions ctxt =
  let
    val props = Termtab.make_set (map Thm.prop_of (Assumption.all_prems_of ctxt));
    val named = own_facts ctxt [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
      |> filter (forall (Termtab.defined props o Thm.prop_of) o #2)
      |> sort (rev_order o int_ord o apply2 (length o #2));
    fun add (fact as (_, thms)) (facts, covered) =
      if forall (Termtab.defined covered o Thm.prop_of) thms then (facts, covered)
      else ((fact_text ctxt fact, thms) :: facts, fold (Termtab.insert_set o Thm.prop_of) thms covered);
    val (facts, covered) = fold add named ([], Termtab.empty);
    val unnamed = Assumption.all_prems_of ctxt |> filter_out (Termtab.defined covered o Thm.prop_of);
  in rev facts @ map (fn thm => (literal_fact ctxt thm, [thm])) unnamed end;

(* All that the proof has established so far. *)
fun claims ctxt earlier = own_facts ctxt earlier |> map (fn fact => (fact_text ctxt fact, #2 fact));

(* Which definitions to unfold: only those of variables that the proof has defined, also those of constants
   that only the conclusion has, or all. *)
datatype unfolding = Variables | Conclusion | Everything;

(* These definitions, also those of the constants in them. A constant with many facts is better known by
   these than by its definition. *)
fun definitions_for ctxt ({definitions, mentions = known, ...}: library) which goal =
  let
    val thy = Proof_Context.theory_of ctxt;
    val hyps = Logic.strip_assums_hyp goal;
    fun occurs (Const (c, T)) = exists_Const (fn (c', T') => c = c' andalso Sign.typ_instance thy (T', T))
      | occurs t = exists_subterm (fn u => u = t);
    fun suitable (head as Const (c, T)) =
          which <> Variables andalso
          (the_default 0 (Symtab.lookup known c) <= 150 orelse
            not (Sign.typ_instance thy (Sign.the_const_type thy c, T))) andalso
          not (which = Conclusion andalso exists (occurs head) hyps)
      | suitable _ = true;
    fun definitions_in t =
      fold_aterms (fn u => (case defined_head u of SOME h => insert (op =) h | NONE => I)) t []
      |> maps (Symtab.lookup_list definitions)
      |> filter (fn (left, (name, _)) =>
          suitable (head_of left) andalso occurs (head_of left) t andalso not (hidden ctxt name))
      |> map #2;
    fun round 0 found _ = found
      | round n found t =
          (case subtract (eq_fst (op =)) found (definitions_in t) of
            [] => found
          | new => round (n - 1) (found @ new) (Logic.list_implies (map (Thm.prop_of o #2) new, t)));
  in round 4 [] goal |> map (apfst (source_name ctxt)) end;

fun unfold_with ctxt definitions ({preparation, goal}: goal) : goal option =
  (case definitions of
    [] => NONE
  | _ =>
      first_result 2.0 (Local_Defs.unfold_tac ctxt (map #2 definitions)) (Goal.init goal)
      |> Option.mapPartial (fn st =>
          if Thm.nprems_of st <> 1 then NONE
          else SOME {preparation = preparation @ ["unfold " ^ space_implode " " (map #1 definitions)],
                     goal = Thm.cprem_of st 1}));

fun unfolded ctxt library which (goal: goal) =
  unfold_with ctxt (definitions_for ctxt library which (Thm.term_of (#goal goal))) goal;

(* The goal as simp leaves it. The library states many facts in this form. *)
fun simplified ctxt ({preparation, goal}: goal) : goal option =
  first_result 2.0 (CHANGED_PROP (asm_full_simp_tac ctxt 1)) (Goal.init goal)
  |> Option.mapPartial (fn st =>
      if Thm.nprems_of st <> 1 then NONE
      else SOME {preparation = preparation @ ["simp"], goal = Thm.cprem_of st 1});


(** chains of rules **)

(* The conclusion of a goal, with variables for its parameters. *)
fun conclusion goal =
  let val t = Thm.term_of goal
  in subst_bounds (rev (map (fn (x, T) => Free (x ^ "'dsp", T)) (Logic.strip_params t)), Logic.strip_assums_concl t) end;

(* The rules whose conclusion has the given one as an instance, or its equation the other way round. The
   closest come first: little is left to instantiate, and no variable occurs in premises only. *)
fun fitting ctxt ({rules, ...}: library) concl =
  let
    val thy = Proof_Context.theory_of ctxt;
    val sym = theorem ctxt "HOL.sym";
    fun symmetric ({name, attributes, thm, prop, pattern, open_vars, distance}: rule) : rule =
      {name = name, attributes = attributes @ ["symmetric"], thm = fn () => thm () RS sym, prop = prop,
       pattern = pattern, open_vars = open_vars, distance = distance};
    fun closeness concl (rule as {name, pattern, distance, ...}: rule) =
      let
        val (_, instance) = Pattern.match thy (pattern, concl) (Vartab.empty, Vartab.empty);
        val instantiated = Vartab.fold (fn (_, (_, t)) => fn n => size_of_term t + n) instance 0;
      in if hidden ctxt name then NONE else SOME (instantiated + distance, rule) end
      handle Pattern.MATCH => NONE | TERM _ => NONE | TYPE _ => NONE;
    fun same ((_, a: rule), (_, b: rule)) = #attributes a = #attributes b andalso #prop a aconv #prop b;
    fun matching concl = map_filter (closeness concl) (Net.match_term rules concl);
    val swapped =
      (case Object_Logic.drop_judgment ctxt concl of
        Const (\<^const_name>\<open>HOL.eq\<close>, T) $ left $ right =>
          if domain_type T = HOLogic.boolT then []
          else matching (HOLogic.mk_Trueprop (Const (\<^const_name>\<open>HOL.eq\<close>, T) $ right $ left)) |> map (apsnd symmetric)
      | _ => []);
  in matching concl @ swapped |> sort (int_ord o apply2 #1) |> distinct same end;

(* Rules that fit but for one argument, such as the value of an integral, and the methods that make the
   equation of the two values a premise of its own. *)
fun fitting_but_one ctxt ({rules, ...}: library) goal =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concl = conclusion goal;
    val (head, args) = strip_comb (Object_Logic.drop_judgment ctxt concl);
    val back_subst = theorem ctxt "HOL.back_subst";
    fun with_arg i x = HOLogic.mk_Trueprop (list_comb (head, nth_map i (K x) args));
    fun at i =
      let
        val T = fastype_of (nth args i);
        val hole = Var (("dsp_hole", 0), T);
        val context = Abs ("y", T, HOLogic.dest_Trueprop (abstract_over (Free ("dsp_hole", T), with_arg i (Free ("dsp_hole", T)))));
        fun fits ({name, pattern, ...}: rule) =
          (case try (strip_comb o Object_Logic.drop_judgment ctxt) pattern of
            SOME (head', args') =>
              length args' = length args andalso not (is_Var (nth args' i)) andalso not (hidden ctxt name) andalso
              Pattern.matches thy (HOLogic.mk_Trueprop (list_comb (head', nth_map i
                (fn t => Var (("dsp_hole", 0), fastype_of t)) args')), concl)
          | NONE => false) handle TERM _ => false | TYPE _ => false;
        val candidates = Net.unify_term rules (with_arg i hole) |> filter fits
          |> map (fn rule as {distance, pattern, ...} => (distance + size_of_term pattern, rule))
          |> sort (int_ord o apply2 #1);
      in
        if null candidates then []
        else
          (case try (infer_instantiate ctxt [(("P", 0), Thm.cterm_of ctxt context)]) back_subst of
            SOME thm => map (pair ("rule back_subst[where P=" ^ term_text ctxt context ^ "]", thm)) (take 20 candidates)
          | NONE => [])
      end;
  in
    if is_none (statement_head ctxt concl) orelse null (characteristic concl) then []
    else maps at (filter (fn i => null (binder_types (fastype_of (nth args i)))) (0 upto length args - 1))
  end;

(* Facts of the form "obtains x where P x" whose P is about the constants of an existential goal. *)
fun fitting_eliminations ctxt (library as {eliminations, ...}: library) goal =
  (case Object_Logic.drop_judgment ctxt (conclusion goal) of
    Const (\<^const_name>\<open>HOL.Ex\<close>, _) $ body =>
      let
        val known = constants body;
        fun rarity (_, cs) = fold (fn c => fn n => Int.min (mentions library c, n)) cs 1000000;
      in
        filter (fn ({name, ...}, cs) => not (null cs) andalso subset (op =) (cs, known) andalso not (hidden ctxt name)) eliminations
        |> sort (int_ord o apply2 rarity) |> take 40 |> map (fn (rule, _) => (0, rule))
      end
  | _ => []);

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

fun rule_text ctxt ({name, attributes, ...}: rule) more =
  "rule " ^ source_name ctxt name ^ (case attributes @ more of [] => "" | atts => enclose "[" "]" (commas atts));

(* A subgoal: solved by methods, or open with the goals that led to it and the number of rules left. *)
datatype part = Solved of string list | Open of {goal: cterm, parents: term list, depth: int};
type node = {cost: int, parts: part list};

fun first_open parts = get_first (fn Open part => SOME part | _ => NONE) parts;
fun methods_of parts = maps (fn Solved methods => methods | Open _ => []) parts;

(* Backward search from several forms of a goal. Apply a fitting rule, close its premises with cheap methods,
   and go on in the same way with at most two that stay open. A chain has up to three rules. Rules that only
   take an expression apart do not count. The search goes on with the node whose rules are closest and whose
   open subgoals are smallest, and there it also tries stronger methods. The result is one proof method for
   each step, and all of them work on the first subgoal. The search ends after the given time, and another
   call goes on from there. *)
fun rule_chain ctxt library (forms: (int * goal) list) =
  let
    fun size goal = size_of_term (Logic.strip_assums_concl (Thm.term_of goal));
    fun ground goal = null (Term.add_vars (Thm.term_of goal) []);
    val introductions = map (theorem ctxt) ["HOL.conjI", "HOL.allI", "HOL.impI", "Set.ballI"];

    val known = [("assumption", assume_tac ctxt), ("fact", Proof_Context.some_fact_tac ctxt)];
    val cheap = known @ [("(simp; fail)[1]", asm_full_simp_tac ctxt), ("(auto; fail)[1]", SELECT_GOAL (auto_tac ctxt))];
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
    fun strong goal =
      [("(auto; fail)[1]", SELECT_GOAL (auto_tac ctxt)), ("fastforce", fast_force_tac ctxt)] @
      (case statement_head ctxt (conclusion goal) of
        SOME c => maps (collected c) collections
      | NONE => []);

    (* Many rules have the same premises. *)
    val closed = Synchronized.var "DSP_Rules.closed" (Termtab.empty: string option Termtab.table);
    fun close goal =
      (case Termtab.lookup (Synchronized.value closed) (Thm.term_of goal) of
        SOME result => result
      | NONE =>
          let
            val result = cheap |> get_first (fn (text, tac) =>
              if solves 0.15 tac (Goal.init goal) then SOME text else NONE);
          in Synchronized.change closed (Termtab.update (Thm.term_of goal, result)); result end);

    fun part_of (outer as {goal, parents, depth}) premise =
      (case close premise of
        SOME text => SOME (Solved [text])
      | NONE =>
          let val left = if smaller ctxt (Thm.term_of premise) (Thm.term_of goal) then depth else depth - 1;
          in
            if left = 0 orelse member (op aconv) (Thm.term_of goal :: parents) (Thm.term_of premise) then NONE
            else SOME (Open {goal = premise, parents = Thm.term_of goal :: parents, depth = left})
          end);
    (* The premises from the i-th on. One with an unknown needs a closer that determines it: an assumption or
       a fact, and after an "obtains" fact also a proof of the goal from what this fact gives. *)
    fun settle closers outer i left st =
      if i > Thm.nprems_of st then SOME []
      else
        let val premise = Thm.cprem_of st i in
          if ground premise then
            (case part_of outer premise of
              SOME (part as Open _) =>
                if left = 0 then NONE else Option.map (cons part) (settle closers outer (i + 1) (left - 1) st)
            | SOME part => Option.map (cons part) (settle closers outer (i + 1) left st)
            | NONE => NONE)
          else
            closers |> get_first (fn (text, tac) =>
              within 0.2 (SOME o Seq.list_of o Seq.take 4 o Seq.filter possible o tac i) st |> these
              |> get_first (fn st' => Option.map (cons (Solved [text])) (settle closers outer i left st')))
        end;
    fun apply_rule closers outer (previous, st) (rule as {thm, open_vars, ...}: rule) =
      let
        fun applied k = first_result 0.2 (fn st => Method.rule_tac ctxt [rotate_prems k (thm ())] [] 1 st) st;
        (* Premises that share an unknown depend on each other. Start with one that an assumption solves,
           as with the second in "bounded T ==> S <= T ==> bounded S". *)
        fun starts st =
          if open_vars = 0 orelse Thm.nprems_of st < 2 then [0]
          else
            let val others = 1 upto (Thm.nprems_of st - 1) |> filter (fn k =>
              not (ground (Thm.cprem_of st (k + 1))) andalso is_some (first_result 0.1 (assume_tac ctxt (k + 1)) st))
            in 0 :: take 3 others end;
        fun via k =
          applied k |> Option.mapPartial (settle closers outer 1 2)
          |> Option.map (cons (Solved (previous @ [rule_text ctxt rule (if k = 0 then [] else ["rotated " ^ string_of_int k])])));
      in applied 0 |> Option.mapPartial (get_first via o starts) end;

    (* A rule with an unknown in its premises fails at once if no assumption or fact determines it. It ranks
       behind the others, so it does not count against them. *)
    fun closest n rules =
      let val (undetermined, determined) = List.partition (fn (_, {open_vars, ...}: rule) => open_vars > 0) rules
      in take n determined @ take n undetermined end;

    (* The ways to go on with an open subgoal, each with its cost. *)
    fun alternatives (outer as {goal, parents, ...}) =
      let
        val st = Goal.init goal;
        val top = null parents;
        val head = head_name (Object_Logic.drop_judgment ctxt (conclusion goal));
        fun with_rule extra start (cost, rule) () = Option.map (pair (cost + extra)) (apply_rule known outer start rule);
        fun eliminate (_, rule) () =
          Option.map (pair 0) (apply_rule (known @ [("fast", fast_tac ctxt)]) outer ([], st) rule);
        (* Take the logical structure of the goal apart. *)
        fun introduction () =
          first_result 0.2 (REPEAT_ALL_NEW (match_tac ctxt introductions) 1) st |> Option.map (fn st' =>
            (0, Solved ["(intro conjI allI impI ballI)[1]"] :: map (fn i =>
              let val part = Thm.cprem_of st' i in
                (case close part of
                  SOME text => Solved [text]
                | NONE => Open {goal = part, parents = parents, depth = #depth outer})
              end) (1 upto Thm.nprems_of st')));
      in
        if head = SOME \<^const_name>\<open>HOL.conj\<close> then [introduction]
        else
          (if member (op =) [SOME \<^const_name>\<open>HOL.All\<close>, SOME \<^const_name>\<open>HOL.implies\<close>, SOME \<^const_name>\<open>Set.Ball\<close>] head
           then [introduction] else []) @
          map (fn (text, tac) => fn () => if solves 0.5 tac st then SOME (0, [Solved [text]]) else NONE) (strong goal) @
          map (with_rule 0 ([], st)) (closest (if top then 80 else 15) (fitting ctxt library (conclusion goal))) @
          (if not top andalso head <> SOME \<^const_name>\<open>HOL.eq\<close> then []
           else
             take (if top then 40 else 8) (fitting_but_one ctxt library goal) |> map_filter (fn ((text, thm), rule) =>
               first_result 0.2 (resolve_tac ctxt [thm] 1) st
               |> Option.map (fn st' => with_rule 15 ([text], st') rule))) @
          (if top then map eliminate (fitting_eliminations ctxt library goal) else [])
      end;

    val expanded = Synchronized.var "DSP_Rules.expanded" (Termtab.empty: node list Termtab.table);
    fun lookup {goal, parents = _, depth = _} = Termtab.lookup (Synchronized.value expanded) (Thm.term_of goal);
    fun add_result {goal, parents = _, depth = _} results =
      Synchronized.change expanded (Termtab.map_default (Thm.term_of goal, []) (append results));

    fun node_of (cost, parts) : node =
      {cost = cost + fold (fn Open {goal, ...} => (fn n => n + size goal + 5) | _ => I) parts 0, parts = parts};
    (* The node with an alternative in place of its first open subgoal. *)
    fun replace {cost, parts} {goal, parents = _, depth = _} {cost = more, parts = new} : node =
      let val (previous, rest) = chop_prefix (fn Open _ => false | _ => true) parts
      in {cost = cost - size goal - 5 + more, parts = previous @ new @ tl rest} end;
    val nodes = Unsynchronized.ref (forms |> map (fn (cost, {preparation, goal}) =>
      node_of (cost, [Solved preparation, Open {goal = goal, parents = [], depth = 3}])));
    fun search late =
      if late () orelse null (!nodes) then NONE
      else
        let
          val (batch, rest) = chop 4 (!nodes);
          val opens = map (fn node => (the (first_open (#parts node)), node)) batch;
          val new = distinct (fn ((a, _), (b, _)) => #goal a aconvc #goal b) opens |> map #1 |> filter (is_none o lookup);
          val _ = List.app (fn part => add_result part []) new;
          fun finished ({parts, ...}: node) = if is_none (first_open parts) then SOME (methods_of parts) else NONE;
          fun run (part, task) =
            task () |> Option.mapPartial (fn result =>
              let val alternative = node_of result in
                add_result part [alternative];
                if is_some (first_open (#parts alternative)) then NONE
                else opens |> get_first (fn (part', node) =>
                  if #goal part aconvc #goal part' then finished (replace node part' alternative) else NONE)
              end);
          val stopped = Synchronized.var "DSP_Rules.stopped" false;
          fun run_in_time task = if late () then (Synchronized.change stopped (K true); NONE) else run task;
          fun continue (part, node) =
            let val results = these (lookup part)
            in map (replace node part) (case filter (is_some o finished) results of [] => results | solved :: _ => [solved]) end;
        in
          (case Par_List.get_some run_in_time (maps (fn part => map (pair part) (alternatives part)) new) of
            SOME methods => (nodes := rest; SOME methods)
          | NONE =>
              if Synchronized.value stopped then
                (* Some alternatives are missing, so the next call starts with these nodes again. *)
                (List.app (fn {goal, ...} => Synchronized.change expanded (Termtab.delete_safe (Thm.term_of goal))) new;
                 NONE)
              else
                let val (closed, still_open) = List.partition (is_some o finished) (maps continue opens) in
                  nodes := sort (int_ord o apply2 #cost) (still_open @ rest);
                  (case closed of node :: _ => finished node | [] => search late)
                end)
        end;
  in search o stopwatch end;


(** single equations **)

fun subterms (t as Abs _) = subterms (#2 (Term.dest_abs_global t))
  | subterms t = t :: maps subterms (#2 (strip_comb t));

(* A function without its last arguments. An equation such as c.rep_eq from a lift_definition is about it. *)
fun partial_applications t =
  let val (f, args) = strip_comb t
  in map (fn n => list_comb (f, take n args)) (1 upto length args - 1) end;

(* An attempt to solve a goal: the methods, and the tactic with its time limit. *)
type attempt = {methods: string list, seconds: real, tac: int -> tactic, goal: cterm};

(* Make the attempts in their order, one on each thread. The search ends after the given time, and another
   call goes on from there. *)
fun in_turn (attempts: attempt list) =
  let
    val left = Unsynchronized.ref (map_index I attempts);
    fun search late =
      let
        val made = Synchronized.var "DSP_Rules.made" Inttab.empty;
        fun run (i, {methods, seconds, tac, goal, ...}: attempt) =
          if late () then NONE
          else
            (Synchronized.change made (Inttab.update (i, ()));
             if solves seconds tac (Goal.init goal) then SOME methods else NONE);
        val result = Par_List.get_some run (!left);
        val _ = left := filter_out (Inttab.defined (Synchronized.value made) o #1) (!left);
      in result end;
  in search o stopwatch end;

fun auto_attempt ctxt seconds ({preparation, goal}: goal) rules simps splits intros : attempt =
  let
    val get = maps (Proof_Context.get_thms ctxt);
    fun option _ [] = "" | option name facts = " " ^ name ^ ": " ^ space_implode " " facts;
    fun tac i st =
      let val ctxt' = fold Splitter.add_split (get splits)
        (Simplifier.add_simps (map #2 rules) (Simplifier.add_simps (get simps) ctxt)) addSIs get intros
      in SELECT_GOAL (auto_tac ctxt') i st end;
  in
    {seconds = seconds, goal = goal, tac = tac,
     methods = preparation @
      ["(auto" ^ option "simp" (map #1 rules @ simps) ^ option "split" splits ^ option "intro!" intros ^ "; fail)[1]"]}
  end;

(* The equations of the library that simp does not use by itself and that could help with a goal. Their
   pattern must fit a part of the goal, either as it is or as simp leaves it. Definitions come first, then
   the equations about rare constants. The searches have no time for the equations between functions. *)
fun closest_equations functions ctxt (library as {equations, ...}: library) ({goal, ...}: goal) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val goals = Thm.term_of goal ::
      these (Option.map Thm.prems_of (first_result 2.0 (asm_full_simp_tac ctxt 1) (Goal.init goal)));
    val terms = distinct (op aconv) (maps subterms goals);
    val parts = fold (fn t => (case head_name t of SOME c => Symtab.cons_list (c, t) | NONE => I))
      (if functions then terms @ distinct (op aconv) (maps partial_applications terms) else terms) Symtab.empty;
    val known = Symtab.make_set (maps constants goals);
    val simp_rules = Symtab.make_set (distinct (op =)
      (map (Thm_Name.print o #1) (Raw_Simplifier.dest_simps (simpset_of ctxt))));
    fun candidate ts (equation as {name as (base, _), thm, pattern, ...}: equation) =
      if not (forall (Symtab.defined known) (constants pattern)) orelse
        not (exists (fn t => Pattern.matches thy (pattern, t)) ts) orelse
        Symtab.defined simp_rules (Thm_Name.print name) orelse hidden ctxt name
      then NONE
      else
        let
          val cs = characteristic pattern;
          val rarest =
            if String.isSuffix "_def" base then 0
            else fold (fn c => fn n => Int.min (mentions library c, n)) cs 1000000;
          val unknown = length (filter_out (Symtab.defined known) (constants (Thm.prop_of thm)));
        in
          SOME ((rarest, (unknown - length cs, size_of_term (Thm.prop_of thm))), equation)
        end;
  in
    maps (fn (c, ts) => map_filter (candidate ts) (Symtab.lookup_list equations c)) (Symtab.dest parts)
    |> sort (prod_ord int_ord (prod_ord int_ord int_ord) o apply2 #1) |> map #2
  end;

(* The same as rewrite rules, with their text. *)
fun fitting_equations ctxt library goal =
  let val sym = theorem ctxt "HOL.sym"
  in closest_equations false ctxt library goal |> map (fn {name, thm, symmetric, ...} =>
    if symmetric then (source_name ctxt name ^ "[symmetric]", thm RS sym) else (source_name ctxt name, thm))
  end;

(* One equation of the library with which auto solves one of the forms. The forms take turns. The first one
   is the goal itself, which needs the least time, so it gets three attempts for one of each other form. The
   second list tries the same with rules that reorder the terms of a sum or a product. *)
fun equation_attempts ctxt library (forms: goal list) =
  let
    val found = Par_List.map (fn form => (form, fitting_equations ctxt library form)) forms;
    fun attempts simps (form, rules) = map (fn rule => auto_attempt ctxt 0.3 form [rule] simps [] []) rules;
    fun take_turns lists =
      map_index I lists
      |> maps (fn (i, list) => map_index (fn (n, attempt) => (if i = 0 then n div 3 else n, attempt)) list)
      |> sort (int_ord o apply2 #1) |> map #2;
    fun sums ({goal, ...}: goal, _) =
      member (op =) (constants (Thm.term_of goal)) \<^const_name>\<open>Groups_Big.comm_monoid_add_class.sum\<close>;
  in
    (take_turns (map (attempts []) found),
     take_turns (map (attempts ["algebra_simps"]) found @
       map (attempts ["algebra_simps", "sum.distrib", "sum_subtractf", "sum_distrib_left", "sum_distrib_right"])
         (filter sums found)))
  end;


(** all searches **)

(* The forms of a goal in which the searches look for fitting facts, each with a cost: as it is, with the
   assumptions of the enclosing blocks, with definitions unfolded, and as simp leaves it. An equation needs
   only some of them, because it applies inside a goal and auto also simplifies. The goal with all that the
   proof has established is only for auto. *)
fun forms_of ctxt library earlier cited proof =
  let
    val goal = start proof;
    val full = insert_facts ctxt (cited @ assumptions ctxt) goal;
    val base = the_default goal full;
    fun unfold cost which = Option.map (pair cost) (unfolded ctxt library which base);
    (* The rules about a predicate or a set are for products, not for squares. *)
    val squares =
      if is_none (predicate ctxt (Thm.term_of (#goal base))) orelse
        not (exists_subterm (fn t => (case t of
          Const (\<^const_name>\<open>Power.power_class.power\<close>, _) $ _ $ n => (case try HOLogic.dest_number n of SOME (_, 2) => true | _ => false)
        | _ => false)) (Logic.strip_assums_concl (Thm.term_of (#goal base))))
      then NONE
      else unfold_with ctxt [("power2_eq_square", theorem ctxt "Power.monoid_mult_class.power2_eq_square")] base;
    val unfolded = map_filter I [unfold 5 Variables, unfold 10 Conclusion, unfold 15 Everything];
    fun same (a: goal, b: goal) = #goal a aconvc #goal b;
  in
    {for_rules = (0, goal) :: the_list (Option.map (pair 10) full) @ unfolded @
        the_list (Option.map (pair 10) squares) @ the_list (Option.map (pair 15) (simplified ctxt base))
        |> distinct (same o apply2 #2),
     for_equations = distinct same (goal :: base :: map #2 unfolded),
     informed = insert_facts ctxt (claims ctxt earlier) base}
  end;

(* auto with more time than inside a chain, for forms that the fixed methods of the worker have not seen. *)
fun automation ctxt (forms: goal list) =
  let
    fun auto simps splits intros form = auto_attempt ctxt 2.0 form [] simps splits intros;
    fun fastforce {preparation, goal} : attempt =
      {methods = preparation @ ["fastforce"], seconds = 2.0, tac = fast_force_tac ctxt, goal = goal};
  in
    maps (fn attempt => map attempt forms)
      [auto [] [] [], fastforce, auto ["algebra_simps", "power2_eq_square"] ["if_splits"] [], auto [] [] ["sum.cong"]]
  end;

(* The searches on all threads: those that often find a proof at once, and those for a goal that Sledgehammer
   cannot prove. The facts of the proof are those that the earlier tables do not have. *)
fun searches ctxt library earlier cited proof =
  let
    val {for_rules, for_equations, informed} = forms_of ctxt library earlier cited proof;
    val chain = rule_chain ctxt library for_rules;
    val found = Lazy.lazy (fn () => equation_attempts ctxt library for_equations |> apply2 in_turn);
    fun equation which seconds () = which (Lazy.force found) seconds;
  in
    ([("chain of library rules", fn () => chain 4.0),
      ("automation", fn () => in_turn (automation ctxt (the_list informed @ map #2 (tl for_rules))) 3.0),
      ("library equation", equation #1 7.0)],
     [("longer chain of library rules", fn () => chain 12.0),
      ("library equation with algebra", equation #2 3.0),
      ("more library equations", equation #1 3.0)])
  end;

(* Facts for Sledgehammer that its relevance filter can miss: the rules that fit the goal, and the definitions. *)
fun hints ctxt library proof =
  let
    val goal = Logic.get_goal (Thm.prop_of (#goal (Proof.goal proof))) 1;
    fun reference (name, i) = if i = 0 then Facts.named name else Facts.Named ((name, Position.none), SOME [Facts.Single i]);
    val rules = fitting ctxt library (conclusion (Thm.cterm_of ctxt goal)) |> take 12 |> map (reference o #name o #2);
  in distinct (op =) rules end;


(** for a model that goes on where the search stopped **)

(* The assumptions, and all that the proof has added to the facts of its target, the oldest first: the text
   that cites it, and the statement. A part of a longer fact such as assms does not come again if it has a
   name of its own. An assumption without a name is cited by its statement. *)
fun cited_facts ctxt earlier target =
  let
    val given = Termtab.make_set (map Thm.prop_of (Assumption.all_prems_of ctxt));
    (* A target in a locale starts with all facts of this locale. *)
    fun of_proof (name, thms) =
      not (Facts.defined (Proof_Context.facts_of target) name) orelse
      forall (Termtab.defined given o Thm.prop_of) thms;
    val by_age = Name_Space.entry_ord (Facts.space_of (Proof_Context.facts_of ctxt)) o apply2 #1;
    fun members (name, thms) =
      map_index (fn (i, thm) => (name, (if length thms = 1 then 0 else i + 1, thm))) thms;
    fun add (member as (_, (_, thm))) (found, known) =
      if Termtab.defined known (Thm.prop_of thm) then (found, known)
      else (member :: found, Termtab.insert_set (Thm.prop_of thm) known);
    val (named, known) = ([], Termtab.empty)
      |> fold add (maps members (sort (int_ord o apply2 (length o #2)) (filter of_proof (own_facts ctxt earlier))));
    (* The assumption behind a definition of the proof has a named version, such as f_def. *)
    val unnamed = map Thm.prop_of (Assumption.all_prems_of ctxt)
      |> filter_out (fn prop => Termtab.defined known prop orelse can Logic.dest_equals prop);
  in
    map (fn prop => (term_text ctxt prop, prop)) unnamed @
    map (fn (name, (i, thm)) => (source_name ctxt (name, i), Thm.prop_of thm)) (sort by_age (rev named))
  end;

(* The variables of the proof, each with its type. *)
fun variables ctxt =
  Variable.dest_fixes ctxt |> map_filter (fn (x, internal) =>
    if String.isPrefix Auto_Bind.thesisN x orelse Variable.intern_fixed ctxt x <> internal then NONE
    else Option.map (pair x) (Variable.default_type ctxt internal));

(* The library facts closest to a goal: rules by their conclusion, and equations by a part of the goal. A
   definition is of use where it unfolds a constant of the goal, unless it says how Isabelle has built 0 or +
   for one type, or where it names a larger part of the goal. A part such as "x = 0" has a name as well. *)
fun closest_facts ctxt library proof =
  let
    val goal = start proof;
    val thy = Proof_Context.theory_of ctxt;
    val space = Facts.space_of (Global_Theory.facts_of thy);
    fun from_distribution name =
      let val theory = the_default "" (try (Name_Space.theory_name {long = true} space) name)
      in exists (fn s => String.isPrefix s theory) ["HOL", "Pure", "Main"] end;
    fun for_one_type t =
      (case head_of (Object_Logic.drop_judgment ctxt t) of
        Const const => exists (fn Type _ => true | _ => false) (Sign.const_typargs thy const)
      | _ => false);
    fun shown unfolds pattern (name as (base, _)) prop =
      if not (String.isSuffix "_def" base) orelse
        (if unfolds then not (from_distribution base andalso for_one_type pattern)
         else length (characteristic pattern) >= 2)
      then SOME (source_name ctxt name, prop) else NONE;
  in
    (fitting ctxt library (conclusion (#goal goal)) |> map_filter (fn (_, {name, attributes, prop, pattern, ...}) =>
      shown (attributes = ["THEN iffD2"]) pattern name prop),
     closest_equations true ctxt library goal |> map_filter (fn {name, thm, symmetric, pattern} =>
      shown (not symmetric) pattern name (Thm.full_prop_of thm)))
  end;

end;
