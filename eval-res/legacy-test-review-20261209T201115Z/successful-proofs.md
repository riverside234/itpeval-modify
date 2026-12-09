# Latest successful proofs

6 of 11 latest tests verified.

Style verdicts come from a static screen. The checked proof text is included for review.

## hol-most-match / Canonical_Models / `compact_canon_qfree`

Run `eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/canonical-models-compact-canon-qfree/direct-p15` at 2026-11-04T04:48:34+00:00

Passes the basic style screen. Structured Isar proof, 83 lines and 20 `have`/`show` steps.

~~~isabelle
lemma compact_canon_qfree:
  assumes qf: \<open>\<Phi> \<subseteq> {\<phi>. qfree \<phi>}\<close>
  and int: \<open>\<And>\<Psi>. \<lbrakk>finite \<Psi>; \<Psi> \<subseteq> \<Phi>\<rbrakk> 
             \<Longrightarrow> \<exists>\<M>::'a intrp. is_interpretation (language \<Xi>) \<M> \<and> dom \<M> \<noteq> {} \<and> satisfies \<M> \<Psi>\<close>
  obtains \<C> where \<open>is_interpretation (language \<Xi>) \<C>\<close> \<open>canonical (language \<Xi>) \<C>\<close> \<open>satisfies \<C> \<Phi>\<close>
proof -
  let ?Inst = "{\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>.
    (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>))) \<and> \<phi> \<in> \<Phi>}"

  have qinst: "?Inst \<subseteq> {\<phi>. qfree \<phi>}"
    using qf by (auto simp: qfree_formsubst[symmetric])

  have finite_prop:
    "\<And>B. \<lbrakk>finite B; B \<subseteq> ?Inst\<rbrakk> \<Longrightarrow> \<exists>I. psatisfies I B"
  proof -
    fix B
    assume fin: "finite B" and sub: "B \<subseteq> ?Inst"
    obtain t where ft: "finite t" and tsub: "t \<subseteq> \<Phi>"
      and coverage: "B \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>.
        (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>))) \<and> \<phi> \<in> t}"
      using finite_subset_instance[OF fin sub] by blast

    let ?T = "{\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>.
      (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>))) \<and> \<phi> \<in> t}"
    obtain \<M> :: "'a intrp" where
      mint: "is_interpretation (language \<Xi>) \<M>"
      and nonempty: "dom \<M> \<noteq> {}"
      and msat: "satisfies \<M> t"
      using int[OF ft tsub] by blast
    obtain \<beta> where val: "is_valuation \<M> \<beta>"
      using valuation_exists[OF nonempty] by blast

    have teq: "?T = {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<phi> \<sigma>.
      \<phi> \<in> t \<and> (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>)))}"
      by blast
    have sat_instances: "satisfies \<M> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<phi> \<sigma>.
      \<phi> \<in> t \<and> (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>)))}"
      using satisfies_instances[where \<Phi>=t, OF mint] msat by blast
    have satT: "satisfies \<M> ?T"
      using sat_instances teq by simp
    have qT: "?T \<subseteq> {\<phi>. qfree \<phi>}"
      using qf tsub by (auto simp: qfree_formsubst[symmetric])

    have psT: "psatisfies (pintrp_of_intrp \<M> \<beta>) ?T"
    proof (cases "?T = {}")
      case True
      then show ?thesis by auto

    next
      case False
      then obtain \<phi> where member: "\<phi> \<in> ?T" by blast
      show ?thesis
        by (rule satisfies_psatisfies[OF member qT satT val])
    qed
    have "psatisfies (pintrp_of_intrp \<M> \<beta>) B"
      using coverage psT by blast
    then show "\<exists>I. psatisfies I B" by blast
  qed

  have prop_inst: "\<exists>I. psatisfies I ?Inst"
  proof (rule compact_prop)
    fix B
    assume "finite B" "B \<subseteq> ?Inst"
    then show "\<exists>I. psatisfies I B" by (rule finite_prop)
  next
    fix \<phi>
    show "\<phi> \<in> ?Inst \<longrightarrow> qfree \<phi>"
      using qinst by blast
  qed

  obtain I where pinst: "psatisfies I ?Inst"
    using prop_inst by blast
  have inst_eq: "?Inst = {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<phi> \<sigma>.
    (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>))) \<and> \<phi> \<in> \<Phi>}"
    by blast
  have pinst': "psatisfies I {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<phi> \<sigma>.
    (\<forall>x. \<sigma> x \<in> terms_set (fst (language \<Xi>))) \<and> \<phi> \<in> \<Phi>}"
    using pinst inst_eq by simp

  have cint: "is_interpretation (language \<Xi>) (canon_of_prop (language \<Xi>) I)"
    by (rule interpretation_canon_of_prop)
  have ccanon: "canonical (language \<Xi>) (canon_of_prop (language \<Xi>) I)"
    by (rule canonical_canon_of_prop)
  have csat: "satisfies (canon_of_prop (language \<Xi>) I) \<Phi>"
    by (rule psatisfies_instances[OF qf pinst'])
  show ?thesis
    by (rule that[OF cint ccanon csat])
qed
~~~

## hol-most-match / Canonical_Models / `finite_subset_instance`

Run `eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/canonical-models-finite-subset-instance/direct-p13` at 2026-11-04T03:18:18+00:00

Review suggested. Structured Isar proof, 63 lines and 12 `have`/`show` steps. At least one line exceeds 120 characters.

~~~isabelle
lemma finite_subset_instance: \<open>finite t' \<Longrightarrow> t' \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s} \<Longrightarrow>
  (\<exists>t. finite t \<and> t \<subseteq> s \<and> t' \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})\<close>
proof -
  assume fin: "finite t'"
  assume sub: "t' \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}"
  have result:
    "t' \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}
      \<longrightarrow> (\<exists>t. finite t \<and> t \<subseteq> s \<and>
        t' \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})"
  proof (rule finite_induct[OF fin, where P="\<lambda>A.
      A \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}
      \<longrightarrow> (\<exists>t. finite t \<and> t \<subseteq> s \<and>
        A \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})"])
    show "{} \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}
      \<longrightarrow> (\<exists>t. finite t \<and> t \<subseteq> s \<and>
        {} \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})"
    proof (rule impI)
      show "\<exists>t. finite t \<and> t \<subseteq> s \<and>
        {} \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t}"
        by (rule exI[where x="{}"]) simp
    qed
  next
    fix x F
    assume finF: "finite F" and notin: "x \<notin> F"
      and IH: "F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}
        \<longrightarrow> (\<exists>t. finite t \<and> t \<subseteq> s \<and>
          F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})"
    show "insert x F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}
      \<longrightarrow> (\<exists>t. finite t \<and> t \<subseteq> s \<and>
        insert x F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t})"
    proof (rule impI)
      assume ins_sub:
        "insert x F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}"
      have x_in:
        "x \<in> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}"
        using ins_sub by auto
      have F_sub:
        "F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> s}"
        using ins_sub by auto
      obtain t0 where fin0: "finite t0" and sub0: "t0 \<subseteq> s"
        and cover0: "F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t0}"
        using IH F_sub by blast
      obtain \<sigma> \<phi> where P\<sigma>: "P \<sigma>" and \<phi>s: "\<phi> \<in> s"
        and xeq: "x = \<phi> \<cdot>\<^sub>f\<^sub>m \<sigma>"
        using x_in by blast
      have fin_witness: "finite (insert \<phi> t0)"
        using fin0 by simp
      have sub_witness: "insert \<phi> t0 \<subseteq> s"
        using \<phi>s sub0 by auto
      have covers:
        "insert x F \<subseteq>
          {\<psi> \<cdot>\<^sub>f\<^sub>m \<tau> |\<tau> \<psi>. P \<tau> \<and> \<psi> \<in> insert \<phi> t0}"
        using cover0 P\<sigma> xeq by blast
      show "\<exists>t. finite t \<and> t \<subseteq> s \<and>
        insert x F \<subseteq> {\<phi> \<cdot>\<^sub>f\<^sub>m \<sigma> |\<sigma> \<phi>. P \<sigma> \<and> \<phi> \<in> t}"
      proof (rule exI[where x="insert \<phi> t0"])
        show "finite (insert \<phi> t0) \<and> insert \<phi> t0 \<subseteq> s \<and>
          insert x F \<subseteq>
            {\<psi> \<cdot>\<^sub>f\<^sub>m \<tau> |\<tau> \<psi>. P \<tau> \<and> \<psi> \<in> insert \<phi> t0}"
          using fin_witness sub_witness covers by blast
      qed
    qed
  qed
  show ?thesis using result sub by blast
qed
~~~

## hol-most-match / FSigma / `gdelta_in_descending`

Run `eval/results/hol_light_to_isabelle_v2/most-match/v2-dsp-isabelle2026/fsigma-gdelta-in-descending/20261104T175832Z/direct` at 2026-11-04T18:03:01+00:00

Review suggested. Structured Isar proof, 61 lines and 15 `have`/`show` steps. Review the repeated `metis` or `smt` calls for clarity.

~~~isabelle
lemma gdelta_in_descending:
   "gdelta_in X S \<longleftrightarrow> (\<exists>C. (\<forall>n. openin X (C n)) \<and> (\<forall>n. C(Suc n) \<subseteq> C n) \<and> \<Inter>(range C) = S)" (is "?lhs=?rhs")
proof -
  show ?thesis
  proof
    assume gd: ?lhs
    have sub: "S \<subseteq> topspace X"
      and fs: "fsigma_in X (topspace X - S)"
      using gd gdelta_in_fsigma_in apply metis
using gd by (metis fsigma_in_diff fsigma_in_topspace)

    obtain C where cl: "\<forall>n. closedin X (C n)"
      and asc: "\<forall>n. C n \<subseteq> C (Suc n)"
      and un: "\<Union> (range C) = topspace X - S"
      using fs fsigma_in_ascending by metis

    have op: "\<forall>n. openin X (topspace X - C n)"
      using cl
      by auto

    have desc: "\<forall>n. topspace X - C (Suc n) \<subseteq> topspace X - C n"
      using asc by blast
    have inter:
      "\<Inter> (range (\<lambda>n. topspace X - C n)) =
       topspace X - \<Union> (range C)"
      by auto

    have eq: "\<Inter> (range (\<lambda>n. topspace X - C n)) = S"
      using inter un sub by auto
    show ?rhs
      by (rule exI[where x="\<lambda>n. topspace X - C n"])
         (use op desc eq in blast)
  next
    assume rhs: ?rhs
    obtain C where op: "\<forall>n. openin X (C n)"
      and desc: "\<forall>n. C (Suc n) \<subseteq> C n"
      and inter: "\<Inter> (range C) = S"
      using rhs by blast
    have subC: "\<forall>n. C n \<subseteq> topspace X"
      using op
      by (metis openin_subset)

    have sub: "S \<subseteq> topspace X"
      using subC inter by blast
    have cl: "\<forall>n. closedin X (topspace X - C n)"
      using op
      by auto

    have asc: "\<forall>n. topspace X - C n \<subseteq> topspace X - C (Suc n)"
      using desc by blast
    have un:
      "\<Union> (range (\<lambda>n. topspace X - C n)) =
       topspace X - \<Inter> (range C)"
      by auto
    have eq: "\<Union> (range (\<lambda>n. topspace X - C n)) = topspace X - S"
      using un inter by simp
    have fs: "fsigma_in X (topspace X - S)"
      using cl asc eq fsigma_in_ascending by metis

    show ?lhs
      using sub fs gdelta_in_fsigma_in by blast
  qed
qed
~~~

## hundred-theorems / 011_the_infinitude_of_primes / `bezout_prime`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/011_the_infinitude_of_primes/bezout_prime/expand` at 2026-11-24T07:03:29+00:00

Passes the basic style screen. Structured Isar proof, 19 lines and 6 `have`/`show` steps.

~~~isabelle
lemma bezout_prime:
  assumes p: "prime p" and pa: "\<not> p dvd a"
  shows "\<exists>x y. a*x = Suc (p*y)"
proof -
  have prime_coprime: "p dvd a \<or> coprime p a"
    using p prime_nat_iff
    by (metis coprimeI coprime_self)

  have cop_pa: "coprime p a"
    using prime_coprime pa by blast
  have symmetric: "coprime p a \<longleftrightarrow> coprime a p"
    by (metis coprime_commute)

  have cop: "coprime a p"
    using cop_pa symmetric by blast
  have pne: "p \<noteq> 1"
    using p by (auto simp: prime_nat_iff)
  obtain x y where eq: "a * x = p * y + 1"
    using coprime_bezout_strong[OF cop pne] by blast
  show ?thesis
    using eq by auto
qed
~~~

## hundred-theorems / 015_the_fundamental_theorem_of_integral_calculus / `rsum_bound`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/rsum-bound/expand` at 2026-11-20T22:28:56+00:00

Passes the basic style screen. Structured Isar proof, 77 lines and 21 `have`/`show` steps.

~~~isabelle
lemma rsum_bound:
  assumes p: "p tagged_division_of (cbox a b)"
      and "\<forall>x\<in>cbox a b. norm (f x) \<le> e"
    shows "norm (\<Sum>(x, k)\<in>p. content k *\<^sub>R f x) \<le> e * content (cbox a b)"
proof -
  let ?g = "\<lambda>z. content (snd z) *\<^sub>R f (fst z)"

  have tag_in: "x \<in> cbox a b" if "(x,K) \<in> p" for x K
    using p that
    unfolding tagged_division_of_def
    using p by (metis tag_in_interval)


  have triangle: "norm (sum ?g p) \<le> (\<Sum>z\<in>p. norm (?g z))"
    by (rule norm_sum)

  have pointwise: "norm (?g z) \<le> content (snd z) * e" if "z \<in> p" for z
  proof -
    obtain x K where z: "z = (x,K)"
      by (cases z) auto
    have x_in: "x \<in> cbox a b"
      using tag_in that z by simp
    have fx: "norm (f x) \<le> e"
      using assms(2) x_in by blast
    have nonneg: "0 \<le> content K"
      by auto

    have scaled: "norm (content K *\<^sub>R f x) = content K * norm (f x)"
      using nonneg by (simp add: norm_scaleR)
    have "content K * norm (f x) \<le> content K * e"
      by (rule mult_left_mono[OF fx nonneg])
    then show ?thesis
      using scaled z by simp
  qed

  have sum_bound:
    "(\<Sum>z\<in>p. norm (?g z)) \<le> (\<Sum>z\<in>p. content (snd z) * e)"
  proof (rule sum_mono)
    fix z
    assume "z \<in> p"
    then show "norm (?g z) \<le> content (snd z) * e"
      by (rule pointwise)
  qed

  have content_eq:
    "(\<Sum>(x,K)\<in>p. content K) = (\<Sum>z\<in>p. content (snd z))"
  proof (rule sum.cong)
    show "p = p" by (rule refl)
    fix z
    assume "z \<in> p"
    show "(\<lambda>(x,K). content K) z = content (snd z)"
      by (cases z) simp
  qed

  have content_sum: "(\<Sum>z\<in>p. content (snd z)) = content (cbox a b)"
    using additive_content_tagged_division[OF p] content_eq by simp

  have factor:
    "(\<Sum>z\<in>p. content (snd z) * e) =
      e * (\<Sum>z\<in>p. content (snd z))"
    by (simp add: sum_distrib_left sum_distrib_right mult.commute)

  have total:
    "(\<Sum>z\<in>p. content (snd z) * e) = e * content (cbox a b)"
    using factor content_sum by simp

  have sum_eq:
    "(\<Sum>(x,K)\<in>p. content K *\<^sub>R f x) = sum ?g p"
  proof (rule sum.cong)
    show "p = p" by (rule refl)
    fix z
    assume "z \<in> p"
    show "(\<lambda>(x,K). content K *\<^sub>R f x) z = ?g z"
      by (cases z) simp
  qed

  show ?thesis
    using triangle sum_bound total sum_eq apply (simp only: case_prod_beta')
done

qed
~~~

## hundred-theorems / 089_the_factor_and_remainder_theorems / `poly_MVT`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/v2-dsp-isabelle2026/poly_MVT/direct` at 2026-11-04T05:30:57+00:00

Passes the basic style screen. Structured Isar proof, 22 lines and 5 `have`/`show` steps.

~~~isabelle
lemma poly_MVT: "a < b \<Longrightarrow> \<exists>x. a < x \<and> x < b \<and> poly p b - poly p a = (b - a) * poly (pderiv p) x"
  for a b :: real
proof -
  assume ab: "a < b"
  have cont: "\<And>x::real. isCont (\<lambda>t. poly p t) x"
    by (rule poly_isCont)
  have diff: "\<And>x::real. (\<lambda>t. poly p t) differentiable (at x)"
    by (rule poly_differentiable)
  obtain l x where
    ax: "a < x" and xb: "x < b" and
    deriv: "DERIV (\<lambda>t. poly p t) x :> l" and
    eq: "poly p b - poly p a = (b - a) * l"
    using ab cont diff MVT
    by (metis continuous_at_imp_continuous_on)

  have poly_deriv: "DERIV (\<lambda>t. poly p t) x :> poly (pderiv p) x"
    by (rule poly_DERIV)
  have "l = poly (pderiv p) x"
    using deriv poly_deriv
    by (smt (cvc5, interleave) DERIV_unique)

  then show ?thesis
    using ax xb eq by (intro exI[where x=x]) auto
qed
~~~

