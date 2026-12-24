# Failure summary

[Run summary](../hundred-theorems-n100-seed-42-expand.md)

**39 of 100 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (35)

native Sledgehammer timed out

- `098_bertrand_s_postulate/psi_residues_compare_2` (after sketch line 76)
  - Preceding Sketch command <code>using Asub outside</code>
  - Open goal <code>sum mangoldt_odd {2..n} = sum mangoldt_odd A</code>
- `098_bertrand_s_postulate/ln_primefact` (after sketch line 120)
  - Preceding Sketch command <code>using sub zero</code>
  - Open goal <code>(\&lt;Sum&gt;d = 1..n. if primepow d \&lt;and&gt; d dvd m then ln (real (aprimedivisor d)) else 0) = (\&lt;Sum&gt;d = 1..m. if primepow d \&lt;and&gt; d dvd m then ln (real (aprimedivisor d)) else 0)</code>
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` (after sketch line 7)
  - Preceding Sketch command <code>using f periodic absolutely_integrable_mult_Dirichlet_kernel_reflected(1)</code>
  - Open goal <code>integrable (lebesgue_on {- pi..pi}) (\&lt;lambda&gt;x. Dirichlet_kernel n x * f (t + x))</code>
- `070_the_perfect_number_theorem/perfect_number_theorem` (after sketch line 51)
  - Preceding Sketch command <code>using cop2</code>
  - Open goal <code>sigma (2 ^ r * s) = sigma (2 ^ r) * sigma s</code>
- `076_fourier_series/has_integral_Fejer_kernel_half` (after sketch line 3)
  - Preceding Sketch command <code>then show ?thesis</code>
  - Open goal <code>has_bochner_integral (lebesgue_on {0..pi}) (Fejer_kernel n) (if n = 0 then 0 else pi / 2)</code>
- `098_bertrand_s_postulate/ln_fact_bounds` (after sketch line 22)
  - Preceding Sketch command <code>using inpos by (auto intro!: continuous_intros)</code>
  - Open goal <code>continuous_on {real m..real (Suc m)} (\&lt;lambda&gt;x. x * ln x)</code>
- `098_bertrand_s_postulate/psi_bounds_sustained_induct` (after sketch line 28)
  - Preceding Sketch command <code>using z pow_nonneg</code>
  - Open goal <code>4 / (1 + z) \&lt;le&gt; 4 / (1 + 2 ^ j)</code>
- `076_fourier_series/orthonormal_partial_sum_diff` (after sketch line 10)
  - Preceding Sketch command <code>unfolding g_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. \&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x) square_integrable S</code>
- `084_morley_s_theorem/Morley` (after sketch line 6)
  - Preceding Sketch command <code>using assms(1)</code>
  - Open goal <code>angle_c B A C + angle_c C B A + angle_c A C B = pi \&lt;or&gt; angle_c B A C + angle_c C B A + angle_c A C B = - pi \&lt;or&gt; angle_c B A C + angle_c C B A + angle_c A C B = 5 * pi</code>
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt` (after sketch line 30)
  - Preceding Sketch command <code>using subs zeros</code>
  - Open goal <code>(\&lt;Sum&gt;d = 1..m. if d dvd m then mangoldt d else 0) = (\&lt;Sum&gt;d = 1..n. if d dvd m then mangoldt d else 0)</code>
- `076_fourier_series/has_integral_Fejer_kernel` (after sketch line 15)
  - Preceding Sketch command <code>using nz</code>
  - Open goal <code>((\&lt;lambda&gt;x. sin (real k * x) / real k) has_vector_derivative cos (real k * x)) (at x)</code>
- `013_polyhedron_formula/Euler_polyhedral_cone` (after sketch line 6)
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>(\&lt;And&gt;H a. \&lt;lbrakk&gt;finite H; S = \&lt;Inter&gt; H; \&lt;And&gt;h. h \&lt;in&gt; H \&lt;Longrightarrow&gt; a h \&lt;noteq&gt; 0 \&lt;and&gt; h = {x. a h \&lt;bullet&gt; x \&lt;le&gt; 0}\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `013_polyhedron_formula/Euler_characterstic_lemma` (after sketch line 19)
  - Preceding Sketch command <code>using C True h unfolding hyperplane_cell hyperplane_equiv_def</code>
  - Open goal <code>\&lt;exists&gt;x. C = {y. \&lt;forall&gt;h\&lt;in&gt;insert h A. hyperplane_side h x = hyperplane_side h y}</code>
- `076_fourier_series/square_integrable_trigonometric_set` (after sketch line 3)
  - Preceding Sketch command <code>unfolding trigonometric_set_def</code>
  - Open goal <code>continuous_on {- pi..pi} (if i = 0 then \&lt;lambda&gt;x. 1 / sqrt (2 * pi) else if odd i then \&lt;lambda&gt;x. sin (real (Suc (i div 2)) * x) / sqrt pi else (\&lt;lambda&gt;x. cos (real i / 2 * x) / sqrt pi))</code>
- `013_polyhedron_formula/hyperplane_cell_singleton` (after sketch line 31)
  - Preceding Sketch command <code>using point[where t=b]</code>
  - Open goal <code>{y. hyperplane_equiv {(a, b)} ((b / (a \&lt;bullet&gt; a)) *\&lt;^sub&gt;R a) y} = {y. a \&lt;bullet&gt; y = b}</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 40)
  - Preceding Sketch command <code>using pa unfolding U_def</code>
  - Open goal <code>open {z. 0 &lt; Re z \&lt;and&gt; 1 + (z - 1) * p z \&lt;noteq&gt; 0}</code>
- `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` (after sketch line 29)
  - Preceding Sketch command <code>using a</code>
  - Open goal <code>(\&lt;lambda&gt;m. A m - l + l) \&lt;longlonglongrightarrow&gt; 0 + l</code>
- `098_bertrand_s_postulate/psi_bounds_induct` (after sketch line 7)
  - Preceding Sketch command <code>have mangoldt_pos: "0 \&lt;le&gt; mangoldt d" for d :: nat</code>
  - Open goal <code>0 \&lt;le&gt; mangoldt d</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 12)
  - Preceding Sketch command <code>have h1: "h \&lt;le&gt; (b - a) / 2"</code>
  - Open goal <code>h \&lt;le&gt; (b - a) / 2</code>
- `076_fourier_series/simple_Fourier_convergence_periodic` (after sketch line 16)
  - Preceding Sketch command <code>have ae0: "AE x in lebesgue_on {-pi..pi}. x \&lt;noteq&gt; (0::real)"</code>
  - Open goal <code>AE x in lebesgue_on {- pi..pi}. x \&lt;noteq&gt; 0</code>
- `076_fourier_series/Weierstrass_trig_polynomial` (after sketch line 7)
  - Preceding Sketch command <code>unfolding T_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. c) \&lt;in&gt; {h. \&lt;exists&gt;n a b. h = (\&lt;lambda&gt;x. \&lt;Sum&gt;k\&lt;le&gt;n. a k * sin (real k * x) + b k * cos (real k * x))}</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 21)
  - Preceding Sketch command <code>using hc rcont rmap rmap'</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (\&lt;lambda&gt;x. r (f x)) (\&lt;lambda&gt;x. r c)</code>
- `098_bertrand_s_postulate/fact_psi_bound_even` (after sketch line 5)
  - Preceding Sketch command <code>using that</code>
  - Open goal <code>sum f {1..a} = (\&lt;Sum&gt;d = 1..b. if d \&lt;le&gt; a then f d else 0)</code>
- `005_the_prime_number_theorem/mertens_summable` (after sketch line 13)
  - Preceding Sketch command <code>using that unfolding f_def</code>
  - Open goal <code>fds_nth (fds_newman + fds_deriv fds_zeta + fds (\&lt;lambda&gt;_. c)) n = complex_of_real (\&lt;MM&gt; (real n) - ln (real n)) + c</code>
- `030_the_ballot_problem/valid_countings_Suc_Suc` (after sketch line 2)
  - Preceding Sketch command <code>show ?thesis using assms</code>
  - Open goal <code>valid_countings (Suc a) (Suc b) = valid_countings a (Suc b) + valid_countings (Suc a) b</code>
- `089_the_factor_and_remainder_theorems/poly_IVT_pos` (after sketch line 6)
  - Preceding Sketch command <code>using ab pa pb cont</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;{a..b}. poly p x = 0</code>
- `076_fourier_series/Fourier_series_l2_summable` (after sketch line 8)
  - Preceding Sketch command <code>using w unfolding P_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. \&lt;Sum&gt;i\&lt;in&gt;I \&lt;inter&gt; {..n}. orthonormal_coeff S w f i * w i x) square_integrable S</code>
- `088_derangements_formula/card_derangements` (after sketch line 4)
  - Preceding Sketch command <code>using assms(1)</code>
  - Open goal <code>card {p. p permutes S \&lt;and&gt; (\&lt;forall&gt;x\&lt;in&gt;S. p x \&lt;noteq&gt; x)} = count_derangements (card S)</code>
- `076_fourier_series/Fourier_sum_0` (after sketch line 38)
  - Preceding Sketch command <code>using sub zero</code>
  - Open goal <code>(\&lt;Sum&gt;k\&lt;in&gt;A. Fourier_coefficient f k * trigonometric_set k 0) = (\&lt;Sum&gt;k\&lt;le&gt;n. Fourier_coefficient f k * trigonometric_set k 0)</code>
- `013_polyhedron_formula/Euler_relation` (after sketch line 3)
  - Preceding Sketch command <code>using assms(1)</code>
  - Open goal <code>p face_of p</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 14)
  - Preceding Sketch command <code>using f periodic</code>
  - Open goal <code>(\&lt;lambda&gt;x. f (t + x)) absolutely_integrable_on {- pi..pi}</code>
- `036_brouwer_fixed_point_theorem/brouwer_cube` (after sketch line 9)
  - Preceding Sketch command <code>using assms compact_cube convex_cube nonempty_cube</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;cbox 0 One. f x = x</code>
- `076_fourier_series/orthonormal_optimal_partial_sum` (after sketch line 37)
  - Preceding Sketch command <code>have nonneg:</code>
  - Open goal <code>0 \&lt;le&gt; l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x))</code>
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected` (after sketch line 8)
  - Preceding Sketch command <code>using that</code>
  - Open goal <code>simply_connected S</code>

native operation timed out

- `013_polyhedron_formula/Euler_Poincare_lemma` (after sketch line 9)
  - Preceding Sketch command <code>using affp assms(3)</code>
  - Open goal <code>p \&lt;noteq&gt; {}</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (4)

Bad arguments for method "linarith" (line 1)

- `078_the_cauchy-schwarz_inequality/dot_norm` (sketch line 1)
  - Sketch <code>by (simp only: dot_square_norm[symmetric] inner_add_left inner_add_right; linarith [inner_commute x y])</code>

Type unification failed: Clash of types "_ \&lt;Rightarrow&gt; _" and "_ list"

- `076_fourier_series/Riemann_lebesgue_sin` (sketch line 5)
  - Sketch <code>have sub: "subseq (\&lt;lambda&gt;n::nat. Suc (2 * n))"</code>

Outer syntax error (line 15): proposition expected,

- `083_the_friendship_theorem/even_card_set` (sketch line 13)
  - Sketch <code>assume eq: "card B = n"</code>

Undefined fact: "divide_eq_iff" (line 22)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` (sketch line 22)
  - Sketch <code>using rn by (simp add: divide_eq_iff)</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/expand`.
