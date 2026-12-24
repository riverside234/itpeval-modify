# Failure summary

[Run summary](../hundred-theorems-n100-seed-42-draft.md)

**35 of 100 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (21)

native Sledgehammer timed out

- `098_bertrand_s_postulate/psi_residues_compare_2` (after sketch line 96)
  - Preceding Sketch command <code>using rep1[of s] that by blast</code>
  - Open goal <code>(\&lt;And&gt;p k. \&lt;lbrakk&gt;prime p; 1 \&lt;le&gt; k; s = p ^ (2 * k + 1); s div aprimedivisor s = p ^ (2 * k); aprimedivisor (s div aprimedivisor s) = p\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` (after sketch line 47)
  - Preceding Sketch command <code>using der1 int1 pi_gt_zero</code>
  - Open goal <code>LINT x|lebesgue_on {0..pi}. cos (real k * x) = sin (real k * pi) / real k - sin (real k * 0) / real k</code>
- `070_the_perfect_number_theorem/perfect_number_theorem` (after sketch line 44)
  - Preceding Sketch command <code>using prime2</code>
  - Open goal <code>sigma (2 ^ r) = sum ((^) 2) {..r}</code>
- `098_bertrand_s_postulate/ln_fact_bounds` (after sketch line 41)
  - Preceding Sketch command <code>using ord1 cont2 der2</code>
  - Open goal <code>\&lt;exists&gt;z&gt;real k. z &lt; real (Suc k) \&lt;and&gt; real (Suc k) * ln (real (Suc k)) - real k * ln (real k) = (real (Suc k) - real k) * (ln z + 1)</code>
- `084_morley_s_theorem/Morley` (after sketch line 4)
  - Preceding Sketch command <code>using assms(1)</code>
  - Open goal <code>\&lt;downharpoonright&gt;angle_c B A C / 3 + angle_c C B A / 3 + angle_c A C B / 3\&lt;downharpoonleft&gt; = pi / 3 \&lt;or&gt; \&lt;downharpoonright&gt;angle_c B A C / 3 + angle_c C B A / 3 + angle_c A C B / 3\&lt;downharpoonleft&gt; = - pi / 3</code>
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt` (after sketch line 19)
  - Preceding Sketch command <code>using that \&lt;open&gt;m \&lt;in&gt; {1..n}\&lt;close&gt; dvdle1[of d m]</code>
  - Open goal <code>g d m = 0</code>
- `076_fourier_series/has_integral_Fejer_kernel` (after sketch line 35)
  - Preceding Sketch command <code>using pi_gt_zero</code>
  - Open goal <code>has_bochner_integral (lebesgue_on {- pi..pi}) (\&lt;lambda&gt;x. 1 / 2) pi</code>
- `076_fourier_series/square_integrable_trigonometric_set` (after sketch line 2)
  - Preceding Sketch command <code>have cont1: "continuous_on UNIV (trigonometric_set i)"</code>
  - Open goal <code>continuous_on UNIV (trigonometric_set i)</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 26)
  - Preceding Sketch command <code>using qa1</code>
  - Open goal <code>continuous_on {z. 0 &lt; Re z} Q</code>
- `098_bertrand_s_postulate/psi_bounds_induct` (after sketch line 2)
  - Preceding Sketch command <code>have nonneg1: "0 \&lt;le&gt; mangoldt d" for d :: nat</code>
  - Open goal <code>0 \&lt;le&gt; mangoldt d open type: 'a (the target does not have it)</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 26)
  - Preceding Sketch command <code>unfolding f_def</code>
  - Open goal <code>continuous_on {a..b} f</code>
- `076_fourier_series/Weierstrass_trig_polynomial` (after sketch line 6)
  - Preceding Sketch command <code>using contf fpi</code>
  - Open goal <code>(\&lt;And&gt;g. \&lt;lbrakk&gt;continuous_on UNIV g; \&lt;And&gt;x. g (x + 2 * pi) = g x; \&lt;And&gt;x. x \&lt;in&gt; {- pi..pi} \&lt;Longrightarrow&gt; g x = f x\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 18)
  - Preceding Sketch command <code>using hom1 cont1 im1</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (\&lt;lambda&gt;x. r (f x)) (\&lt;lambda&gt;x. r c)</code>
- `098_bertrand_s_postulate/fact_psi_bound_even` (after sketch line 48)
  - Preceding Sketch command <code>using eq1 reind1 by (simp add: mult.commute)</code>
  - Open goal <code>(\&lt;Sum&gt;m = 1..t. if d dvd m then mangoldt d else 0) = mangoldt d * real (t div d)</code>
- `005_the_prime_number_theorem/mertens_summable` (after sketch line 61)
  - Preceding Sketch command <code>using z1 abs_conv_abscissa_newman fds_nth_newman</code>
  - Open goal <code>(\&lt;lambda&gt;n. complex_of_real (\&lt;MM&gt; (real n)) / complex_of_nat n powr z) sums eval_fds fds_newman z</code>
- `030_the_ballot_problem/valid_countings_Suc_Suc` (after sketch line 4)
  - Preceding Sketch command <code>show ?thesis using assms zero1</code>
  - Open goal <code>valid_countings (Suc a) (Suc b) = valid_countings a (Suc b) + valid_countings (Suc a) b</code>
- `089_the_factor_and_remainder_theorems/poly_IVT_pos` (after sketch line 8)
  - Preceding Sketch command <code>using a1 a2 a3 cont1</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;ge&gt;a. x \&lt;le&gt; b \&lt;and&gt; poly p x = 0</code>
- `013_polyhedron_formula/Euler_Poincare_lemma` (after sketch line 28)
  - Preceding Sketch command <code>using assms affp pnon1 psub1 ne1</code>
  - Open goal <code>(\&lt;Sum&gt;d = 0..DIM('n) - 1. (- 1) ^ d * int (card {f. f face_of p \&lt;and&gt; aff_dim f = int d})) = 1</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 41)
  - Preceding Sketch command <code>unfolding F_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. Dirichlet_kernel 0 x * F x) absolutely_integrable_on {0..h}</code>
- `076_fourier_series/orthonormal_optimal_partial_sum` (after sketch line 38)
  - Preceding Sketch command <code>unfolding r_def</code>
  - Open goal <code>0 \&lt;le&gt; l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x))</code>
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected` (after sketch line 16)
  - Preceding Sketch command <code>using T sub1 that</code>
  - Open goal <code>homotopic_paths T p q</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (11)

Undefined fact: "tendsto_at_withinI" (line 11)

- `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` (sketch line 11)
  - Sketch <code>using lim1 by (rule tendsto_at_withinI)</code>

Type unification failed

- `076_fourier_series/orthonormal_partial_sum_diff` (sketch line 2)
  - Sketch <code>have scale1: "(\&lt;lambda&gt;x. c * g x) square_integrable S"</code>
- `076_fourier_series/Fourier_series_l2_summable` (sketch line 4)
  - Sketch <code>define P :: "nat \&lt;Rightarrow&gt; 'a \&lt;Rightarrow&gt; real" where</code>

Undefined fact: "differentiable_at_within" (line 4)

- `076_fourier_series/differentiable_Fourier_convergence_periodic` (sketch line 4)
  - Sketch <code>by (rule differentiable_at_within[OF fdif])</code>

No such variable in theorem: "?parallel" (line 2)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` (sketch line 1)
  - Sketch <code>by (rule radical_sqrt_line_line_intersection</code>

Undefined fact: "mult_zero" (line 45)

- `076_fourier_series/simple_Fourier_convergence_periodic` (sketch line 45)
  - Sketch <code>using limq1 by (simp only: eq1 mult_zero)</code>

Outer syntax error (line 9): proposition expected,

- `088_derangements_formula/card_derangements` (sketch line 8)
  - Sketch <code>consider (zero) "m = 0" | (one) "m = 1"</code>

Type unification failed: Clash of types "_ \&lt;Rightarrow&gt; _" and "_ list"

- `076_fourier_series/Riemann_lebesgue_sin` (sketch line 44)
  - Sketch <code>have sub1: "subseq (\&lt;lambda&gt;k::nat. Suc (2 * k))"</code>

Failed to refine any pending goal

- `076_fourier_series/Fourier_sum_0` (sketch line 23)
  - Sketch <code>show "2 * (j div 2) = j" by (rule j3)</code>

Bad fact selection "local.that(2)" (length 1) (line 11)

- `013_polyhedron_formula/hyperplane_cellcomplex_Inter` (sketch line 11)
  - Sketch <code>using that(2) eq1 by blast</code>

Undefined fact: "divide_eq_iff" (line 21)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` (sketch line 21)
  - Sketch <code>using rp1 q1 by (simp add: divide_eq_iff)</code>


## Isabelle proof check · `rejected_proof` (3)

forbidden proof command: I

- `013_polyhedron_formula/Euler_polyhedral_cone`
- `013_polyhedron_formula/Euler_characterstic_lemma`
- `036_brouwer_fixed_point_theorem/brouwer_cube`


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/draft`.
