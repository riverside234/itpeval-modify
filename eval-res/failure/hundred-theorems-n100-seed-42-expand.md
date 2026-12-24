# Failure summary

[Run summary](../hundred-theorems-n100-seed-42-expand.md)

**31 of 100 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (22)

native Sledgehammer timed out

- `098_bertrand_s_postulate/psi_residues_compare_2` (after sketch line 20)
  - Preceding Sketch command <code>using that by (auto simp: S_def primepow_odd_def)</code>
  - Open goal <code>(\&lt;And&gt;k p. \&lt;lbrakk&gt;1 \&lt;le&gt; k; prime p; d = p ^ (2 * k + 1)\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` (after sketch line 41)
  - Preceding Sketch command <code>using deriv1[of k] cont1[of k]</code>
  - Open goal <code>LINT x|lebesgue_on {0..pi}. real k * cos (real k * x) = sin (real k * pi)</code>
- `076_fourier_series/has_integral_Fejer_kernel_half` (after sketch line 33)
  - Preceding Sketch command <code>using has_integral_Fejer_kernel abs2</code>
  - Open goal <code>(Fejer_kernel n has_integral (if n = 0 then 0 else pi)) {- pi..pi}</code>
- `076_fourier_series/orthonormal_partial_sum_diff` (after sketch line 9)
  - Preceding Sketch command <code>using assms int1 u_def</code>
  - Open goal <code>u square_integrable S</code>
- `084_morley_s_theorem/Morley` (after sketch line 5)
  - Preceding Sketch command <code>using assms(1)</code>
  - Open goal <code>angle_c B A C + angle_c C B A + angle_c A C B = pi \&lt;or&gt; angle_c B A C + angle_c C B A + angle_c A C B = - pi</code>
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt` (after sketch line 71)
  - Preceding Sketch command <code>using ln_fact[of n] sum1 by simp</code>
  - Open goal <code>ln (fact n) = (\&lt;Sum&gt;m = 1..n. \&lt;Sum&gt;d = 1..n. if d dvd m then mangoldt d else 0) open type: 'a (the target does not have it)</code>
- `076_fourier_series/has_integral_Fejer_kernel` (after sketch line 42)
  - Preceding Sketch command <code>using halfabs1 half1</code>
  - Open goal <code>(Fejer_kernel n has_integral pi / 2) {0..pi}</code>
- `013_polyhedron_formula/Euler_polyhedral_cone` (after sketch line 12)
  - Preceding Sketch command <code>using assms origin1 hull1</code>
  - Open goal <code>(\&lt;Sum&gt;d = 0..DIM('n). (- 1) ^ d * int (card {f. f face_of S \&lt;and&gt; aff_dim f = int d})) = 0</code>
- `013_polyhedron_formula/Euler_characterstic_lemma` (after sketch line 27)
  - Preceding Sketch command <code>have side1:</code>
  - Open goal <code>(hyperplane_side (a, b) x = hyperplane_side (a, b) y) = (a \&lt;bullet&gt; x = b \&lt;and&gt; a \&lt;bullet&gt; y = b \&lt;or&gt; a \&lt;bullet&gt; x &lt; b \&lt;and&gt; a \&lt;bullet&gt; y &lt; b \&lt;or&gt; b &lt; a \&lt;bullet&gt; x \&lt;and&gt; b &lt; a \&lt;bullet&gt; y)</code>
- `076_fourier_series/square_integrable_trigonometric_set` (after sketch line 2)
  - Preceding Sketch command <code>have cont1: "continuous_on {-pi..pi} (trigonometric_set i)"</code>
  - Open goal <code>continuous_on {- pi..pi} (trigonometric_set i)</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 45)
  - Preceding Sketch command <code>using h1</code>
  - Open goal <code>continuous_on {z. 0 &lt; Re z} h</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` (after sketch line 18)
  - Preceding Sketch command <code>have dist1: "(distance P Q)^2 =</code>
  - Open goal <code>(distance P Q)\&lt;^sup&gt;2 = (abscissa Q - abscissa P)\&lt;^sup&gt;2 + (ordinate Q - ordinate P)\&lt;^sup&gt;2</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 57)
  - Preceding Sketch command <code>have ae1: "AE x in lebesgue_on {a..b}. x \&lt;in&gt; {a..b} - {a}"</code>
  - Open goal <code>AE x in lebesgue_on {a..b}. x \&lt;in&gt; {a..b} - {a}</code>
- `076_fourier_series/simple_Fourier_convergence_periodic` (after sketch line 70)
  - Preceding Sketch command <code>using csum1[of n]</code>
  - Open goal <code>(\&lt;Sum&gt;k\&lt;le&gt;n. Fourier_coefficient (\&lt;lambda&gt;x. f x - f t) k * trigonometric_set k t) = (\&lt;Sum&gt;k\&lt;le&gt;n. Fourier_coefficient f k * trigonometric_set k t) - f t</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 18)
  - Preceding Sketch command <code>using hom1 cont1 maps1</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (\&lt;lambda&gt;x. r (f x)) (\&lt;lambda&gt;x. r c)</code>
- `005_the_prime_number_theorem/mertens_summable` (after sketch line 16)
  - Preceding Sketch command <code>using bnd0 F_def</code>
  - Open goal <code>Bseq (fds_nth F)</code>
- `076_fourier_series/Fourier_series_l2_summable` (after sketch line 126)
  - Preceding Sketch command <code>using qcauchy1 that</code>
  - Open goal <code>(\&lt;And&gt;N. \&lt;forall&gt;m\&lt;ge&gt;N. \&lt;forall&gt;n\&lt;ge&gt;N. \&lt;bar&gt;(\&lt;Sum&gt;i\&lt;in&gt;I \&lt;inter&gt; {..m}. (orthonormal_coeff S w f i)\&lt;^sup&gt;2) - (\&lt;Sum&gt;i\&lt;in&gt;I \&lt;inter&gt; {..n}. (orthonormal_coeff S w f i)\&lt;^sup&gt;2)\&lt;bar&gt; &lt; e\&lt;^sup&gt;2 \&lt;Longrighta</code>
- `088_derangements_formula/card_derangements` (after sketch line 2)
  - Preceding Sketch command <code>show ?thesis using assms unfolding derangements_def</code>
  - Open goal <code>card {p. p permutes S \&lt;and&gt; (\&lt;forall&gt;x\&lt;in&gt;S. p x \&lt;noteq&gt; x)} = count_derangements n</code>
- `013_polyhedron_formula/Euler_Poincare_lemma` (after sketch line 18)
  - Preceding Sketch command <code>using assms(2,3) affp</code>
  - Open goal <code>interior (conic hull p) \&lt;noteq&gt; {}</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 45)
  - Preceding Sketch command <code>using int1 abs1</code>
  - Open goal <code>integrable (lebesgue_on {0..e}) (\&lt;lambda&gt;x. \&lt;bar&gt;(f (t + x) + f (t - x) - 2 * l) / x\&lt;bar&gt;)</code>
- `036_brouwer_fixed_point_theorem/brouwer_cube` (after sketch line 6)
  - Preceding Sketch command <code>using that</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;S. g x = x</code>
- `076_fourier_series/orthonormal_optimal_partial_sum` (after sketch line 36)
  - Preceding Sketch command <code>have nn1: "0 \&lt;le&gt; l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. ?c i * w i x)) \&lt;and&gt;</code>
  - Open goal <code>0 \&lt;le&gt; l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. orthonormal_coeff S w f i * w i x)) \&lt;and&gt; 0 \&lt;le&gt; l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x))</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (4)

Bad fact selection "that(3)" (length 1) (line 38)

- `098_bertrand_s_postulate/ln_primefact` (sketch line 38)
  - Sketch <code>using repr1[OF that(3)] by blast</code>

Failed to apply initial proof method (line 80)

- `098_bertrand_s_postulate/psi_bounds_induct` (sketch line 80)
  - Sketch <code>proof (rule sum.cong[OF refl])</code>

Undefined fact: "filterlim_sequentially" (line 7)

- `076_fourier_series/Riemann_lebesgue_sin` (sketch line 7)
  - Sketch <code>by (simp add: filterlim_sequentially)</code>

exception THM 0 raised (line 307 of "drule.ML")

- `013_polyhedron_formula/hyperplane_cellcomplex_Inter` (sketch line 8)
  - Sketch <code>using assms[OF that(1)] unfolding hyperplane_cellcomplex_def by blast</code>


## Isabelle proof check · `timeout` (2)

native build deadline exceeded; inspect /data/not_backed_up/yxu209/itpeval-modify/eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/expand/work/target-y0eqdixo/search/build.log (exit status -15);...

- `076_fourier_series/differentiable_Fourier_convergence_periodic`

native build deadline exceeded; inspect /data/not_backed_up/yxu209/itpeval-modify/eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/expand/work/target-w8evm07d/search/build.log (exit status -15);...

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma`


## Sketch refused by the safety guard · `sketch_error` (2)

proof contains admission or forbidden command: context

- `098_bertrand_s_postulate/fact_psi_bound_even`

proof contains admission or forbidden command: context, definition, lemma

- `030_the_ballot_problem/valid_countings_Suc_Suc`


## Isabelle proof check · `rejected_proof` (1)

forbidden proof command: I

- `076_fourier_series/Weierstrass_trig_polynomial`


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/expand`.
