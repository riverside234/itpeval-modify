# Failure summary

[Run summary](../hundred-theorems-n325-seed-42-draft.md)

**61 of 325 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (49)

native Sledgehammer timed out

- `098_bertrand_s_postulate/ln_primefact` (after sketch line 36)
  - Preceding Sketch command <code>using prime1 qprime1 jpos1 deq1 dvd2 ndvd2</code>
  - Open goal <code>q = p</code>
- `076_fourier_series/has_integral_Fejer_kernel_half` (after sketch line 17)
  - Preceding Sketch command <code>using integral_reflect_and_add even1 abs1 has_integral_Fejer_kernel</code>
  - Open goal <code>integral\&lt;^sup&gt;L (lebesgue_on {- pi..pi}) (Fejer_kernel n) = 2 * integral\&lt;^sup&gt;L (lebesgue_on {0..pi}) (Fejer_kernel n)</code>
- `098_bertrand_s_postulate/ln_fact_bounds` (after sketch line 38)
  - Preceding Sketch command <code>using MVT cont1 deriv2 less1</code>
  - Open goal <code>\&lt;exists&gt;z&gt;real m. z &lt; real (Suc m) \&lt;and&gt; f (real (Suc m)) - f (real m) = (real (Suc m) - real m) * (ln z + 1)</code>
- `013_polyhedron_formula/Euler_polyhedral_cone` (after sketch line 7)
  - Preceding Sketch command <code>using assms(1) assms(2) ne1</code>
  - Open goal <code>\&lt;exists&gt;N. finite N \&lt;and&gt; 0 \&lt;notin&gt; N \&lt;and&gt; S = {x. \&lt;forall&gt;a\&lt;in&gt;N. a \&lt;bullet&gt; x \&lt;le&gt; 0}</code>
- `013_polyhedron_formula/Euler_characterstic_lemma` (after sketch line 53)
  - Preceding Sketch command <code>unfolding hyperplane_cell hyperplane_equiv_def hyperplane_side_def</code>
  - Open goal <code>\&lt;lbrakk&gt;\&lt;exists&gt;x. c = {y. \&lt;forall&gt;h\&lt;in&gt;A. sgn (fst h \&lt;bullet&gt; x - snd h) = sgn (fst h \&lt;bullet&gt; y - snd h)}; c \&lt;subseteq&gt; {x. fst h \&lt;bullet&gt; x = snd h} \&lt;or&gt; c \&lt;subseteq&gt; {x. fst h \&lt;bullet&gt; x &lt; snd h} \&lt;or&gt; c \</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 23)
  - Preceding Sketch command <code>using d2 op1</code>
  - Open goal <code>open {z. 0 &lt; Re z \&lt;and&gt; d1 z \&lt;noteq&gt; 0}</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 26)
  - Preceding Sketch command <code>unfolding f_def</code>
  - Open goal <code>continuous_on {a..b} (\&lt;lambda&gt;x. d * max 0 (1 - (x - a) / h))</code>
- `076_fourier_series/Weierstrass_trig_polynomial` (after sketch line 58)
  - Preceding Sketch command <code>using constrep1[where c=c] unfolding A_def</code>
  - Open goal <code>(\&lt;lambda&gt;z. c) \&lt;in&gt; {p. continuous_on (sphere 0 1) p \&lt;and&gt; (\&lt;exists&gt;n a b. \&lt;forall&gt;x. p (exp (Complex 0 x)) = (\&lt;Sum&gt;k\&lt;le&gt;n. a k * sin (real k * x) + b k * cos (real k * x)))}</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 39)
  - Preceding Sketch command <code>using cont3 map3 end3 end4 unfolding homotopic_with_canon_def</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T f (\&lt;lambda&gt;x. r c)</code>
- `005_the_prime_number_theorem/mertens_summable` (after sketch line 9)
  - Preceding Sketch command <code>using mertens_bounded natfun_bigo_1E</code>
  - Open goal <code>(\&lt;And&gt;K. \&lt;forall&gt;n. \&lt;bar&gt;\&lt;MM&gt; (real n) - ln (real n)\&lt;bar&gt; \&lt;le&gt; K \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `030_the_ballot_problem/valid_countings_Suc_Suc` (after sketch line 77)
  - Preceding Sketch command <code>using that assms space1 prefix1 count1 unfolding V_def WA_def E_def</code>
  - Open goal <code>f(Suc (a + b + 1) := A) \&lt;in&gt; {f \&lt;in&gt; {f \&lt;in&gt; {1..Suc a + Suc b} \&lt;rightarrow&gt;\&lt;^sub&gt;E {A, B}. card {x \&lt;in&gt; {1..Suc a + Suc b}. f x = A} = Suc a \&lt;and&gt; card {x \&lt;in&gt; {1..Suc a + Suc b}. f x = B} = Suc b \&lt;and&gt; (\&lt;fora</code>
- `076_fourier_series/Fourier_series_l2_summable` (after sketch line 26)
  - Preceding Sketch command <code>using sum_confine_eq_Int unfolding Q_def</code>
  - Open goal <code>sum (confine (\&lt;lambda&gt;i. (orthonormal_coeff S w f i)\&lt;^sup&gt;2) I) {..&lt;Suc n} = (\&lt;Sum&gt;i\&lt;in&gt;I \&lt;inter&gt; {..n}. (orthonormal_coeff S w f i)\&lt;^sup&gt;2)</code>
- `088_derangements_formula/card_derangements` (after sketch line 53)
  - Preceding Sketch command <code>using fin1 finite_derangements</code>
  - Open goal <code>\&lt;lbrakk&gt;finite U; \&lt;And&gt;A. finite A \&lt;Longrightarrow&gt; finite (derangements A)\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; finite {x. fst x \&lt;in&gt; U \&lt;and&gt; snd x \&lt;in&gt; derangements (U - {fst x})}</code>
- `013_polyhedron_formula/Euler_Poincare_lemma` (after sketch line 28)
  - Preceding Sketch command <code>using affp self1 unfolding s_def</code>
  - Open goal <code>affine hull (conic hull p) = UNIV</code>
- `013_polyhedron_formula/Euler_relation` (after sketch line 9)
  - Preceding Sketch command <code>using that assms(2)</code>
  - Open goal <code>f = p</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 51)
  - Preceding Sketch command <code>using int2 sub1 unfolding u_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. if x \&lt;in&gt; {0..a} then q x else 0) absolutely_integrable_on {- pi..pi}</code>
- `036_brouwer_fixed_point_theorem/brouwer_cube` (after sketch line 4)
  - Preceding Sketch command <code>using assms e1 kuhn_lemma kuhn_labelling_lemma'</code>
  - Open goal <code>\&lt;exists&gt;z\&lt;in&gt;cbox 0 One. norm (f z - z) &lt; e</code>
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected` (after sketch line 10)
  - Preceding Sketch command <code>using T</code>
  - Open goal <code>path_connected T</code>
- `098_bertrand_s_postulate/psi_bounds_ln_fact` (after sketch line 88)
  - Preceding Sketch command <code>using extend2 unfolding psi_def</code>
  - Open goal <code>sum mangoldt {1..n} - sum mangoldt {1..n div 2} = (\&lt;Sum&gt;d = 1..n. if d \&lt;le&gt; n div 2 then 0 else mangoldt d)</code>
- `076_fourier_series/Fourier_sum_limit_pair` (after sketch line 31)
  - Preceding Sketch command <code>using even1 e1</code>
  - Open goal <code>(\&lt;And&gt;M. \&lt;forall&gt;q\&lt;ge&gt;M. \&lt;bar&gt;S (2 * q) - l\&lt;bar&gt; &lt; e / 2 \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/Hoelder_Fourier_convergence_periodic` (after sketch line 17)
  - Preceding Sketch command <code>using x1</code>
  - Open goal <code>1 / 4 \&lt;le&gt; \&lt;bar&gt;sin (x / 2) / x\&lt;bar&gt;</code>
- `049_the_cayley-hamilton_theorem/Cayley_Hamilton` (after sketch line 18)
  - Preceding Sketch command <code>using N_def</code>
  - Open goal <code>degree (to_fun Q i j) \&lt;le&gt; N</code>
- `076_fourier_series/Fourier_sum_limit_sine_part` (after sketch line 26)
  - Preceding Sketch command <code>using hk1 kernel1</code>
  - Open goal <code>h absolutely_integrable_on {0..d}</code>
- `076_fourier_series/Fejer_kernel_continuous_strong` (after sketch line 7)
  - Preceding Sketch command <code>using sum1</code>
  - Open goal <code>continuous_on {- (2 * pi)&lt;..&lt;2 * pi} (\&lt;lambda&gt;x. (\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n)</code>
- `076_fourier_series/Fourier_sum_offset` (after sketch line 11)
  - Preceding Sketch command <code>using int1 periodic integral_periodic_offset</code>
  - Open goal <code>integral {- pi..pi} (\&lt;lambda&gt;x. f (x + t)) = integral {- pi..pi} f</code>
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` (after sketch line 11)
  - Preceding Sketch command <code>using int1 periodic has_integral_periodic_offset</code>
  - Open goal <code>(\&lt;lambda&gt;x. f (x + t)) integrable_on {- pi..pi}</code>
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` (after sketch line 58)
  - Preceding Sketch command <code>using P3</code>
  - Open goal <code>(\&lt;And&gt;Q. (\&lt;And&gt;y. poly P y = (y - x) * poly Q y) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `005_the_prime_number_theorem/sum_goestozero_lemma` (after sketch line 86)
  - Preceding Sketch command <code>then show ?thesis unfolding H_def S_def</code>
  - Open goal <code>(- a N - L) * (\&lt;Sum&gt;i = M..N. 1 / real i) \&lt;le&gt; - (\&lt;Sum&gt;i = M..N. a i / real i)</code>
- `076_fourier_series/Fourier_Fejer_Cesaro_summable` (after sketch line 7)
  - Preceding Sketch command <code>using fr</code>
  - Open goal <code>((\&lt;lambda&gt;x. f (t + x)) \&lt;longlongrightarrow&gt; r) (at 0 within {0..})</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` (after sketch line 1)
  - Preceding Sketch command <code>by (induction r arbitrary: s) (auto split: if_splits)</code>
  - Open goal <code>s \&lt;in&gt; radicals r \&lt;Longrightarrow&gt; order s &lt; order r</code>
- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` (after sketch line 87)
  - Preceding Sketch command <code>using e1</code>
  - Open goal <code>\&lt;exists&gt;N. \&lt;forall&gt;n\&lt;ge&gt;N. 1 / real (Suc n) &lt; e</code>
- `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` (after sketch line 57)
  - Preceding Sketch command <code>using law1 law2 pr1</code>
  - Open goal <code>p * cos y + q * cos x = r</code>
- `005_the_prime_number_theorem/sum_goestozero_theorem` (after sketch line 14)
  - Preceding Sketch command <code>using summ t2</code>
  - Open goal <code>(\&lt;And&gt;N0. (\&lt;And&gt;M N. \&lt;lbrakk&gt;N0 \&lt;le&gt; M; M \&lt;le&gt; N\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; \&lt;bar&gt;\&lt;Sum&gt;i = M..N. a i / real i\&lt;bar&gt; &lt; t\&lt;^sup&gt;2) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `040_minkowski_s_fundamental_theorem/minkowski` (after sketch line 12)
  - Preceding Sketch command <code>using meas_B unfolding S_def</code>
  - Open goal <code>emeasure lebesgue ((*\&lt;^sub&gt;R) (1 / 2) ` B) = ennreal ((1 / 2) ^ CARD('n)) * emeasure lebesgue B</code>
- `040_minkowski_s_fundamental_theorem/blichfeldt` (after sketch line 13)
  - Preceding Sketch command <code>have box1: "\&lt;exists&gt;n::nat. x \&lt;in&gt; cbox (- vec (real n)) (vec (real n))"</code>
  - Open goal <code>\&lt;exists&gt;n. x \&lt;in&gt; cbox (- vec (real n)) (vec (real n))</code>
- `036_brouwer_fixed_point_theorem/retract_of_contractible` (after sketch line 43)
  - Preceding Sketch command <code>using cont4 image4 end3 end4</code>
  - Open goal <code>\&lt;exists&gt;a h. continuous_map (prod_topology (top_of_set {0..1}) (top_of_set S)) (top_of_set S) h \&lt;and&gt; (\&lt;forall&gt;x. h (0, x) = id x) \&lt;and&gt; (\&lt;forall&gt;x. h (1, x) = a) \&lt;and&gt; (\&lt;forall&gt;t\&lt;in&gt;{0..1}. True)</code>
- `076_fourier_series/Riemann_localization_integral_range` (after sketch line 19)
  - Preceding Sketch command <code>using sub1 unfolding g_def</code>
  - Open goal <code>LINT x|lebesgue_on {- pi..pi}. Dirichlet_kernel n x * (if x \&lt;in&gt; {- d..d} then f x else 0) = LINT x|lebesgue_on {- d..d}. Dirichlet_kernel n x * f x</code>
- `015_the_fundamental_theorem_of_integral_calculus/integral_null` (after sketch line 3)
  - Preceding Sketch command <code>using has_integral_null integral_unique</code>
  - Open goal <code>integral (cbox a b) f = 0</code>
- `076_fourier_series/bi_differentiable_Fourier_convergence_periodic` (after sketch line 8)
  - Preceding Sketch command <code>using der1</code>
  - Open goal <code>A h = h * A 1</code>
- `030_the_ballot_problem/main_real` (after sketch line 2)
  - Preceding Sketch command <code>show ?thesis using assms main_nat</code>
  - Open goal <code>real (valid_countings a b) = (real a - real b) / (real a + real b) * real (all_countings a b)</code>
- `036_brouwer_fixed_point_theorem/no_retraction_cball` (after sketch line 35)
  - Preceding Sketch command <code>using z1</code>
  - Open goal <code>x - a = 0</code>
- `036_brouwer_fixed_point_theorem/deformation_retract` (after sketch line 37)
  - Preceding Sketch command <code>using hom2 cont1 range3</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) S S p (\&lt;lambda&gt;x. p (f x))</code>
- `076_fourier_series/Riemann_localization_integral` (after sketch line 10)
  - Preceding Sketch command <code>unfolding K_def</code>
  - Open goal <code>compact {x \&lt;in&gt; {- pi..pi}. d \&lt;le&gt; \&lt;bar&gt;x\&lt;bar&gt;}</code>
- `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` (after sketch line 43)
  - Preceding Sketch command <code>using insert.hyps</code>
  - Open goal <code>(\&lt;Sum&gt;T\&lt;in&gt;Pow I. (- 1) ^ card (insert x T)) = - (\&lt;Sum&gt;T\&lt;in&gt;Pow I. (- 1) ^ card T) open type: 'b (the target does not have it)</code>
- `040_minkowski_s_fundamental_theorem/minkowski_compact` (after sketch line 43)
  - Preceding Sketch command <code>using assms(2) meas1 c1 unfolding D_def</code>
  - Open goal <code>emeasure lebesgue ((*\&lt;^sub&gt;R) (c n) ` B) = ennreal (c n ^ CARD('n) * Sigma_Algebra.measure lebesgue B)</code>
- `036_brouwer_fixed_point_theorem/contractible_sphere` (after sketch line 27)
  - Preceding Sketch command <code>using hom1 q1 pos1 b1</code>
  - Open goal <code>sphere a r retract_of cball a r</code>
- `076_fourier_series/Riemann_lebesgue` (after sketch line 57)
  - Preceding Sketch command <code>using lim1 e1</code>
  - Open goal <code>(\&lt;And&gt;N. (\&lt;And&gt;n. N \&lt;le&gt; n \&lt;Longrightarrow&gt; \&lt;bar&gt;Fourier_coefficient g n\&lt;bar&gt; &lt; e / 2) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `005_the_prime_number_theorem/analytic_newman_variant` (after sketch line 22)
  - Preceding Sketch command <code>using ga1 pa1 za1 unfolding H_def</code>
  - Open goal <code>(\&lt;lambda&gt;z. pre_newman z + G z + c * ((z - 1) * pre_zeta 1 z + 1)) analytic_on {s. 1 \&lt;le&gt; Re s}</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` (after sketch line 19)
  - Preceding Sketch command <code>using eq2 repr1 nz1</code>
  - Open goal <code>real_of_int p ^ 3 = real_of_int q * (3 * real_of_int p * real_of_int q + (real_of_int q)\&lt;^sup&gt;2)</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (11)

Failed to refine any pending goal

- `098_bertrand_s_postulate/psi_bounds_sustained_induct` (sketch line 67)
  - Sketch <code>show "(2::real)^j \&lt;le&gt; real n - 1"</code>
- `098_bertrand_s_postulate/fact_psi_bound_even` (sketch line 28)
  - Sketch <code>show "?f d = 0"</code>
- `083_the_friendship_theorem/even_card_set` (sketch line 13)
  - Sketch <code>show "even (card B)"</code>
- `098_bertrand_s_postulate/psi_double_lemma` (sketch line 33)
  - Sketch <code>show "4 * ln (1 + 1199) + 3 \&lt;le&gt; (1 + 1199) / (38::real)"</code>
- `100_descartes_rule_of_signs/arthan` (sketch line 23)
  - Sketch <code>show "sign_changes ys &gt; sign_changes (psums ys) \&lt;and&gt;</code>
- `034_divergence_of_the_harmonic_series/not_convergent_harm` (sketch line 72)
  - Sketch <code>with upper1 show False by linarith</code>
- `030_the_ballot_problem/all_countings` (sketch line 73)
  - Sketch <code>show "G \&lt;in&gt; Y \&lt;rightarrow&gt; X" by (rule mapG1)</code>

Type unification failed

- `013_polyhedron_formula/hyperplane_cell_singleton` (sketch line 18)
  - Sketch <code>have aw1: "a \&lt;bullet&gt; ((t / (a \&lt;bullet&gt; a)) *R a) = t" for t :: real</code>

Inner syntax error (line 19)

- `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` (sketch line 19)
  - Sketch <code>define O :: "'a set" where "O = T \&lt;inter&gt; r -` W"</code>

Undefined fact: "sum.subset" (line 45)

- `076_fourier_series/Fourier_sum_0` (sketch line 45)
  - Sketch <code>proof (rule sum.subset)</code>

Outer syntax error (line 6): name expected,

- `076_fourier_series/Riemann_localization_integral_range_half` (sketch line 2)
  - Sketch <code>have eq1:</code>


## Isabelle proof check (Sledgehammer) · `sketch_step_failure` (1)

exception Interrupt_Breakdown raised (line 77 of "./basis/PolyMLException.sml")

- `076_fourier_series/Weierstrass_l2_trig_polynomial` (after sketch line 16)
  - Preceding Sketch command <code>using Weierstrass_trig_polynomial g1 g2 pos2 by blast</code>
  - Open goal <code>(\&lt;And&gt;a b n. (\&lt;And&gt;x. x \&lt;in&gt; {- pi..pi} \&lt;Longrightarrow&gt; \&lt;bar&gt;g x - (\&lt;Sum&gt;k\&lt;le&gt;n. a k * sin (real k * x) + b k * cos (real k * x))\&lt;bar&gt; &lt; e / 6) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/draft`.
