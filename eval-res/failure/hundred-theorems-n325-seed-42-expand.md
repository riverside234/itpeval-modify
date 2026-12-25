# Failure summary

[Run summary](../hundred-theorems-n325-seed-42-expand.md)

**71 of 325 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (52)

native Sledgehammer timed out

- `098_bertrand_s_postulate/ln_primefact` (after sketch line 5) · reused result
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>(\&lt;Prod&gt;d = 1..n. if primepow d \&lt;and&gt; d dvd n then aprimedivisor d else 1) = n</code>
- `084_morley_s_theorem/Morley` (after sketch line 5) · reused result
  - Preceding Sketch command <code>using assms(1) angle_sum_triangle angle_sum_triangle' angle_sum_triangle_c</code>
  - Open goal <code>angle_c B A C + angle_c C B A + angle_c A C B = pi \&lt;or&gt; angle_c B A C + angle_c C B A + angle_c A C B = - pi</code>
- `013_polyhedron_formula/Euler_polyhedral_cone` (after sketch line 7) · reused result
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>(\&lt;And&gt;A x. \&lt;lbrakk&gt;finite A; A \&lt;noteq&gt; {}; \&lt;And&gt;a. a \&lt;in&gt; A \&lt;Longrightarrow&gt; a \&lt;noteq&gt; 0; S = {y. \&lt;forall&gt;a\&lt;in&gt;A. a \&lt;bullet&gt; y \&lt;le&gt; 0}; \&lt;And&gt;a. a \&lt;in&gt; A \&lt;Longrightarrow&gt; 0 &lt; a \&lt;bullet&gt; x\&lt;rbrakk&gt; \&lt;Longrig</code>
- `013_polyhedron_formula/Euler_characterstic_lemma` (after sketch line 51) · reused result
  - Preceding Sketch command <code>unfolding Euler_characteristic_def</code>
  - Open goal <code>(\&lt;Sum&gt;C | hyperplane_cell (insert h A) C \&lt;and&gt; C \&lt;subseteq&gt; C. (- 1) ^ nat (aff_dim C)) = (\&lt;Sum&gt;C | hyperplane_cell A C \&lt;and&gt; C \&lt;subseteq&gt; C. (- 1) ^ nat (aff_dim C))</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 12) · reused result
  - Preceding Sketch command <code>using hp1 unfolding U_def</code>
  - Open goal <code>open {z. 0 &lt; Re z \&lt;and&gt; (z - 1) * pre_zeta 1 z + 1 \&lt;noteq&gt; 0}</code>
- `030_the_ballot_problem/valid_countings` (after sketch line 41) · reused result
  - Preceding Sketch command <code>using True bin1 bin2</code>
  - Open goal <code>(Suc a + Suc b) * ((a - Suc b) * (a + Suc b choose a) + (Suc a - b) * (Suc a + b choose Suc a)) = (a + Suc b) * (a - b) * (Suc a + Suc b choose Suc a)</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 11) · reused result
  - Preceding Sketch command <code>unfolding h_def using assms</code>
  - Open goal <code>min ((b - a) / 2) (e\&lt;^sup&gt;2 / (2 * (d\&lt;^sup&gt;2 + 1))) * d\&lt;^sup&gt;2 &lt; e\&lt;^sup&gt;2</code>
- `076_fourier_series/simple_Fourier_convergence_periodic` (after sketch line 22) · reused result
  - Preceding Sketch command <code>have ae1: "AE x in lebesgue_on {-pi..pi}. x \&lt;noteq&gt; 0"</code>
  - Open goal <code>AE x in lebesgue_on {- pi..pi}. x \&lt;noteq&gt; 0</code>
- `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` (after sketch line 5) · reused result
  - Preceding Sketch command <code>have nonneg1: "0 \&lt;le&gt; norm x * norm y"</code>
  - Open goal <code>0 \&lt;le&gt; norm x * norm y</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 17) · reused result
  - Preceding Sketch command <code>using hom1 cont1 maps1</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (\&lt;lambda&gt;x. r (f x)) (\&lt;lambda&gt;x. r c)</code>
- `005_the_prime_number_theorem/mertens_summable` (after sketch line 9) · reused result
  - Preceding Sketch command <code>using ana1 Newman_Ingham bounded_coeffs_newman_minus_deriv_zeta</code>
  - Open goal <code>summable (\&lt;lambda&gt;n. (complex_of_real (\&lt;MM&gt; (real n) - ln (real n)) + c) / complex_of_nat n)</code>
- `076_fourier_series/Fourier_series_l2_summable` (after sketch line 65) · reused result
  - Preceding Sketch command <code>using conv1 ep2</code>
  - Open goal <code>(\&lt;And&gt;N. (\&lt;And&gt;m n. \&lt;lbrakk&gt;N \&lt;le&gt; m; N \&lt;le&gt; n\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; \&lt;bar&gt;Q n - Q m\&lt;bar&gt; &lt; e\&lt;^sup&gt;2) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `088_derangements_formula/card_derangements` (after sketch line 22) · reused result
  - Preceding Sketch command <code>using fin1 fresh1 y1 derangements_swap</code>
  - Open goal <code>card {d \&lt;in&gt; derangements (insert x A). d x = y \&lt;and&gt; d y = x} = card (derangements (A - {y}))</code>
- `013_polyhedron_formula/Euler_Poincare_lemma` (after sketch line 17) · reused result
  - Preceding Sketch command <code>using assms nonempty1 poly1 con1 unfolding s_def</code>
  - Open goal <code>interior (conic hull p) \&lt;noteq&gt; {}</code>
- `013_polyhedron_formula/Euler_relation` (after sketch line 7) · reused result
  - Preceding Sketch command <code>using assms(1,2) that</code>
  - Open goal <code>f = p</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 12) · reused result
  - Preceding Sketch command <code>using int0d a1 unfolding g_def</code>
  - Open goal <code>integrable (lebesgue_on {0..a}) (\&lt;lambda&gt;x. \&lt;bar&gt;(f (t + x) + f (t - x) - 2 * l) / x\&lt;bar&gt;)</code>
- `036_brouwer_fixed_point_theorem/brouwer_cube` (after sketch line 3) · reused result
  - Preceding Sketch command <code>using assms that kuhn_lemma kuhn_labelling_lemma</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;cbox 0 One. dist (f x) x &lt; e</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` (after sketch line 9) · reused result
  - Preceding Sketch command <code>have no1: "\&lt;And&gt;z::real. z \&lt;in&gt; \&lt;rat&gt; \&lt;Longrightarrow&gt; z^3 \&lt;noteq&gt; 2"</code>
  - Open goal <code>\&lt;And&gt;z. z \&lt;in&gt; \&lt;rat&gt; \&lt;Longrightarrow&gt; z ^ 3 \&lt;noteq&gt; 2</code>
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected` (after sketch line 2) · reused result
  - Preceding Sketch command <code>show ?thesis using assms</code>
  - Open goal <code>simply_connected S</code>
- `098_bertrand_s_postulate/psi_sqrt` (after sketch line 11) · reused result
  - Preceding Sketch command <code>have divisor_square1: "aprimedivisor (m^2) = aprim edivisor m" for m :: nat</code>
  - Open goal <code>aprimedivisor (m\&lt;^sup&gt;2) = aprim edivisor m open type: 'a (the target does not have it)</code>
- `098_bertrand_s_postulate/psi_bounds_ln_fact` (after sketch line 74) · reused result
  - Preceding Sketch command <code>using half1 unfolding psi_def</code>
  - Open goal <code>sum mangoldt {1..n} - sum mangoldt {1..n div 2} = (\&lt;Sum&gt;d = 1..n. if d \&lt;le&gt; n div 2 then 0 else mangoldt d)</code>
- `076_fourier_series/Fourier_sum_limit_pair` (after sketch line 30) · reused result
  - Preceding Sketch command <code>using coeff1 pos1</code>
  - Open goal <code>(\&lt;And&gt;N2. (\&lt;And&gt;n. N2 \&lt;le&gt; n \&lt;Longrightarrow&gt; \&lt;bar&gt;Fourier_coefficient f n\&lt;bar&gt; &lt; e / 2) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `036_brouwer_fixed_point_theorem/brouwer` (after sketch line 3) · reused result
  - Preceding Sketch command <code>using S(1)</code>
  - Open goal <code>(\&lt;And&gt;e. \&lt;lbrakk&gt;0 &lt; e; S \&lt;subseteq&gt; cball 0 e\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/Fejer_kernel` (after sketch line 93) · reused result
  - Preceding Sketch command <code>using sum1 mult1[where n=n] nreal1 False2</code>
  - Open goal <code>(\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n = (sin (real n / 2 * x))\&lt;^sup&gt;2 / (2 * real n * (sin (x / 2))\&lt;^sup&gt;2)</code>
- `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` (after sketch line 6) · reused result
  - Preceding Sketch command <code>using r</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) T T (r \&lt;circ&gt; id) id</code>
- `076_fourier_series/Hoelder_Fourier_convergence_periodic` (after sketch line 2) · reused result
  - Preceding Sketch command <code>have sin1: "\&lt;And&gt;x::real. \&lt;bar&gt;x\&lt;bar&gt; &lt; 1 \&lt;Longrightarrow&gt; \&lt;bar&gt;x\&lt;bar&gt; \&lt;le&gt; 4 * \&lt;bar&gt;sin (x/2)\&lt;bar&gt;"</code>
  - Open goal <code>\&lt;And&gt;x. \&lt;bar&gt;x\&lt;bar&gt; &lt; 1 \&lt;Longrightarrow&gt; \&lt;bar&gt;x\&lt;bar&gt; \&lt;le&gt; 4 * \&lt;bar&gt;sin (x / 2)\&lt;bar&gt;</code>
- `100_descartes_rule_of_signs/sign_changes_decompose` (after sketch line 59) · reused result
  - Preceding Sketch command <code>show ?thesis using ih1 Cons True</code>
  - Open goal <code>sign_changes ((a # xs) @ x # ys) = sign_changes ((a # xs) @ [x]) + sign_changes (x # ys)</code>
- `049_the_cayley-hamilton_theorem/Cayley_Hamilton` (after sketch line 14) · reused result
  - Preceding Sketch command <code>using adj1 coeff_mult_sum coeff_mult_C coeff_mult_X</code>
  - Open goal <code>coeff (charpoly A) i *\&lt;^sub&gt;S 1 = (if i = 0 then 0 else map_sq_matrix (\&lt;lambda&gt;p. coeff p (i - 1)) B) - map_sq_matrix (\&lt;lambda&gt;p. coeff p i) B * A</code>
- `076_fourier_series/Fourier_sum_limit_sine_part` (after sketch line 10) · reused result
  - Preceding Sketch command <code>using f periodic unfolding h_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. f (t + x) + f (t - x) - 2 * l) absolutely_integrable_on {- pi..pi}</code>
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` (after sketch line 19) · reused result
  - Preceding Sketch command <code>using hom1 cont1 im1</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (\&lt;lambda&gt;x. r (f x)) (\&lt;lambda&gt;x. r (g x))</code>
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` (after sketch line 15) · reused result
  - Preceding Sketch command <code>using finite1</code>
  - Open goal <code>(\&lt;And&gt;d. \&lt;lbrakk&gt;0 &lt; d; \&lt;And&gt;y. \&lt;lbrakk&gt;y \&lt;noteq&gt; x; \&lt;bar&gt;y - x\&lt;bar&gt; \&lt;le&gt; d\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; poly f y \&lt;noteq&gt; 0\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `005_the_prime_number_theorem/sum_goestozero_lemma` (after sketch line 13) · reused result
  - Preceding Sketch command <code>using le that</code>
  - Open goal <code>a m + ln (real m) \&lt;le&gt; a n + ln (real n)</code>
- `076_fourier_series/Fourier_Fejer_Cesaro_summable` (after sketch line 6) · reused result
  - Preceding Sketch command <code>using fl</code>
  - Open goal <code>((\&lt;lambda&gt;x. f (t - x)) \&lt;longlongrightarrow&gt; l) (at 0 within {0..})</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` (after sketch line 1) · reused result
  - Preceding Sketch command <code>by (induction r arbitrary: s) (auto split: if_splits)</code>
  - Open goal <code>s \&lt;in&gt; radicals r \&lt;Longrightarrow&gt; order s &lt; order r</code>
- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` (after sketch line 9)
  - Preceding Sketch command <code>using that</code>
  - Open goal <code>\&lt;exists&gt;l. (h \&lt;longlongrightarrow&gt; l) F open type: 'i (the target does not have it)</code>
- `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous` (after sketch line 4)
  - Preceding Sketch command <code>using assms comp1</code>
  - Open goal <code>uniform_continuous_on (cbox a b) f</code>
- `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` (after sketch line 25)
  - Preceding Sketch command <code>using cosine_law_triangle'[where a=a and b=b and c=c]</code>
  - Open goal <code>cos (angle c a b + angle a b c) = - cos (angle b c a)</code>
- `005_the_prime_number_theorem/sum_goestozero_theorem` (after sketch line 9)
  - Preceding Sketch command <code>using summ d1</code>
  - Open goal <code>(\&lt;And&gt;N0. (\&lt;And&gt;M N. N0 \&lt;le&gt; M \&lt;Longrightarrow&gt; \&lt;bar&gt;\&lt;Sum&gt;i = M..N. a i / real i\&lt;bar&gt; &lt; (e / 8)\&lt;^sup&gt;2) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `040_minkowski_s_fundamental_theorem/minkowski` (after sketch line 12)
  - Preceding Sketch command <code>using meas_B unfolding S_def</code>
  - Open goal <code>emeasure lebesgue ((*\&lt;^sub&gt;R) (1 / 2) ` B) = ennreal ((1 / 2) ^ CARD('n)) * emeasure lebesgue B</code>
- `040_minkowski_s_fundamental_theorem/blichfeldt` (after sketch line 11)
  - Preceding Sketch command <code>unfolding U_def P_def</code>
  - Open goal <code>emeasure lebesgue S \&lt;le&gt; 1</code>
- `036_brouwer_fixed_point_theorem/retract_of_contractible` (after sketch line 2)
  - Preceding Sketch command <code>show ?thesis using assms</code>
  - Open goal <code>contractible S</code>
- `011_the_infinitude_of_primes/chinese_remainder` (after sketch line 16)
  - Preceding Sketch command <code>using cop1 d1 False</code>
  - Open goal <code>\&lt;exists&gt;x. c * x mod d = 1</code>
- `036_brouwer_fixed_point_theorem/deformation_retract` (after sketch line 34)
  - Preceding Sketch command <code>using hom2 cont1 map3</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) S S r (\&lt;lambda&gt;x. r (f x))</code>
- `076_fourier_series/Weierstrass_l2_trig_polynomial` (after sketch line 42)
  - Preceding Sketch command <code>using si4 si5 point1 l2norm_le</code>
  - Open goal <code>l2norm {- pi..pi} (\&lt;lambda&gt;x. g x - p x) \&lt;le&gt; l2norm {- pi..pi} (\&lt;lambda&gt;x. d)</code>
- `076_fourier_series/Riemann_localization_integral` (after sketch line 11)
  - Preceding Sketch command <code>unfolding q_def</code>
  - Open goal <code>bounded ((\&lt;lambda&gt;x. if \&lt;bar&gt;x\&lt;bar&gt; &lt; d then 0 else inverse (2 * sin (x / 2))) ` {- pi..pi})</code>
- `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` (after sketch line 8)
  - Preceding Sketch command <code>using assms(1) cx1 cy1 Euler_characteristic_cellcomplex_Un</code>
  - Open goal <code>Euler_characteristic A (X \&lt;union&gt; Y) + Euler_characteristic A (X \&lt;inter&gt; Y) = Euler_characteristic A X + Euler_characteristic A Y</code>
- `036_brouwer_fixed_point_theorem/frontier_subset_retraction` (after sketch line 49)
  - Preceding Sketch command <code>using cont3 avoid1 unfolding p_def</code>
  - Open goal <code>continuous_on (cball a B) (\&lt;lambda&gt;x. a + (B / norm (q x - a)) *\&lt;^sub&gt;R (q x - a))</code>
- `040_minkowski_s_fundamental_theorem/minkowski_compact` (after sketch line 23)
  - Preceding Sketch command <code>using assms(2) c1 unfolding C_def</code>
  - Open goal <code>emeasure lebesgue ((*\&lt;^sub&gt;R) (c n) ` B) = ennreal (c n ^ CARD('n)) * emeasure lebesgue B</code>
- `036_brouwer_fixed_point_theorem/contractible_sphere` (after sketch line 21)
  - Preceding Sketch command <code>using pos1</code>
  - Open goal <code>sphere a r retract_of cball a r - {a}</code>
- `005_the_prime_number_theorem/analytic_newman_variant` (after sketch line 29)
  - Preceding Sketch command <code>using han1 hzero1</code>
  - Open goal <code>(\&lt;lambda&gt;z. if z = 1 then deriv h 1 else h z / (z - 1)) analytic_on {s. 1 \&lt;le&gt; Re s}</code>
- `013_polyhedron_formula/Euler_characteristic_cell_Union` (after sketch line 4)
  - Preceding Sketch command <code>unfolding disjnt_def</code>
  - Open goal <code>{C. hyperplane_cell A C \&lt;and&gt; C \&lt;subseteq&gt; \&lt;Union&gt; \&lt;C&gt;} = \&lt;C&gt;</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` (after sketch line 17)
  - Preceding Sketch command <code>using rat1 eq2</code>
  - Open goal <code>y \&lt;in&gt; \&lt;int&gt;</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (17)

Failed to refine any pending goal

- `098_bertrand_s_postulate/psi_bounds_sustained_induct` (sketch line 1) · reused result
  - Sketch <code>proof -</code>
- `076_fourier_series/Weierstrass_trig_polynomial` (sketch line 16) · reused result
  - Sketch <code>show "continuous (at z within sphere (0::complex) 1) (g \&lt;circ&gt; Im \&lt;circ&gt; Ln)"</code>
- `013_polyhedron_formula/finite_hyperplane_cells` (sketch line 31) · reused result
  - Sketch <code>show "(\&lt;lambda&gt;(C1, C2). C1 \&lt;inter&gt; C2) (C1, C2) = C"</code>
- `076_fourier_series/bi_differentiable_Fourier_convergence_periodic` (sketch line 71)
  - Sketch <code>show "\&lt;And&gt;x. f (x + 2 * pi) = f x" by (rule periodic)</code>
- `036_brouwer_fixed_point_theorem/no_retraction_cball` (sketch line 49)
  - Sketch <code>with x3 assms show False by simp</code>
- `011_the_infinitude_of_primes/primes_infinite` (sketch line 10)
  - Sketch <code>show ?thesis</code>
- `034_divergence_of_the_harmonic_series/not_convergent_harm` (sketch line 13)
  - Sketch <code>show ?thesis using sum1 notsum1 by contradiction</code>
- `013_polyhedron_formula/Euler_poincare_special` (sketch line 29)
  - Sketch <code>show "i + (- i + x) = x"</code>

Outer syntax error (line 59): command expected,

- `098_bertrand_s_postulate/ln_fact_conv_mangoldt` (sketch line 56) · reused result
  - Sketch <code>qed</code>

Outer syntax error (line 21): keyword "(" expected,

- `013_polyhedron_formula/hyperplane_cell_Int_open_affine` (sketch line 21) · reused result
  - Sketch <code>proof (consider</code>

Outer syntax error (line 4): name expected,

- `100_descartes_rule_of_signs/even_sign_changes_iff` (sketch line 2) · reused result
  - Sketch <code>have step1: "\&lt;forall&gt;x::'a. x \&lt;noteq&gt; 0 \&lt;longrightarrow&gt; last (x # xs) \&lt;noteq&gt; 0 \&lt;longrightarrow&gt;</code>

Inner syntax error (line 25)

- `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` (sketch line 23) · reused result
  - Sketch <code>have sumint1:</code>

Outer syntax error (line 5): name expected,

- `089_the_factor_and_remainder_theorems/poly_mult` (sketch line 2)
  - Sketch <code>have step1:</code>

Inner syntax error (line 29)

- `076_fourier_series/Riemann_localization_integral_range` (sketch line 28)
  - Sketch <code>have restrict1:</code>

Failed to apply initial proof method

- `089_the_factor_and_remainder_theorems/poly_add` (sketch line 7)
  - Sketch <code>proof</code>

exception Interrupt_Breakdown raised

- `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` (sketch line 31)
  - Sketch <code>unfolding d b1 c1</code>

Inner syntax error (line 55)

- `030_the_ballot_problem/all_countings` (sketch line 55)
  - Sketch <code>have out1: "\&lt;forall&gt;i\&lt;notin&gt;I. h i = undefined"</code>


## Isabelle proof check (Sledgehammer) · `sketch_step_failure` (2)

exception Interrupt_Breakdown raised (line 77 of "./basis/PolyMLException.sml")

- `030_the_ballot_problem/valid_countings_Suc_Suc` (after sketch line 25) · reused result
  - Preceding Sketch command <code>unfolding Y1_def</code>
  - Open goal <code>finite {f \&lt;in&gt; {1..Suc n} \&lt;rightarrow&gt;\&lt;^sub&gt;E {A, B}. f (Suc n) = A \&lt;and&gt; P f}</code>

exception Interrupt_Breakdown raised

- `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` (after sketch line 19) · reused result
  - Preceding Sketch command <code>have eq1: "(\&lt;lambda&gt;x. Fejer_kernel n x * f x) =</code>
  - Open goal <code>(\&lt;lambda&gt;x. f x * (if n = 0 then 0 else (\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n)) = (\&lt;lambda&gt;x. inverse (real n) * (\&lt;Sum&gt;r&lt;n. f x * Dirichlet_kernel r x))</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/expand`.
