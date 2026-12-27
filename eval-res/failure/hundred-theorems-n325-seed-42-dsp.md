# Failure summary

[Run summary](../hundred-theorems-n325-seed-42-dsp.md)

**209 of 325 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (139)

native Sledgehammer timed out

- `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` (after sketch line 17)
  - Preceding Sketch command <code>using nx sledgehammer</code>
  - Open goal <code>(norm (y - (inner x y / (norm x)\&lt;^sup&gt;2) *\&lt;^sub&gt;R x))\&lt;^sup&gt;2 = (norm y)\&lt;^sup&gt;2 - (inner x y)\&lt;^sup&gt;2 / (norm x)\&lt;^sup&gt;2</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` (after sketch line 9)
  - Preceding Sketch command <code>show ?thesis using assms</code>
  - Open goal <code>abscissa M \&lt;in&gt; radical_sqrt \&lt;and&gt; ordinate M \&lt;in&gt; radical_sqrt</code>
- `098_bertrand_s_postulate/ln_primefact` (after sketch line 18)
  - Preceding Sketch command <code>using assms sledgehammer</code>
  - Open goal <code>n = (\&lt;Prod&gt;p | prime p \&lt;and&gt; p dvd n. p ^ multiplicity p n)</code>
- `088_derangements_formula/derangements_formula` (after sketch line 10)
  - Preceding Sketch command <code>have exp_series:</code>
  - Open goal <code>(\&lt;Sum&gt;k. (- 1) ^ k / fact k) = 1 / exp 1</code>
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` (after sketch line 2)
  - Preceding Sketch command <code>have expansion:</code>
  - Open goal <code>\&lt;And&gt;x. Dirichlet_kernel n x = 1 / 2 + (\&lt;Sum&gt;j = 1..n. cos (real j * x))</code>
- `076_fourier_series/has_integral_Fejer_kernel_half` (after sketch line 18)
  - Preceding Sketch command <code>unfolding Fejer_kernel_def</code>
  - Open goal <code>(\&lt;And&gt;A c. \&lt;lbrakk&gt;finite A; \&lt;And&gt;k. k \&lt;in&gt; A \&lt;Longrightarrow&gt; 0 &lt; k; AE x in lebesgue_on {0..pi}. (if n = 0 then 0 else (\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n) = 1 / 2 + (\&lt;Sum&gt;k\&lt;in&gt;A. c k * cos (real k * x))\</code>
- `036_brouwer_fixed_point_theorem/brouwer_weak` (after sketch line 21)
  - Preceding Sketch command <code>unfolding g_def using P_cont P_in assms(4) sledgehammer</code>
  - Open goal <code>continuous_on (cball a R) (\&lt;lambda&gt;y. f (P y))</code>
- `076_fourier_series/orthonormal_partial_sum_diff` (after sketch line 10)
  - Preceding Sketch command <code>using os w assms(4)</code>
  - Open goal <code>orthonormal_coeff S w (\&lt;lambda&gt;x. \&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x) i = (if i \&lt;in&gt; I then a i else 0)</code>
- `076_fourier_series/Riemann_lebesgue_sin_half` (after sketch line 18)
  - Preceding Sketch command <code>using g_integrable unfolding I_def g_def</code>
  - Open goal <code>LINT x|lebesgue. sin ((real n + 1 / 2) * x) * (if x \&lt;in&gt; {- pi..pi} then f x else 0) = LINT x|lebesgue_on {- pi..pi}. sin ((real n + 1 / 2) * x) * f x</code>
- `036_brouwer_fixed_point_theorem/brouwer_ball` (after sketch line 11)
  - Preceding Sketch command <code>using nonempty compact convex assms(2) maps brouwer</code>
  - Open goal <code>(\&lt;And&gt;x. \&lt;lbrakk&gt;x \&lt;in&gt; cball a e; f x = x\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt` (after sketch line 15)
  - Preceding Sketch command <code>using that sledgehammer</code>
  - Open goal <code>ln (real k) = (\&lt;Sum&gt;d = 1..n. if d dvd k then mangoldt d else 0)</code>
- `076_fourier_series/has_integral_Fejer_kernel` (after sketch line 15)
  - Preceding Sketch command <code>using False sledgehammer</code>
  - Open goal <code>AE x in lebesgue_on {- pi..pi}. Fejer_kernel n x = 1 / 2 + (\&lt;Sum&gt;k = 1..&lt;n. (1 - real k / real n) * cos (real k * x))</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` (after sketch line 1)
  - Preceding Sketch command <code>sledgehammer</code>
  - Open goal <code>finite (radicals e)</code>
- `011_the_infinitude_of_primes/bezout_prime` (after sketch line 10)
  - Preceding Sketch command <code>using coprime sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;u v. int a * u + int p * v = 1 \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/trigonometric_set_mul_absolutely_integrable` (after sketch line 13)
  - Preceding Sketch command <code>using cont compact_I</code>
  - Open goal <code>(\&lt;And&gt;M. \&lt;lbrakk&gt;0 \&lt;le&gt; M; \&lt;And&gt;x. x \&lt;in&gt; {- pi..pi} \&lt;Longrightarrow&gt; \&lt;bar&gt;trigonometric_set n x\&lt;bar&gt; \&lt;le&gt; M\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/differentiable_Fourier_convergence_periodic` (after sketch line 9)
  - Preceding Sketch command <code>using fdif sledgehammer</code>
  - Open goal <code>\&lt;exists&gt;C&gt;0. \&lt;exists&gt;d&gt;0. \&lt;forall&gt;u. \&lt;bar&gt;u\&lt;bar&gt; &lt; d \&lt;longrightarrow&gt; \&lt;bar&gt;if u = 0 then 0 else (f (t + u) - f t) / sin (u / 2)\&lt;bar&gt; \&lt;le&gt; C</code>
- `013_polyhedron_formula/Euler_characterstic_lemma` (after sketch line 2)
  - Preceding Sketch command <code>show ?thesis using assms</code>
  - Open goal <code>Euler_characteristic (insert h A) S = Euler_characteristic A S</code>
- `013_polyhedron_formula/hyperplane_cell_singleton` (after sketch line 22)
  - Preceding Sketch command <code>unfolding hyperplane_cell_def</code>
  - Open goal <code>(\&lt;exists&gt;x. C = Collect (hyperplane_equiv {(a, b)} x)) = (if a = 0 then C = UNIV else C = {x. a \&lt;bullet&gt; x = b} \&lt;or&gt; C = {x. a \&lt;bullet&gt; x &lt; b} \&lt;or&gt; C = {x. b &lt; a \&lt;bullet&gt; x})</code>
- `005_the_prime_number_theorem/analytic_zeta_derivdiff` (after sketch line 2)
  - Preceding Sketch command <code>obtain H :: "complex \&lt;Rightarrow&gt; complex" where</code>
  - Open goal <code>(\&lt;And&gt;H. \&lt;lbrakk&gt;H analytic_on UNIV; H 1 = 1; \&lt;And&gt;z. z \&lt;noteq&gt; 1 \&lt;Longrightarrow&gt; H z = (z - 1) * zeta z\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` (after sketch line 12)
  - Preceding Sketch command <code>using f periodic sledgehammer+</code>
  - Open goal <code>integrable (lebesgue_on {0..pi}) (\&lt;lambda&gt;x. f (t + x))</code>
- `013_polyhedron_formula/hyperplane_cell_relatively_open` (after sketch line 12)
  - Preceding Sketch command <code>using assms False unfolding hyperplane_cell_def</code>
  - Open goal <code>(\&lt;And&gt;E H. \&lt;lbrakk&gt;\&lt;forall&gt;e\&lt;in&gt;E. affine e; finite H; \&lt;forall&gt;h\&lt;in&gt;H. open h; C = \&lt;Inter&gt; E \&lt;inter&gt; \&lt;Inter&gt; H\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` (after sketch line 19)
  - Preceding Sketch command <code>using colin notEqual unfolding u_def v_def sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;t. \&lt;lbrakk&gt;abscissa X = abscissa A + t * (abscissa B - abscissa A); ordinate X = ordinate A + t * (ordinate B - ordinate A)\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` (after sketch line 28)
  - Preceding Sketch command <code>using p_ne m_def L_def sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;u. \&lt;lbrakk&gt;p = L ^ m * u; poly u a \&lt;noteq&gt; 0\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` (after sketch line 23)
  - Preceding Sketch command <code>then have "(\&lt;lambda&gt;x. inverse c *\&lt;^sub&gt;R (c *\&lt;^sub&gt;R f x)) integrable_on S"</code>
  - Open goal <code>(\&lt;lambda&gt;x. c *\&lt;^sub&gt;R f x /\&lt;^sub&gt;R c) integrable_on S</code>
- `076_fourier_series/integral_tweak_ends` (after sketch line 16)
  - Preceding Sketch command <code>unfolding f_def sledgehammer</code>
  - Open goal <code>continuous_on {a..b} (\&lt;lambda&gt;x. d * max 0 (1 - (x - a) / delta))</code>
- `076_fourier_series/simple_Fourier_convergence_periodic` (after sketch line 16)
  - Preceding Sketch command <code>have kernel_identity:</code>
  - Open goal <code>\&lt;And&gt;N x. \&lt;lbrakk&gt;x \&lt;in&gt; {- pi..pi}; x \&lt;noteq&gt; 0\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; 1 + 2 * (\&lt;Sum&gt;k = 1..N. cos (real k * x)) = sin ((real N + 1 / 2) * x) / sin (x / 2)</code>
- `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` (after sketch line 17)
  - Preceding Sketch command <code>using ypos</code>
  - Open goal <code>(norm (x - (inner x y / (norm y)\&lt;^sup&gt;2) *\&lt;^sub&gt;R y))\&lt;^sup&gt;2 = (norm x)\&lt;^sup&gt;2 - (inner x y)\&lt;^sup&gt;2 / (norm y)\&lt;^sup&gt;2</code>
- `076_fourier_series/Riemann_localization` (after sketch line 20)
  - Preceding Sketch command <code>unfolding V_def using H_int H_zero delta sledgehammer</code>
  - Open goal <code>(\&lt;lambda&gt;u. if u = 0 then 0 else H u / sin (u / 2)) absolutely_integrable_on {- pi..pi}</code>
- `013_polyhedron_formula/finite_hyperplane_cells` (after sketch line 1)
  - Preceding Sketch command <code>sledgehammer</code>
  - Open goal <code>finite A \&lt;Longrightarrow&gt; finite {C. hyperplane_cell A C}</code>
- `098_bertrand_s_postulate/fact_psi_bound_even` (after sketch line 7)
  - Preceding Sketch command <code>have fact_identity:</code>
  - Open goal <code>\&lt;And&gt;m. (\&lt;Sum&gt;d = 1..m. psi (m div d)) = ln (fact m)</code>
- `076_fourier_series/Fourier_series_l2_summable` (after sketch line 13)
  - Preceding Sketch command <code>using os w f</code>
  - Open goal <code>bdd_above (range (\&lt;lambda&gt;n. \&lt;Sum&gt;i\&lt;in&gt;I \&lt;inter&gt; {..n}. (norm (orthonormal_coeff S w f i))\&lt;^sup&gt;2))</code>
- `076_fourier_series/Fejer_kernel_pos_le` (after sketch line 3)
  - Preceding Sketch command <code>unfolding Fejer_kernel_def</code>
  - Open goal <code>0 \&lt;le&gt; (if n = 0 then 0 else (\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n)</code>
- `076_fourier_series/Riemann_lebesgue_sin` (after sketch line 10)
  - Preceding Sketch command <code>using assms unfolding g_def</code>
  - Open goal <code>integrable lborel (\&lt;lambda&gt;x. if x \&lt;in&gt; {- pi..pi} then f x else 0)</code>
- `013_polyhedron_formula/Euler_relation` (after sketch line 21)
  - Preceding Sketch command <code>using assms sledgehammer</code>
  - Open goal <code>{f. f face_of p \&lt;and&gt; aff_dim f = 3} = {p}</code>
- `076_fourier_series/Fourier_Dini_test` (after sketch line 8)
  - Preceding Sketch command <code>using f periodic</code>
  - Open goal <code>\&lt;And&gt;a b. (\&lt;lambda&gt;x. f (t + x)) absolutely_integrable_on {a..b}</code>
- `036_brouwer_fixed_point_theorem/brouwer_cube` (after sketch line 12)
  - Preceding Sketch command <code>using compact convex nonempty assms</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;cbox 0 One. f x = x</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_Compl` (after sketch line 3)
  - Preceding Sketch command <code>using assms unfolding hyperplane_cellcomplex_def</code>
  - Open goal <code>\&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell A C) \&lt;and&gt; - S = \&lt;Union&gt; \&lt;T&gt;</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_Inter` (after sketch line 8)
  - Preceding Sketch command <code>unfolding hyperplane_cellcomplex_def</code>
  - Open goal <code>\&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell A C) \&lt;and&gt; \&lt;Inter&gt; \&lt;C&gt; = \&lt;Union&gt; \&lt;T&gt;</code>
- `094_the_law_of_cosines/sine_law_triangle` (after sketch line 19)
  - Preceding Sketch command <code>using False u_def w_def sledgehammer</code>
  - Open goal <code>(norm u)\&lt;^sup&gt;2 * (sin (angle a b c) * norm w)\&lt;^sup&gt;2 = (norm u)\&lt;^sup&gt;2 * (norm w)\&lt;^sup&gt;2 - (u \&lt;bullet&gt; w)\&lt;^sup&gt;2</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` (after sketch line 3)
  - Preceding Sketch command <code>have no_rat_root: "\&lt;And&gt;q::rat. q^3 \&lt;noteq&gt; 2"</code>
  - Open goal <code>\&lt;And&gt;q. q ^ 3 \&lt;noteq&gt; 2</code>
- `076_fourier_series/orthonormal_optimal_partial_sum` (after sketch line 28)
  - Preceding Sketch command <code>unfolding p_def q_def</code>
  - Open goal <code>(l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. a i * w i x)))\&lt;^sup&gt;2 = (l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. orthonormal_coeff S w f i * w i x)))\&lt;^sup&gt;2 + (l2norm S (\&lt;lambda&gt;x. (\&lt;Sum&gt;i\&lt;in&gt;I. orthonormal_coeff S</code>
- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` (after sketch line 10)
  - Preceding Sketch command <code>unfolding Euler_characteristic_def hyperplane_cellcomplex_def disjnt_def</code>
  - Open goal <code>(\&lt;Sum&gt;C | hyperplane_cell A C \&lt;and&gt; C \&lt;subseteq&gt; S \&lt;union&gt; T. (- 1) ^ nat (aff_dim C)) = (\&lt;Sum&gt;C | hyperplane_cell A C \&lt;and&gt; C \&lt;subseteq&gt; S. (- 1) ^ nat (aff_dim C)) + (\&lt;Sum&gt;C | hyperplane_cell A C \&lt;and&gt; C \&lt;sub</code>
- `013_polyhedron_formula/Euler_characteristic` (after sketch line 10)
  - Preceding Sketch command <code>unfolding Euler_characteristic_def hyperplane_cell_def</code>
  - Open goal <code>(\&lt;Sum&gt;C | (\&lt;exists&gt;x. C = Collect (hyperplane_equiv A x)) \&lt;and&gt; C \&lt;subseteq&gt; S. (- 1) ^ nat (aff_dim C)) = (\&lt;Sum&gt;d = 0..DIM('n). (- 1) ^ d * int (card {C. (\&lt;exists&gt;x. C = Collect (hyperplane_equiv A x)) \&lt;and&gt; C \&lt;</code>
- `098_bertrand_s_postulate/psi_bounds_ln_fact` (after sketch line 36)
  - Preceding Sketch command <code>have fact_sum:</code>
  - Open goal <code>ln (fact n) - 2 * ln (fact (n div 2)) = (\&lt;Sum&gt;p | p \&lt;in&gt; {..n} \&lt;and&gt; prime p. \&lt;Sum&gt;k | k \&lt;in&gt; {1..n} \&lt;and&gt; p ^ k \&lt;le&gt; n. (real (n div p ^ k) - 2 * real (n div 2 div p ^ k)) * ln (real p))</code>
- `076_fourier_series/Fourier_coefficient_add` (after sketch line 8)
  - Preceding Sketch command <code>unfolding Fourier_coefficient_def</code>
  - Open goal <code>orthonormal_coeff {- pi..pi} trigonometric_set (\&lt;lambda&gt;x. f x + g x) i = orthonormal_coeff {- pi..pi} trigonometric_set f i + orthonormal_coeff {- pi..pi} trigonometric_set g i</code>
- `076_fourier_series/Fourier_sum_limit_pair` (after sketch line 12)
  - Preceding Sketch command <code>have trig_bounded:</code>
  - Open goal <code>\&lt;exists&gt;C\&lt;ge&gt;0. \&lt;forall&gt;k. norm (trigonometric_set k t) \&lt;le&gt; C</code>
- `076_fourier_series/Fourier_sum_offset_unpaired` (after sketch line 17)
  - Preceding Sketch command <code>using that</code>
  - Open goal <code>integral {- pi + s..pi + s} h = integral {- pi..pi} h</code>
- `005_the_prime_number_theorem/prime_number_theorem'''` (after sketch line 6)
  - Preceding Sketch command <code>unfolding P_def</code>
  - Open goal <code>((\&lt;lambda&gt;x. real (card {p. prime p \&lt;and&gt; real p \&lt;le&gt; x}) / (x / ln x)) \&lt;longlongrightarrow&gt; 1) at_top</code>
- `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` (after sketch line 8)
  - Preceding Sketch command <code>using assms sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;b H. \&lt;lbrakk&gt;b \&lt;in&gt; S; continuous_on ({0..1} \&lt;times&gt; S) H; H ` ({0..1} \&lt;times&gt; S) \&lt;subseteq&gt; S; \&lt;And&gt;x. x \&lt;in&gt; S \&lt;Longrightarrow&gt; H (0, x) = x; \&lt;And&gt;x. x \&lt;in&gt; S \&lt;Longrightarrow&gt; H (1, x) = b\&lt;rbrakk&gt; \&lt;</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` (after sketch line 33)
  - Preceding Sketch command <code>using eqDist0 unfolding r2_def sledgehammer</code>
  - Open goal <code>(abscissa X - abscissa A)\&lt;^sup&gt;2 + (ordinate X - ordinate A)\&lt;^sup&gt;2 = (abscissa B - abscissa C)\&lt;^sup&gt;2 + (ordinate B - ordinate C)\&lt;^sup&gt;2</code>
- `036_brouwer_fixed_point_theorem/brouwer` (after sketch line 1)
  - Preceding Sketch command <code>proof -</code>
  - Open goal <code>\&lt;And&gt;T h. \&lt;lbrakk&gt;finite T; affine_independent T; T \&lt;noteq&gt; {}; continuous_on (convex hull T) h; h \&lt;in&gt; convex hull T \&lt;rightarrow&gt; convex hull T\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; \&lt;exists&gt;x\&lt;in&gt;convex hull T. h x = x</code>
- `076_fourier_series/Dirichlet_kernel_continuous` (after sketch line 7)
  - Preceding Sketch command <code>then show ?thesis</code>
  - Open goal <code>Dirichlet_kernel n x = 1 + 2 * (\&lt;Sum&gt;k = 1..n. cos (real k * x))</code>
- `098_bertrand_s_postulate/psi_ubound_log` (after sketch line 10)
  - Preceding Sketch command <code>using binom_rec sledgehammer</code>
  - Open goal <code>\&lt;And&gt;m. real (2 * (m + 1) choose m + 1) / 4 ^ (m + 1) \&lt;le&gt; real (2 * m choose m) / 4 ^ m</code>
- `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` (after sketch line 7)
  - Preceding Sketch command <code>using f periodic</code>
  - Open goal <code>\&lt;And&gt;r. integrable (lebesgue_on {0..pi}) (\&lt;lambda&gt;x. (1 / 2 + (\&lt;Sum&gt;j = 1..r. cos (real j * x))) * (f (t + x) + f (t - x)))</code>
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` (after sketch line 20)
  - Preceding Sketch command <code>unfolding standard_liouville_def</code>
  - Open goal <code>(\&lt;And&gt;a. \&lt;lbrakk&gt;a = 0 \&lt;or&gt; a = 1 / 10; (\&lt;Sum&gt;k. real_of_int 1 / real_of_int 10 ^ fact (Suc k)) = a + (\&lt;Sum&gt;k = 1..m. 1 / 10 ^ fact k) + (\&lt;Sum&gt;j. 1 / 10 ^ fact (m + 1 + j))\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Long</code>
- `009_the_area_of_a_circle/circle_area` (after sketch line 19)
  - Preceding Sketch command <code>have translation: "content ((\&lt;lambda&gt;x. c + x) ` ?S) = content ?S"</code>
  - Open goal <code>content ((+) c ` (*\&lt;^sub&gt;R) r ` ball 0 1) = content ((*\&lt;^sub&gt;R) r ` ball 0 1)</code>
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` (after sketch line 15)
  - Preceding Sketch command <code>using f periodic shifted_integrable sledgehammer</code>
  - Open goal <code>LINT x|lebesgue_on {- pi..pi}. (if x = 0 then real n + 1 / 2 else sin ((real n + 1 / 2) * x) / (2 * sin (x / 2))) * f (x + t) = pi * (\&lt;Sum&gt;k\&lt;le&gt;2 * n. orthonormal_coeff {- pi..pi} (\&lt;lambda&gt;n. if n = 0 then \&lt;lambda&gt;x.</code>
- `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` (after sketch line 4)
  - Preceding Sketch command <code>obtain C :: real where C_nonneg: "0 \&lt;le&gt; C"</code>
  - Open goal <code>(\&lt;And&gt;C. \&lt;lbrakk&gt;0 \&lt;le&gt; C; \&lt;And&gt;x. x \&lt;in&gt; {- pi..pi} \&lt;Longrightarrow&gt; norm (Dirichlet_kernel n x) \&lt;le&gt; C\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `098_bertrand_s_postulate/fact_psi_bound_odd` (after sketch line 15)
  - Preceding Sketch command <code>using n_le psi_zero</code>
  - Open goal <code>ln (fact n) = (\&lt;Sum&gt;d = 1..M. psi (n div d))</code>
- `076_fourier_series/Fourier_sum_limit_sine_part` (after sketch line 10)
  - Preceding Sketch command <code>have basis_bounded:</code>
  - Open goal <code>\&lt;exists&gt;B. \&lt;forall&gt;k. \&lt;bar&gt;trigonometric_set k t\&lt;bar&gt; \&lt;le&gt; B</code>
- `076_fourier_series/Fejer_kernel_continuous_strong` (after sketch line 35)
  - Preceding Sketch command <code>unfolding Fejer_kernel_def sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;c N. (\&lt;And&gt;x. (if n = 0 then 0 else (\&lt;Sum&gt;r&lt;n. Dirichlet_kernel r x) / real n) = (if x = 0 then c * N\&lt;^sup&gt;2 else c * (sin (N * x / 2) / sin (x / 2))\&lt;^sup&gt;2)) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `013_polyhedron_formula/hyperplane_cell_singleton_cases` (after sketch line 3)
  - Preceding Sketch command <code>using assms unfolding hyperplane_cell_def</code>
  - Open goal <code>C = {x. a \&lt;bullet&gt; x = b} \&lt;or&gt; C = {x. a \&lt;bullet&gt; x &lt; b} \&lt;or&gt; C = {x. b &lt; a \&lt;bullet&gt; x}</code>
- `076_fourier_series/Riemann_lebesgue_cos` (after sketch line 32)
  - Preceding Sketch command <code>using assms e_pos sledgehammer</code>
  - Open goal <code>\&lt;lbrakk&gt;\&lt;And&gt;js. \&lt;lbrakk&gt;\&lt;forall&gt;x\&lt;in&gt;set js. - pi \&lt;le&gt; fst (snd x) \&lt;and&gt; fst (snd x) \&lt;le&gt; snd (snd x) \&lt;and&gt; snd (snd x) \&lt;le&gt; pi; integrable (lebesgue_on {- pi..pi}) (\&lt;lambda&gt;x. \&lt;Sum&gt;xa\&lt;leftarrow&gt;js. fst xa </code>
- `013_polyhedron_formula/hyperplane_cellcomplex_Int` (after sketch line 1)
  - Preceding Sketch command <code>unfolding hyperplane_cellcomplex_def</code>
  - Open goal <code>\&lt;lbrakk&gt;\&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell A C) \&lt;and&gt; S = \&lt;Union&gt; \&lt;T&gt;; \&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell A C) \&lt;and&gt; T = \&lt;Union&gt; \&lt;T&gt;\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; \&lt;exists&gt;\&lt;T&gt;. (\</code>
- `076_fourier_series/Fourier_sum_offset` (after sketch line 9)
  - Preceding Sketch command <code>using that sledgehammer</code>
  - Open goal <code>integral {a - pi..a + pi} h = integral {- pi..pi} h</code>
- `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` (after sketch line 12)
  - Preceding Sketch command <code>using cont compact</code>
  - Open goal <code>(\&lt;And&gt;C. \&lt;lbrakk&gt;0 \&lt;le&gt; C; \&lt;And&gt;x. x \&lt;in&gt; {- pi..pi} \&lt;Longrightarrow&gt; \&lt;bar&gt;Fejer_kernel n x\&lt;bar&gt; \&lt;le&gt; C\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/orthonormal_system_trigonometric_set` (after sketch line 22)
  - Preceding Sketch command <code>using that sledgehammer</code>
  - Open goal <code>integral {- pi..pi} (\&lt;lambda&gt;x. cos (real n * x)) = 0</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_Union` (after sketch line 1)
  - Preceding Sketch command <code>using assms unfolding hyperplane_cellcomplex_def</code>
  - Open goal <code>\&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell A C) \&lt;and&gt; \&lt;Union&gt; \&lt;C&gt; = \&lt;Union&gt; \&lt;T&gt;</code>
- `089_the_factor_and_remainder_theorems/order_mult` (after sketch line 8)
  - Preceding Sketch command <code>using p_ne sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;r. \&lt;lbrakk&gt;p = [:- a, 1:] ^ order a p * r; poly r a \&lt;noteq&gt; 0\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/square_integrable_approximate_continuous_ends` (after sketch line 4)
  - Preceding Sketch command <code>using f assms sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;h. \&lt;lbrakk&gt;continuous_on {a..b} h; l2norm {a..b} (\&lt;lambda&gt;x. f x - h x) &lt; e / 2\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `003_the_denumerability_of_the_rational_numbers/rat_denum` (after sketch line 35)
  - Preceding Sketch command <code>obtain z :: int and d :: nat where</code>
  - Open goal <code>(\&lt;And&gt;d z. \&lt;lbrakk&gt;0 &lt; d; q = rat_of_int z / rat_of_nat d\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `098_bertrand_s_postulate/psi_theta` (after sketch line 24)
  - Preceding Sketch command <code>unfolding P_def a_def</code>
  - Open goal <code>\&lt;And&gt;p. p \&lt;in&gt; {p. prime p \&lt;and&gt; p \&lt;le&gt; n} \&lt;Longrightarrow&gt; 1 \&lt;le&gt; Max {k. p ^ k \&lt;le&gt; n} \&lt;and&gt; p ^ Max {k. p ^ k \&lt;le&gt; n} \&lt;le&gt; n \&lt;and&gt; (\&lt;forall&gt;k. p ^ k \&lt;le&gt; n \&lt;longrightarrow&gt; k \&lt;le&gt; Max {k. p ^ k \&lt;le&gt; n}</code>
- `077_sum_of_kth_powers/diff_bernpoly` (after sketch line 9)
  - Preceding Sketch command <code>have shift:</code>
  - Open goal <code>bernpoly (Suc m) (x + 1) = (\&lt;Sum&gt;k\&lt;le&gt;Suc m. real (Suc m choose k) * bernpoly k x)</code>
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` (after sketch line 6)
  - Preceding Sketch command <code>using \&lt;open&gt;algebraic x\&lt;close&gt; sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;f. \&lt;lbrakk&gt;f \&lt;noteq&gt; 0; poly (map_poly real_of_int f) x = 0; irreducible (map_poly rat_of_int f)\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `005_the_prime_number_theorem/sum_goestozero_lemma` (after sketch line 14)
  - Preceding Sketch command <code>using le that sledgehammer</code>
  - Open goal <code>a m + ln (real m) \&lt;le&gt; a n + ln (real n)</code>
- `076_fourier_series/Fourier_series_l2` (after sketch line 10)
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>\&lt;And&gt;e. 0 &lt; e \&lt;Longrightarrow&gt; \&lt;exists&gt;N g. g \&lt;in&gt; span (trigonometric_set ` {..N}) \&lt;and&gt; l2norm {- pi..pi} (\&lt;lambda&gt;x. f x - g x) &lt; e</code>
- `076_fourier_series/Riemann_localization_integral_range_half` (after sketch line 12)
  - Preceding Sketch command <code>using g_integrable sledgehammer</code>
  - Open goal <code>\&lt;And&gt;n. (\&lt;lambda&gt;x. Dirichlet_kernel n x * g x) absolutely_integrable_on {0..pi}</code>
- `089_the_factor_and_remainder_theorems/pderiv_mult` (after sketch line 1)
  - Preceding Sketch command <code>proof -</code>
  - Open goal <code>pderiv (monom a i * monom b j) = monom a i * pderiv (monom b j) + monom b j * pderiv (monom a i)</code>
- `076_fourier_series/Fourier_Fejer_Cesaro_summable` (after sketch line 13)
  - Preceding Sketch command <code>using f periodic unfolding D_def</code>
  - Open goal <code>(\&lt;Sum&gt;k\&lt;le&gt;2 * m. Fourier_coefficient f k * trigonometric_set k t) = integral {- pi..pi} (\&lt;lambda&gt;u. f (t - u) * (1 + 2 * (\&lt;Sum&gt;j = 1..m. cos (real j * u)))) / (2 * pi)</code>
- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` (after sketch line 16)
  - Preceding Sketch command <code>using I e sledgehammer</code>
  - Open goal <code>\&lt;lbrakk&gt;\&lt;And&gt;\&lt;gamma&gt;. \&lt;lbrakk&gt;gauge \&lt;gamma&gt;; \&lt;And&gt;D. \&lt;lbrakk&gt;D tagged_division_of cbox a b; \&lt;gamma&gt; fine D\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; norm ((\&lt;Sum&gt;x\&lt;in&gt;D. content (snd x) *\&lt;^sub&gt;R f (fst x)) - I) &lt; e / 2\&lt;rbrak</code>
- `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous` (after sketch line 27)
  - Preceding Sketch command <code>using assms compact_I ratio_pos</code>
  - Open goal <code>(\&lt;And&gt;d. \&lt;lbrakk&gt;0 &lt; d; \&lt;And&gt;x y. \&lt;lbrakk&gt;x \&lt;in&gt; cbox a b; y \&lt;in&gt; cbox a b; dist x y &lt; d\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; norm (f x - f y) &lt; e / (1 + content (cbox a b))\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarro</code>
- `098_bertrand_s_postulate/psi_residues_compare` (after sketch line 1)
  - Preceding Sketch command <code>unfolding psi_odd_def psi_even_def</code>
  - Open goal <code>sum mangoldt_odd {1..n} \&lt;le&gt; sum mangoldt_even {1..n}</code>
- `076_fourier_series/Fourier_coefficient_const` (after sketch line 4)
  - Preceding Sketch command <code>unfolding Fourier_coefficient_def</code>
  - Open goal <code>orthonormal_coeff {- pi..pi} trigonometric_set (\&lt;lambda&gt;x. c) i = (if i = 0 then c * sqrt (2 * pi) else 0)</code>
- `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` (after sketch line 26)
  - Preceding Sketch command <code>then show ?thesis using distinct sledgehammer</code>
  - Open goal <code>angle c a b + angle a b c + angle b c a = pi</code>
- `005_the_prime_number_theorem/sum_goestozero_theorem` (after sketch line 41)
  - Preceding Sketch command <code>using m_ratio dpos</code>
  - Open goal <code>(\&lt;lambda&gt;n. (real (m n) - real n + 1) / real (m n)) \&lt;longlonglongrightarrow&gt; 1 - exp (- d)</code>
- `076_fourier_series/Fourier_sum_0_integral` (after sketch line 37)
  - Preceding Sketch command <code>using odd_term</code>
  - Open goal <code>(\&lt;Sum&gt;k\&lt;le&gt;n. Fourier_coefficient f k * trigonometric_set k 0) = Fourier_coefficient f 0 * trigonometric_set 0 0 + (\&lt;Sum&gt;k | k \&lt;in&gt; {..n} \&lt;and&gt; even k \&lt;and&gt; k \&lt;noteq&gt; 0. Fourier_coefficient f k * trigonometric_set</code>
- `076_fourier_series/Weierstrass_l2_trigonometric_set` (after sketch line 12)
  - Preceding Sketch command <code>using f assms(2)</code>
  - Open goal <code>(\&lt;And&gt;g. \&lt;lbrakk&gt;continuous_on {- pi..pi} g; g (- pi) = 0; g pi = 0; g square_integrable {- pi..pi}; l2norm {- pi..pi} (\&lt;lambda&gt;x. f x - g x) &lt; e / 2\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `040_minkowski_s_fundamental_theorem/minkowski` (after sketch line 17)
  - Preceding Sketch command <code>using measure_B unfolding C_def sledgehammer</code>
  - Open goal <code>1 &lt; emeasure lebesgue ((*\&lt;^sub&gt;R) (1 / 2) ` B)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/upmost_radical_sqrt2` (after sketch line 6)
  - Preceding Sketch command <code>have size_lt: "\&lt;And&gt;s r. r \&lt;in&gt; radicals s \&lt;Longrightarrow&gt; size r &lt; size s"</code>
  - Open goal <code>\&lt;And&gt;s r. r \&lt;in&gt; radicals s \&lt;Longrightarrow&gt; size r &lt; size s</code>
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel` (after sketch line 2)
  - Preceding Sketch command <code>have kernel_sum:</code>
  - Open goal <code>\&lt;And&gt;x. Dirichlet_kernel n x = 1 / 2 + (\&lt;Sum&gt;j = 1..n. cos (real j * x))</code>
- `040_minkowski_s_fundamental_theorem/blichfeldt` (after sketch line 50)
  - Preceding Sketch command <code>unfolding U_def sledgehammer</code>
  - Open goal <code>emeasure lebesgue {u. \&lt;forall&gt;i. 0 \&lt;le&gt; u $ i \&lt;and&gt; u $ i &lt; 1} = 1</code>
- `070_the_perfect_number_theorem/Euclid_book9_prop36` (after sketch line 30)
  - Preceding Sketch command <code>using divisors_power divisors_q coprime N_def D_def A_def B_def</code>
  - Open goal <code>D = A \&lt;union&gt; B</code>
- `076_fourier_series/Fourier_series_l2_summable_strong` (after sketch line 17)
  - Preceding Sketch command <code>using a_def sledgehammer</code>
  - Open goal <code>incseq a</code>
- `088_derangements_formula/count_derangements` (after sketch line 7)
  - Preceding Sketch command <code>using that sledgehammer</code>
  - Open goal <code>card {p \&lt;in&gt; {p. p permutes {..&lt;n}}. \&lt;forall&gt;i\&lt;in&gt;S. p i = i} = fact (n - card S)</code>
- `098_bertrand_s_postulate/psi_double_lemma` (after sketch line 13)
  - Preceding Sketch command <code>have psi_upper: "\&lt;And&gt;t::nat. psi t \&lt;le&gt; 2 * real t * ln 2"</code>
  - Open goal <code>\&lt;And&gt;t. psi t \&lt;le&gt; 2 * real t * ln 2</code>
- `076_fourier_series/Dirichlet_kernel_continuous_strong` (after sketch line 5)
  - Preceding Sketch command <code>show ?thesis</code>
  - Open goal <code>continuous_on {- (2 * pi)&lt;..&lt;2 * pi} (Dirichlet_kernel n)</code>
- `098_bertrand_s_postulate/psi_pos` (after sketch line 1)
  - Preceding Sketch command <code>sledgehammer</code>
  - Open goal <code>0 \&lt;le&gt; psi n</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` (after sketch line 34)
  - Preceding Sketch command <code>using isIntersec sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;t s. \&lt;lbrakk&gt;abscissa X = abscissa A + t * (abscissa B - abscissa A); ordinate X = ordinate A + t * (ordinate B - ordinate A); abscissa X = abscissa C + s * (abscissa D - abscissa C); ordinate X = ordinate C + s </code>
- `100_descartes_rule_of_signs/odd_coeff_sign_changes_imp_pos_roots` (after sketch line 8)
  - Preceding Sketch command <code>using assms(1) unfolding cs_def k_def sledgehammer</code>
  - Open goal <code>hd (filter (\&lt;lambda&gt;a. a \&lt;noteq&gt; 0) (coeffs p)) = coeff p (LEAST i. coeff p i \&lt;noteq&gt; 0)</code>
- `076_fourier_series/Fejer_kernel_continuous` (after sketch line 2)
  - Preceding Sketch command <code>obtain N :: nat and c :: "nat \&lt;Rightarrow&gt; real" where repr:</code>
  - Open goal <code>(\&lt;And&gt;c N. (\&lt;And&gt;x. Fejer_kernel n x = (\&lt;Sum&gt;k&lt;N. c k * cos (real k * x))) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `076_fourier_series/integrable_sin_cx` (after sketch line 9)
  - Preceding Sketch command <code>have measure_interval:</code>
  - Open goal <code>emeasure (lebesgue_on {- pi..pi}) UNIV = ennreal (2 * pi)</code>
- `076_fourier_series/Riemann_localization_integral_range` (after sketch line 27)
  - Preceding Sketch command <code>unfolding E_def</code>
  - Open goal <code>(LINT x|lebesgue_on {- pi..pi}. Dirichlet_kernel n x * f x) - (LINT x|lebesgue_on {- d..d}. Dirichlet_kernel n x * f x) = LINT x|lebesgue_on ({- pi..pi} - {- d&lt;..&lt;d}). Dirichlet_kernel n x * f x</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_diff` (after sketch line 11)
  - Preceding Sketch command <code>using S T sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;C D. \&lt;lbrakk&gt;S = \&lt;Union&gt; C; T = \&lt;Union&gt; D; \&lt;forall&gt;c\&lt;in&gt;C. \&lt;forall&gt;d\&lt;in&gt;D. c = d \&lt;or&gt; c \&lt;inter&gt; d = {}; \&lt;forall&gt;E\&lt;subseteq&gt;C. hyperplane_cellcomplex A (\&lt;Union&gt; E)\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;L</code>
- `011_the_infinitude_of_primes/coprime_bezout_strong` (after sketch line 12)
  - Preceding Sketch command <code>using assms(1) sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;s t. int a * s + int b * t = 1 \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `098_bertrand_s_postulate/theta_double_lemma` (after sketch line 10)
  - Preceding Sketch command <code>using m_bound sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;p. \&lt;lbrakk&gt;prime p; m &lt; p; p &lt; 2 * m\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `098_bertrand_s_postulate/ln_fact_diff_bounds` (after sketch line 18)
  - Preceding Sketch command <code>using central_max row_sum sledgehammer</code>
  - Open goal <code>4 ^ m \&lt;le&gt; (2 * m + 1) * (2 * m choose m)</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_mono` (after sketch line 3)
  - Preceding Sketch command <code>using assms unfolding hyperplane_cellcomplex_def</code>
  - Open goal <code>\&lt;exists&gt;\&lt;T&gt;. (\&lt;forall&gt;C\&lt;in&gt;\&lt;T&gt;. hyperplane_cell B C) \&lt;and&gt; S = \&lt;Union&gt; \&lt;T&gt;</code>
- `095_ptolemy_s_theorem/ptolemy` (after sketch line 46)
  - Preceding Sketch command <code>using P Q rpos sledgehammer</code>
  - Open goal <code>(dist P Q)\&lt;^sup&gt;2 = (2 * radius * sin ((radiant_of (Q - center) - radiant_of (P - center)) / 2))\&lt;^sup&gt;2</code>
- `036_brouwer_fixed_point_theorem/homotopic_into_retract` (after sketch line 41)
  - Preceding Sketch command <code>using K_cont K_image K_start K_end</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) S T f g</code>
- `098_bertrand_s_postulate/fact_psi_bound_2_3` (after sketch line 12)
  - Preceding Sketch command <code>unfolding L_def sledgehammer</code>
  - Open goal <code>ln (fact k) = (\&lt;Sum&gt;m = 1..k. (psi m - psi (m - 1)) * real (k div m))</code>
- `089_the_factor_and_remainder_theorems/poly_IVT_neg` (after sketch line 10)
  - Preceding Sketch command <code>using cont ab pa pb sledgehammer</code>
  - Open goal <code>\&lt;exists&gt;x\&lt;in&gt;{a..b}. poly p x = 0</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` (after sketch line 36)
  - Preceding Sketch command <code>unfolding p_def q_def t_def D_def sledgehammer</code>
  - Open goal <code>u * (x - (a + (c - f + (u\&lt;^sup&gt;2 + v\&lt;^sup&gt;2)) / (2 * (u\&lt;^sup&gt;2 + v\&lt;^sup&gt;2)) * u)) + v * (y - (b + (c - f + (u\&lt;^sup&gt;2 + v\&lt;^sup&gt;2)) / (2 * (u\&lt;^sup&gt;2 + v\&lt;^sup&gt;2)) * v)) = 0</code>
- `011_the_infinitude_of_primes/chinese_remainder` (after sketch line 5)
  - Preceding Sketch command <code>using cop_int sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;r s. r * int a + s * int b = 1 \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>
- `077_sum_of_kth_powers/sum_binomial_times_bernoulli` (after sketch line 10)
  - Preceding Sketch command <code>using False sledgehammer</code>
  - Open goal <code>real (Suc n) * bernoulli n = - (\&lt;Sum&gt;k&lt;n. real (Suc n choose k) * bernoulli k)</code>
- `098_bertrand_s_postulate/fact_expand_psi` (after sketch line 20)
  - Preceding Sketch command <code>unfolding L_def</code>
  - Open goal <code>0 &lt; j \&lt;Longrightarrow&gt; ln (real j) = (\&lt;Sum&gt;k | k \&lt;in&gt; {1..j} \&lt;and&gt; k dvd j. psi k - psi (k - 1))</code>
- `098_bertrand_s_postulate/bertrand` (after sketch line 3)
  - Preceding Sketch command <code>have sylvester:</code>
  - Open goal <code>\&lt;And&gt;k m. \&lt;lbrakk&gt;0 &lt; k; k \&lt;le&gt; m\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; \&lt;exists&gt;p. prime p \&lt;and&gt; k &lt; p \&lt;and&gt; p dvd \&lt;Prod&gt; {m&lt;..m + k}</code>
- `013_polyhedron_formula/Euler_characteristic_cell` (after sketch line 4)
  - Preceding Sketch command <code>show ?thesis using h</code>
  - Open goal <code>Euler_characteristic A C = (- 1) ^ nat (aff_dim C)</code>
- `100_descartes_rule_of_signs/arthan` (after sketch line 10)
  - Preceding Sketch command <code>using assms sledgehammer</code>
  - Open goal <code>filter (\&lt;lambda&gt;x. x \&lt;noteq&gt; 0) (psums xs) \&lt;noteq&gt; []</code>
- `076_fourier_series/Riemann_lebesgue_square_integrable` (after sketch line 9)
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>\&lt;exists&gt;B. \&lt;forall&gt;N. (\&lt;Sum&gt;i&lt;N. (norm (orthonormal_coeff S w f i))\&lt;^sup&gt;2) \&lt;le&gt; B</code>
- `013_polyhedron_formula/hyperplane_cell_relative_interior` (after sketch line 10)
  - Preceding Sketch command <code>unfolding hyperplane_cell_def</code>
  - Open goal <code>openin (top_of_set (affine hull C)) C</code>
- `076_fourier_series/Riemann_localization_integral` (after sketch line 28)
  - Preceding Sketch command <code>using h_int sin_bound sin_e_pos unfolding q_def</code>
  - Open goal <code>(\&lt;lambda&gt;x. if x \&lt;in&gt; {- pi..pi} \&lt;and&gt; e \&lt;le&gt; \&lt;bar&gt;x\&lt;bar&gt; then h x / sin (x / 2) else 0) absolutely_integrable_on UNIV</code>
- `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` (after sketch line 17)
  - Preceding Sketch command <code>using assms</code>
  - Open goal <code>(\&lt;And&gt;C. \&lt;lbrakk&gt;finite C; {} \&lt;notin&gt; C; \&lt;And&gt;K. K \&lt;in&gt; \&lt;S&gt; \&lt;Longrightarrow&gt; K = \&lt;Union&gt; {c \&lt;in&gt; C. c \&lt;subseteq&gt; K}; \&lt;And&gt;c K. \&lt;lbrakk&gt;c \&lt;in&gt; C; K \&lt;in&gt; \&lt;S&gt;\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; c \&lt;subseteq&gt; K \&lt;or&gt; </code>
- `036_brouwer_fixed_point_theorem/frontier_subset_retraction` (after sketch line 42)
  - Preceding Sketch command <code>using cont_g nonzero sledgehammer</code>
  - Open goal <code>continuous_on (cball x R) (\&lt;lambda&gt;y. x - (R / norm ((if y \&lt;in&gt; closure S then f y else y) - x)) *\&lt;^sub&gt;R ((if y \&lt;in&gt; closure S then f y else y) - x))</code>
- `007_law_of_quadratic_reciprocity/Quadratic_Reciprocity_int` (after sketch line 20)
  - Preceding Sketch command <code>unfolding A_def n_def sledgehammer</code>
  - Open goal <code>Legendre p q = (- 1) ^ nat (\&lt;Sum&gt;i = 1..(p - 1) div 2. q * i div p)</code>
- `036_brouwer_fixed_point_theorem/contractible_sphere` (after sketch line 16)
  - Preceding Sketch command <code>using h r sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;c H. \&lt;lbrakk&gt;c \&lt;in&gt; sphere a r; continuous_on (sphere a r \&lt;times&gt; {0..1}) H; \&lt;And&gt;p t. \&lt;lbrakk&gt;p \&lt;in&gt; sphere a r; t \&lt;in&gt; {0..1}\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; H (p, t) \&lt;in&gt; sphere a r; \&lt;And&gt;p. p \&lt;in&gt; sphere </code>
- `034_divergence_of_the_harmonic_series/not_convergent_harm` (after sketch line 33)
  - Preceding Sketch command <code>unfolding harm_def sledgehammer</code>
  - Open goal <code>(\&lt;Sum&gt;k = 1..2 * n. inverse (real k)) - (\&lt;Sum&gt;k = 1..n. inverse (real k)) = (\&lt;Sum&gt;k = Suc n..2 * n. 1 / real k)</code>
- `076_fourier_series/Fourier_coefficient_diff` (after sketch line 2)
  - Preceding Sketch command <code>have kernel_integrable:</code>
  - Open goal <code>\&lt;And&gt;h K. \&lt;lbrakk&gt;h absolutely_integrable_on {- pi..pi}; continuous_on {- pi..pi} K\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; (\&lt;lambda&gt;x. h x * K x) integrable_on {- pi..pi}</code>
- `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges` (after sketch line 13)
  - Preceding Sketch command <code>unfolding P_def</code>
  - Open goal <code>(\&lt;Sum&gt;p\&lt;leftarrow&gt;primes_upto n. 1 / real p) = (\&lt;Sum&gt;p | prime p \&lt;and&gt; p \&lt;le&gt; n. 1 / real p)</code>
- `076_fourier_series/Riemann_lebesgue` (after sketch line 11)
  - Preceding Sketch command <code>using assms sledgehammer</code>
  - Open goal <code>(\&lt;And&gt;C. \&lt;lbrakk&gt;0 &lt; C; \&lt;forall&gt;p n. p absolutely_integrable_on {- pi..pi} \&lt;longrightarrow&gt; norm (Fourier_coefficient (\&lt;lambda&gt;x. f x - p x) n) \&lt;le&gt; C * integral {- pi..pi} (\&lt;lambda&gt;x. norm (f x - p x))\&lt;rbrakk&gt; \</code>
- `013_polyhedron_formula/Euler_poincare_special` (after sketch line 24)
  - Preceding Sketch command <code>using assms(1,2) p_nonempty aff_dim_p sledgehammer</code>
  - Open goal <code>(\&lt;Sum&gt;d = 0..DIM('n) - 1. (- 1) ^ d * int (card {f. f face_of p \&lt;and&gt; aff_dim f = int d})) = 1</code>
- `009_the_area_of_a_circle/sphere_volume` (after sketch line 18)
  - Preceding Sketch command <code>using gamma_half gamma_three_halves sledgehammer</code>
  - Open goal <code>Gamma (5 / 2) = 3 / 4 * sqrt pi</code>
- `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean` (after sketch line 16)
  - Preceding Sketch command <code>using assms(1) nonneg n_def n_pos sledgehammer</code>
  - Open goal <code>prod a X \&lt;le&gt; (sum a X / real n) ^ n</code>
- `076_fourier_series/Bessel_inequality` (after sketch line 16)
  - Preceding Sketch command <code>using assms g_si r_si sledgehammer</code>
  - Open goal <code>(l2norm S (\&lt;lambda&gt;x. f x - (\&lt;Sum&gt;i\&lt;in&gt;I. orthonormal_coeff S w f i * w i x)))\&lt;^sup&gt;2 = (l2norm S f)\&lt;^sup&gt;2 - (\&lt;Sum&gt;i\&lt;in&gt;I. (orthonormal_coeff S w f i)\&lt;^sup&gt;2)</code>
- `036_brouwer_fixed_point_theorem/connected_sphere_gen` (after sketch line 46)
  - Preceding Sketch command <code>using a_C dim_S dim_C</code>
  - Open goal <code>2 \&lt;le&gt; dim (span ((\&lt;lambda&gt;x. x - a) ` closure S))</code>
- `076_fourier_series/Fourier_offset_term` (after sketch line 7)
  - Preceding Sketch command <code>unfolding trigonometric_set_def</code>
  - Open goal <code>\&lt;And&gt;u. (if 2 * n + 2 = 0 then \&lt;lambda&gt;x. 1 / sqrt (2 * pi) else if odd (2 * n + 2) then \&lt;lambda&gt;x. sin (real (Suc ((2 * n + 2) div 2)) * x) / sqrt pi else (\&lt;lambda&gt;x. cos (real (2 * n + 2) / 2 * x) / sqrt pi)) (u - </code>
- `030_the_ballot_problem/all_countings` (after sketch line 7)
  - Preceding Sketch command <code>then show ?thesis</code>
  - Open goal <code>all_countings a b = a + b choose a</code>
- `077_sum_of_kth_powers/has_field_derivative_bernpoly` (after sketch line 16)
  - Preceding Sketch command <code>using exponent[OF that] sledgehammer</code>
  - Open goal <code>((\&lt;lambda&gt;y. of_nat (Suc n choose k) * of_rat (bernoulli k) * y ^ (Suc n - k)) has_field_derivative of_nat (Suc n choose k) * of_rat (bernoulli k) * of_nat (Suc n - k) * x ^ (n - k)) (at x)</code>
- `098_bertrand_s_postulate/sum_expand_lemma` (after sketch line 53)
  - Preceding Sketch command <code>using bounds sledgehammer</code>
  - Open goal <code>(\&lt;Sum&gt;d = 1..n. if d * k \&lt;le&gt; n then (- 1) ^ (d + 1) * mangoldt k else 0) = (\&lt;Sum&gt;d = 1..n div k. (- 1) ^ (d + 1)) * mangoldt k</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational` (after sketch line 1)
  - Preceding Sketch command <code>sledgehammer</code>
  - Open goal <code>radicals e = {} \&lt;Longrightarrow&gt; \&lt;lbrace&gt;e\&lt;rbrace&gt; \&lt;in&gt; \&lt;rat&gt;</code>


## Sketch refused by the safety guard · `sketch_error` (48)

proof contains admission or forbidden command: sorry

- `098_bertrand_s_postulate/psi_residues_compare_2`
- `070_the_perfect_number_theorem/perfect_number_theorem`
- `098_bertrand_s_postulate/psi_bounds_sustained_induct`
- `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple`
- `084_morley_s_theorem/Morley`
- `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull`
- `013_polyhedron_formula/Euler_polyhedral_cone`
- `092_pick_s_theorem/pick`
- `013_polyhedron_formula/hyperplane_cell_Int`
- `030_the_ballot_problem/valid_countings`
- `098_bertrand_s_postulate/psi_bounds_induct`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals`
- `076_fourier_series/Weierstrass_trig_polynomial`
- `013_polyhedron_formula/hyperplane_cell_Int_open_affine`
- `005_the_prime_number_theorem/mertens_summable`
- `030_the_ballot_problem/valid_countings_Suc_Suc`
- `088_derangements_formula/card_derangements`
- `013_polyhedron_formula/Euler_Poincare_lemma`
- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull`
- `098_bertrand_s_postulate/psi_sqrt`
- `076_fourier_series/Fejer_kernel`
- `098_bertrand_s_postulate/psi_split`
- `076_fourier_series/Hoelder_Fourier_convergence_periodic`
- `049_the_cayley-hamilton_theorem/Cayley_Hamilton`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational`
- `019_four_squares_theorem/sum_of_four_squares`
- `076_fourier_series/Lipschitz_Fourier_convergence_periodic`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part`
- `067_e_is_transcendental/e_transcendental_real`
- `098_bertrand_s_postulate/psi_ubound_3_2`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order`
- `013_polyhedron_formula/Euler_characterstic_invariant`
- `036_brouwer_fixed_point_theorem/rel_boundary_retract_of_punctured_affine_hull`
- `013_polyhedron_formula/Euler_Poincare_full`
- `100_descartes_rule_of_signs/descartes_sign_rule`
- `036_brouwer_fixed_point_theorem/path_connected_sphere_gen`
- `005_the_prime_number_theorem/Mertens_convergent`
- `098_bertrand_s_postulate/psi_mono`
- `013_polyhedron_formula/finite_hyperplane_cellcomplexes`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half`
- `076_fourier_series/bi_differentiable_Fourier_convergence_periodic`
- `030_the_ballot_problem/main_real`
- `076_fourier_series/Weierstrass_l2_trig_polynomial`
- `040_minkowski_s_fundamental_theorem/minkowski_compact`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube`
- `005_the_prime_number_theorem/analytic_newman_variant`
- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex`

proof contains admission or forbidden command: oops

- `098_bertrand_s_postulate/psi_bounds_sustained`


## Isabelle proof check (Isar command) · `sketch_step_failure` (20)

Failed to apply initial proof method

- `011_the_infinitude_of_primes/prime_factorization_nat` (sketch line 4)
  - Sketch <code>proof</code>

Failed to refine any pending goal

- `013_polyhedron_formula/finite_restrict_hyperplane_cells` (sketch line 7)
  - Sketch <code>show "finite {C. hyperplane_cell A C \&lt;and&gt; P C}"</code>
- `089_the_factor_and_remainder_theorems/pderiv_iszero` (sketch line 28)
  - Sketch <code>then show "\&lt;exists&gt;h. p = [:h:]"</code>
- `011_the_infinitude_of_primes/prime_power_mult_nat` (sketch line 12)
  - Sketch <code>then show "\&lt;exists&gt;i j. x = p ^ i \&lt;and&gt; y = p ^ j"</code>
- `089_the_factor_and_remainder_theorems/poly_MVT` (sketch line 11)
  - Sketch <code>then show "\&lt;exists&gt;x. a &lt; x \&lt;and&gt; x &lt; b \&lt;and&gt;</code>
- `089_the_factor_and_remainder_theorems/order` (sketch line 40)
  - Sketch <code>show "?q ^ order a p dvd p \&lt;and&gt; \&lt;not&gt; ?q ^ Suc (order a p) dvd p"</code>

Outer syntax error (line 15): proposition expected,

- `083_the_friendship_theorem/even_card_set` (sketch line 14)
  - Sketch <code>assume fin: "finite C"</code>

Outer syntax error (line 5): proposition expected,

- `036_brouwer_fixed_point_theorem/retract_of_simply_connected` (sketch line 2)
  - Sketch <code>obtain r where</code>

Type unification failed: Clash of types "_ set" and "_ measure"

- `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` (sketch line 14)
  - Sketch <code>have coeff:</code>

Type unification failed

- `013_polyhedron_formula/hyperplane_cell_convex` (sketch line 5)
  - Sketch <code>show "u *\&lt;^sub&gt;R x + v *\&lt;^sub&gt;R y \&lt;in&gt; C"</code>

Outer syntax error (line 39): proposition expected,

- `076_fourier_series/Fourier_sum_0_integrals` (sketch line 39)
  - Sketch <code>have term: "?A (Suc n) = ?I (Suc (n div 2)) / pi"</code>

Inner syntax error (line 4)

- `078_the_cauchy-schwarz_inequality/norm_le_square` (sketch line 4)
  - Sketch <code>have inner_eq: "inner x x = norm x\&lt;^sup&gt;2"</code>

Ill-typed instantiation

- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` (sketch line 12)
  - Sketch <code>proof (induction F rule: finite_induct[OF fin])</code>

Type unification failed: Clash of types "_ set" and "_ topology"

- `036_brouwer_fixed_point_theorem/retract_of_contractible` (sketch line 41)
  - Sketch <code>have "homotopic_with (\&lt;lambda&gt;f. True) S S id (\&lt;lambda&gt;x. r a)"</code>

Undefined case: "Nil" (line 2)

- `089_the_factor_and_remainder_theorems/poly_differentiable` (sketch line 2)
  - Sketch <code>case Nil</code>

Outer syntax error (line 6): command expected,

- `011_the_infinitude_of_primes/divides_primepow_nat` (sketch line 6)
  - Sketch <code>have "d = 1" using 0.prems sledgehammer</code>

Type unification failed: Variable 'a::comm_semiring_0 not of sort power

- `089_the_factor_and_remainder_theorems/poly_mult` (sketch line 2)
  - Sketch <code>have eval_p:</code>

Undefined fact: "pCons.IH" (line 7)

- `089_the_factor_and_remainder_theorems/poly_add` (sketch line 7)
  - Sketch <code>note IH = pCons.IH</code>

Outer syntax error (line 22): proposition expected,

- `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` (sketch line 22)
  - Sketch <code>assume open: "openin (top_of_set S) (S \&lt;inter&gt; r -` U)"</code>

Inner syntax error (line 2)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` (sketch line 2)
  - Sketch <code>let ?f = "[: -1, -3, 0, 1 :] :: rat poly"</code>


## Isabelle proof check (Sledgehammer) · `sketch_step_failure` (2)

exception Interrupt_Breakdown raised

- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` (after sketch line 18)
  - Preceding Sketch command <code>using h rcont rmap sledgehammer</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) U T (r \&lt;circ&gt; f) (\&lt;lambda&gt;x. r c)</code>

exception Interrupt_Breakdown raised (line 77 of "./basis/PolyMLException.sml")

- `036_brouwer_fixed_point_theorem/deformation_retract` (after sketch line 29)
  - Preceding Sketch command <code>using f_hom p_cont p_map sledgehammer</code>
  - Open goal <code>homotopic_with_canon (\&lt;lambda&gt;x. True) S S p (p \&lt;circ&gt; f)</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/dsp`.
