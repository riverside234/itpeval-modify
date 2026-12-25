# Failure summary

[Run summary](../hundred-theorems-n325-seed-42-itpeval-statement.md)

**207 of 325 targets** did not verify.

## Isabelle proof check · `translation_step_failure` (126)

Undefined fact: "prod_mset_eq_prod_count" (line 2)

- `011_the_infinitude_of_primes/prime_factorization_nat` (translation line 2)
  - Translation <code>by (simp add: prod_mset_eq_prod_count)</code>

Failed to apply initial proof method (line 6)

- `088_derangements_formula/derangements_formula` (translation line 6)
  - Translation <code>by (auto simp: abs_less_iff; linarith)</code>
- `089_the_factor_and_remainder_theorems/order_pderiv2` (translation line 6)
  - Translation <code>using ord order_eq_0_iff[OF p0, of a] by blast</code>

Bad arguments for method "linarith" (line 2)

- `078_the_cauchy-schwarz_inequality/dot_norm` (translation line 1)
  - Translation <code>by (simp only: power2_norm_eq_inner inner_add_left inner_add_right;</code>
- `078_the_cauchy-schwarz_inequality/dot_norm_neg` (translation line 1)
  - Translation <code>by (simp only: power2_norm_eq_inner inner_diff_left inner_diff_right;</code>

Failed to finish proof (line 7)

- `011_the_infinitude_of_primes/prime_power_exp_nat` (translation line 7)
  - Translation <code>using xn Suc by simp</code>
- `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean` (translation line 7)
  - Translation <code>using assms(1) False by (simp add: n_def)</code>
- `077_sum_of_kth_powers/has_field_derivative_bernpoly` (translation line 7)
  - Translation <code>by (auto intro!: derivative_eq_intros)</code>

Failed to apply initial proof method (line 3)

- `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` (translation line 3)
  - Translation <code>by (rule absolutely_integrable_continuous)</code>
- `098_bertrand_s_postulate/floor_half_interval` (translation line 3)
  - Translation <code>by (simp add: div_mult2_eq mult.commute)</code>
- `078_the_cauchy-schwarz_inequality/norm_eq_1` (translation line 3)
  - Translation <code>using power2_norm_eq_inner[of x] by simp</code>
- `011_the_infinitude_of_primes/prime_dvd_fact_iff` (translation line 3)
  - Translation <code>using assms by (simp add: prime_factors_characterization_nat)</code>

Outer syntax error (line 5): proposition expected,

- `076_fourier_series/orthonormal_partial_sum_diff` (translation line 5)
  - Translation <code>have term: "(\&lt;lambda&gt;x. a i * w i x) square_integrable S" for i</code>

Undefined fact: "absolutely_integrable_on_iff" (line 25)

- `076_fourier_series/Riemann_lebesgue_sin_half` (translation line 25)
  - Translation <code>by (simp add: absolutely_integrable_on_iff)</code>

Undefined fact: "closure_subset_affine_hull" (line 5)

- `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` (translation line 5)
  - Translation <code>using closure_subset_affine_hull by (auto simp: rel_frontier_def)</code>

Undefined fact: "differentiable_at_within" (line 2)

- `076_fourier_series/differentiable_Fourier_convergence_periodic` (translation line 2)
  - Translation <code>apply (rule differentiable_at_within[OF fdif])</code>

Failed to finish proof (line 14)

- `013_polyhedron_formula/hyperplane_cell_singleton` (translation line 13)
  - Translation <code>by (rule exI[of _ "(t / (a \&lt;bullet&gt; a)) *\&lt;^sub&gt;R a"])</code>

Type unification failed

- `013_polyhedron_formula/Union_hyperplane_cells` (translation line 8)
  - Translation <code>have "hyperplane_cell A {y. hyperplane_equiv A x y}"</code>
- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` (translation line 12)
  - Translation <code>then show "(\&lt;forall&gt;D\&lt;in&gt;\&lt;D&gt;. hyperplane_cellcomplex A D) \&lt;Longrightarrow&gt;</code>
- `098_bertrand_s_postulate/psi_bounds_sustained` (translation line 12)
  - Translation <code>show "psi m \&lt;le&gt; c * ln 2 * m"</code>

Failed to apply initial proof method (line 1)

- `015_the_fundamental_theorem_of_integral_calculus/integral_add` (translation line 1)
  - Translation <code>by (meson has_integral_add integral_unique integrable_integral)</code>
- `076_fourier_series/integrable_sin_cx` (translation line 1)
  - Translation <code>by (intro integrable_continuous_real continuous_intros)</code>

Failed to finish proof (line 5)

- `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` (translation line 5)
  - Translation <code>using r by (auto simp: retraction_def image_iff)</code>
- `036_brouwer_fixed_point_theorem/retract_of_locally_connected` (translation line 5)
  - Translation <code>using r by (auto simp: retraction_def)</code>

Failed to finish proof (line 32)

- `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` (translation line 32)
  - Translation <code>by (intro tendsto_intros h)</code>

Undefined method: "nlinarith" (line 1)

- `078_the_cauchy-schwarz_inequality/norm_le` (translation line 1)
  - Translation <code>by (simp only: dot_square_norm; nlinarith [norm_ge_zero x, norm_ge_zero y])</code>

Failed to apply initial proof method (line 10)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` (translation line 10)
  - Translation <code>by (simp only: power2_eq_square;</code>

Failed to finish proof (line 2)

- `098_bertrand_s_postulate/psi_bounds_induct` (translation line 2)
  - Translation <code>by (auto simp: abs_le_iff; linarith)</code>
- `076_fourier_series/Fourier_coefficient_add` (translation line 2)
  - Translation <code>by (simp add: Fourier_coefficient_def orthonormal_coeff_def l2product_def</code>
- `076_fourier_series/Fourier_coefficient_diff` (translation line 2)
  - Translation <code>by (simp add: algebra_simps integral_diff trigonometric_set_mul_integrable f g)</code>

Undefined method: "nlinarith" (line 10)

- `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` (translation line 10)
  - Translation <code>using nonneg by nlinarith</code>
- `076_fourier_series/Fejer_kernel` (translation line 10)
  - Translation <code>by (simp only [sum.lessThan_Suc, of_nat_Suc]; nlinarith)</code>

Failed to apply terminal proof method (line 8)

- `089_the_factor_and_remainder_theorems/pderiv_power_Suc` (translation line 8)
  - Translation <code>by (subst power_Suc2) (rule pderiv_mult)</code>

Failed to finish proof (line 27)

- `013_polyhedron_formula/finite_hyperplane_cells` (translation line 27)
  - Translation <code>then show ?thesis by (auto simp: hyperplane_cell_Un)</code>

Undefined fact: "sum.atLeastAtMost_Suc" (line 24)

- `098_bertrand_s_postulate/fact_psi_bound_even` (translation line 24)
  - Translation <code>by (auto simp: sum.atLeastAtMost_Suc)</code>

Bad fact selection "local.less.prems(1)" (length 0) (line 4)

- `100_descartes_rule_of_signs/even_sign_changes_iff` (translation line 4)
  - Translation <code>using less.prems(1) by (cases xs) auto</code>

Failed to finish proof (line 33)

- `076_fourier_series/Riemann_lebesgue_sin` (translation line 33)
  - Translation <code>by (simp only: trigonometric_set(2) ident integral_mult_left)</code>
- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` (translation line 33)
  - Translation <code>by (auto simp: disjnt_def subset_iff)</code>

Undefined fact: "mult_zero" (line 16)

- `076_fourier_series/Fourier_sum_0` (translation line 16)
  - Translation <code>by (simp only: D sum.atMost_Suc Z mult_zero add.right_neutral Suc.IH)</code>

Failed to apply terminal proof method (line 18)

- `013_polyhedron_formula/Euler_relation` (translation line 18)
  - Translation <code>using euler by simp linarith</code>

Failed to finish proof (line 16)

- `013_polyhedron_formula/hyperplane_cellcomplex_Inter` (translation line 16)
  - Translation <code>by (simp add: hyperplane_cell)</code>
- `076_fourier_series/Fourier_sum_0_integrals` (translation line 16)
  - Translation <code>using that by (auto simp: trigonometric_set_even fun_eq_iff algebra_simps)</code>

Failed to finish proof (line 15)

- `089_the_factor_and_remainder_theorems/pderiv_iszero` (translation line 15)
  - Translation <code>then show ?thesis using Suc by (simp add: less_degree_imp)</code>
- `011_the_infinitude_of_primes/prime_factor_nat` (translation line 15)
  - Translation <code>then show ?thesis using two_is_prime_nat by auto</code>

Undefined method: "ring" (line 11)

- `094_the_law_of_cosines/sine_law_triangle` (translation line 10)
  - Translation <code>by (simp only: power2_norm_eq_inner inner_diff_left inner_diff_right inner_commute;</code>

Undefined fact: "less.IH" (line 39)

- `083_the_friendship_theorem/even_card_set` (translation line 39)
  - Translation <code>by (rule less.IH[OF smaller finB propB])</code>

Undefined fact: "closure_subset_affine_hull" (line 4)

- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` (translation line 3)
  - Translation <code>by (auto simp: rel_frontier_def</code>

Undefined method: "nlinarith" (line 21)

- `076_fourier_series/orthonormal_optimal_partial_sum` (translation line 21)
  - Translation <code>by nlinarith</code>

Undefined fact: "div_le_self" (line 10)

- `098_bertrand_s_postulate/psi_bounds_ln_fact` (translation line 10)
  - Translation <code>using div_le_self[of n 2] by auto</code>

Failed to apply terminal proof method (line 19)

- `076_fourier_series/Fourier_sum_limit_pair` (translation line 19)
  - Translation <code>by (simp add: abs_divide divide_le_eq) linarith</code>

Illegal application of proof command in "prove" mode

- `005_the_prime_number_theorem/prime_number_theorem'''` (translation line 1)
  - Translation <code>have "(\&lt;lambda&gt;n::nat. card {p. prime p \&lt;and&gt; real p \&lt;le&gt; real n})</code>
- `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` (translation line 1)
  - Translation <code>have sum_integrable:</code>

Undefined fact: "contractible_imp_homotopic" (line 3)

- `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` (translation line 3)
  - Translation <code>using assms by (intro contractible_imp_homotopic) auto</code>

Failed to apply initial proof method (line 8)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` (translation line 8)
  - Translation <code>by (intro radical_sqrt.Plus radical_sqrt.Times radical_sqrt.Neg; fact)</code>
- `013_polyhedron_formula/finite_hyperplane_cellcomplexes` (translation line 8)
  - Translation <code>by (rule finite_subset)</code>
- `095_ptolemy_s_theorem/ptolemy` (translation line 8)
  - Translation <code>using assms(1) by simp</code>

exception THM 0 raised (line 307 of "drule.ML")

- `036_brouwer_fixed_point_theorem/brouwer` (translation line 4)
  - Translation <code>using bounded_pos[OF compact_imp_bounded[OF S(1)]]</code>

Undefined method: "norm_num" (line 5)

- `098_bertrand_s_postulate/psi_ubound_log` (translation line 5)
  - Translation <code>by (rule ln_mono) norm_num+</code>

Failed to finish proof (line 39)

- `100_descartes_rule_of_signs/sign_changes_decompose` (translation line 39)
  - Translation <code>then show ?thesis using IH Cons by simp</code>

Failed to finish proof (line 24)

- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` (translation line 24)
  - Translation <code>by (simp add: divide_inverse mult.assoc mult.commute mult.left_commute)</code>

Undefined fact: "div_le_self" (line 5)

- `098_bertrand_s_postulate/fact_psi_bound_odd` (translation line 5)
  - Translation <code>using div_le_self[of k 2] by arith</code>
- `098_bertrand_s_postulate/sum_expand_lemma` (translation line 5)
  - Translation <code>have "n div x \&lt;le&gt; n" by (rule div_le_self)</code>

Undefined method: "nlinarith" (line 6)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` (translation line 6)
  - Translation <code>by (simp add: eq_divide_iff; nlinarith)</code>

Failed to finish proof (line 12)

- `076_fourier_series/Riemann_lebesgue_cos` (translation line 12)
  - Translation <code>using lim e sp unfolding LIMSEQ_iff by auto</code>
- `089_the_factor_and_remainder_theorems/order_decomp` (translation line 12)
  - Translation <code>by (simp add: power_Suc mult_ac)</code>
- `098_bertrand_s_postulate/bertrand` (translation line 12)
  - Translation <code>by (auto simp: prime_nat_iff)</code>

Undefined method: "nlinarith" (line 7)

- `078_the_cauchy-schwarz_inequality/norm_le_square` (translation line 7)
  - Translation <code>using h nx p unfolding dot_square_norm by nlinarith</code>

Undefined method: "nlinarith" (line 31)

- `011_the_infinitude_of_primes/bezout_gcd_nat` (translation line 31)
  - Translation <code>using eq by (simp only: gcd_add; nlinarith)</code>

Undefined fact: "prime_factor_induct" (line 11)

- `019_four_squares_theorem/sum_of_four_squares` (translation line 11)
  - Translation <code>by (induction n rule: prime_factor_induct)</code>

Failed to finish proof (line 46)

- `089_the_factor_and_remainder_theorems/order_mult` (translation line 46)
  - Translation <code>using pr qs by (simp add: power_add algebra_simps)</code>

Failed to refine any pending goal

- `077_sum_of_kth_powers/diff_bernpoly` (translation line 23)
  - Translation <code>show "bernpoly (Suc n) (0 + 1) - bernpoly (Suc n) 0 =</code>
- `078_the_cauchy-schwarz_inequality/norm_eq_square` (translation line 4)
  - Translation <code>show ?thesis</code>
- `098_bertrand_s_postulate/fact_expand_psi` (translation line 16)
  - Translation <code>then show "mangoldt d * real ((n div 2) div d) = 0"</code>
- `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` (translation line 7)
  - Translation <code>show ?thesis</code>

Undefined method: "nlinarith" (line 3)

- `098_bertrand_s_postulate/psi_ubound_3_2` (translation line 3)
  - Translation <code>using ln_2_le by nlinarith</code>

Undefined method: "nlinarith" (line 9)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` (translation line 9)
  - Translation <code>using zero by (nlinarith [sq_nonneg d, sq_nonneg e])</code>

Failed to finish proof (line 10)

- `077_sum_of_kth_powers/sum_of_powers` (translation line 10)
  - Translation <code>by (intro sum.cong refl) (simp add: diff_bernpoly)</code>
- `076_fourier_series/integrable_cos_cx` (translation line 10)
  - Translation <code>by measurable</code>

Failed to apply initial proof method (line 18)

- `076_fourier_series/Fourier_series_l2` (translation line 18)
  - Translation <code>proof (induction m rule: inc_induct)</code>

Undefined method: "ring" (line 25)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` (translation line 25)
  - Translation <code>by (ring)</code>

Undefined fact: "poly_induct" (line 1)

- `089_the_factor_and_remainder_theorems/pderiv_mult` (translation line 1)
  - Translation <code>proof (induction p rule: poly_induct)</code>

exception THM 0 raised (line 308 of "drule.ML")

- `089_the_factor_and_remainder_theorems/order_unique_lemma` (translation line 5)
  - Translation <code>unfolding order_def by (rule Least_le[OF assms(2)])</code>

Failed to finish proof (line 3)

- `078_the_cauchy-schwarz_inequality/norm_ge_square` (translation line 3)
  - Translation <code>then show ?thesis using norm_ge_zero[of x] by auto</code>
- `011_the_infinitude_of_primes/next_prime_bound` (translation line 3)
  - Translation <code>using prime_factor_nat[of "fact n + 1"] by auto</code>

Failed to finish proof (line 1)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` (translation line 1)
  - Translation <code>by (induction r arbitrary: s) (auto simp: max_def split: if_splits; linarith)</code>
- `089_the_factor_and_remainder_theorems/order` (translation line 1)
  - Translation <code>by (simp add: order_1 order_2)</code>
- `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges` (translation line 1)
  - Translation <code>by (meson convergent_imp_Bseq prime_harmonic_series_unbounded)</code>
- `009_the_area_of_a_circle/sphere_volume` (translation line 1)
  - Translation <code>by (simp add: content_ball unit_ball_vol_3 algebra_simps)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube` (translation line 1)
  - Translation <code>by (auto dest: constructible_radical_sqrt impossibility_of_doubling_the_cube_lemma)</code>

Failed to finish proof (line 4)

- `098_bertrand_s_postulate/psi_residues_compare` (translation line 4)
  - Translation <code>using primepow_odd_imp_primepow not_primepow_1_nat by auto</code>

Undefined method: "field_simp" (line 8)

- `076_fourier_series/Fourier_coefficient_const` (translation line 8)
  - Translation <code>using nz by field_simp</code>

Failed to apply initial proof method (line 5)

- `098_bertrand_s_postulate/psi_expansion_cutoff` (translation line 5)
  - Translation <code>proof (induction p rule: inc_induct)</code>

Undefined method: "field_simp" (line 21)

- `076_fourier_series/Weierstrass_l2_trigonometric_set` (translation line 21)
  - Translation <code>by (simp add: trigonometric_set; field_simp [s0]; ring)</code>

No such variable in theorem: "?f'" (line 8)

- `098_bertrand_s_postulate/overpower_lemma` (translation line 8)
  - Translation <code>apply (rule DERIV_nonneg_imp_nondecreasing[where f' = d])</code>

Failed to finish proof (line 9)

- `076_fourier_series/trigonometric_set` (translation line 9)
  - Translation <code>by (simp_all add: trigonometric_set_def d1 d2 d3)</code>

Type unification failed: Clash of types "real" and "nat"

- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel` (translation line 9)
  - Translation <code>using Fourier_sum_offset[OF f periodic, of n t]</code>

Failed to finish proof (line 8)

- `076_fourier_series/Dirichlet_kernel_cosine_sum` (translation line 8)
  - Translation <code>using assms by (auto simp: abs_less_iff; linarith)</code>
- `011_the_infinitude_of_primes/coprime_bezout_strong` (translation line 8)
  - Translation <code>have "a \&lt;noteq&gt; 0" using assms by auto</code>
- `036_brouwer_fixed_point_theorem/no_retraction_cball` (translation line 8)
  - Translation <code>by (auto simp: retract_of_def retraction_def frontier_cball)</code>

Undefined method: "ring_nf" (line 16)

- `088_derangements_formula/count_derangements` (translation line 14)
  - Translation <code>by (simp only: count_derangements.simps of_nat_mult of_nat_add</code>

Failed to apply initial proof method (line 12)

- `098_bertrand_s_postulate/psi_double_lemma` (translation line 12)
  - Translation <code>using ub_ln_1200 by linarith</code>

Undefined fact: "DERIV_imp_differentiable" (line 1)

- `089_the_factor_and_remainder_theorems/poly_differentiable` (translation line 1)
  - Translation <code>by (rule DERIV_imp_differentiable) simp</code>

Undefined fact: "absolutely_integrable_on_iff_integrable" (line 2)

- `076_fourier_series/trigonometric_set_mul_integrable` (translation line 2)
  - Translation <code>by (simp add: absolutely_integrable_on_iff_integrable)</code>

Failed to finish proof (line 11)

- `011_the_infinitude_of_primes/divides_primepow_nat` (translation line 11)
  - Translation <code>by (cases b) (auto simp: power_Suc p1)</code>
- `076_fourier_series/Dirichlet_kernel_0` (translation line 11)
  - Translation <code>using bound by (auto simp: abs_less_iff; linarith)</code>

Undefined method: "nlinarith" (line 28)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` (translation line 28)
  - Translation <code>using notParallel unfolding parallel_def by nlinarith</code>

Undefined method: "omega" (line 2)

- `100_descartes_rule_of_signs/descartes_sign_rule` (translation line 2)
  - Translation <code>by (intro exI[of _ "coeff_sign_changes p - count_pos_roots p"]) (auto; omega)</code>

Undefined fact: "countable_iff_surj" (line 2)

- `022_the_non-denumerability_of_the_continuum/uncountable_UNIV_real` (translation line 2)
  - Translation <code>by (auto simp: countable_iff_surj surj_def)</code>

Failed to apply terminal proof method (line 4)

- `089_the_factor_and_remainder_theorems/poly_MVT` (translation line 4)
  - Translation <code>by (rule DERIV_isCont) simp</code>

Undefined fact: "power_dvd_power" (line 17)

- `089_the_factor_and_remainder_theorems/order_divides` (translation line 17)
  - Translation <code>by (rule power_dvd_power)</code>

Failed to apply initial proof method (line 7)

- `013_polyhedron_formula/hyperplane_cellcomplex_mono` (translation line 7)
  - Translation <code>using that(1) T(2) by blast</code>

Undefined method: "nlinarith" (line 11)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_equation` (translation line 11)
  - Translation <code>using h1 h2 by (nlinarith only: h1 h2)</code>

Undefined method: "omega" (line 9)

- `098_bertrand_s_postulate/fact_psi_bound_2_3` (translation line 9)
  - Translation <code>by (auto; omega)</code>

Undefined fact: "zero_mult" (line 27)

- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half` (translation line 27)
  - Translation <code>by (simp only: B_eq diff_self zero_mult)</code>

exception Interrupt_Breakdown raised

- `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` (translation line 31)
  - Translation <code>by (rule exI[of _ "r * u + s * v"])</code>

Undefined method: "nlinarith" (line 27)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` (translation line 27)
  - Translation <code>have ad: "a = d" using zd by nlinarith</code>

Undefined fact: "sum.atLeastAtMost_Suc" (line 10)

- `076_fourier_series/cosine_sum_lemma` (translation line 10)
  - Translation <code>by (simp add: sum.atLeastAtMost_Suc)</code>

Failed to finish proof (line 13)

- `030_the_ballot_problem/main_real` (translation line 13)
  - Translation <code>by simp</code>
- `089_the_factor_and_remainder_theorems/order_root` (translation line 13)
  - Translation <code>with d show "order a p \&lt;noteq&gt; 0" by auto</code>

Undefined method: "omega" (line 15)

- `011_the_infinitude_of_primes/chinese_remainder` (translation line 15)
  - Translation <code>then have "c * x = d * y + 1" by omega</code>

Undefined method: "ring" (line 8)

- `077_sum_of_kth_powers/sum_binomial_times_bernoulli` (translation line 8)
  - Translation <code>by (simp; ring)</code>

Failed to finish proof (line 29)

- `015_the_fundamental_theorem_of_integral_calculus/rsum_bound` (translation line 29)
  - Translation <code>by (simp add: sum_distrib_right[symmetric] content_sum mult.commute)</code>

Outer syntax error (line 14): command expected,

- `100_descartes_rule_of_signs/arthan` (translation line 14)
  - Translation <code>using 1.prems(1) by (cases xs) auto</code>

Failed to finish proof (line 30)

- `089_the_factor_and_remainder_theorems/rsquarefree_roots` (translation line 30)
  - Translation <code>by (auto simp: rsquarefree_def order_root)</code>

Failed to finish proof (line 23)

- `030_the_ballot_problem/all_countings` (translation line 23)
  - Translation <code>using sub size by (simp add: card_Diff_subset)</code>

Undefined fact: "homotopy_eqv_sym" (line 2)

- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex` (translation line 1)
  - Translation <code>by (meson assms deformation_retract_imp_homotopy_eqv</code>


## Translation refused by the safety guard · `rejected_proof` (75)

proof contains admission or forbidden command: sorry

- `098_bertrand_s_postulate/psi_residues_compare_2`
- `098_bertrand_s_postulate/ln_primefact`
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half`
- `070_the_perfect_number_theorem/perfect_number_theorem`
- `076_fourier_series/has_integral_Fejer_kernel_half`
- `098_bertrand_s_postulate/ln_fact_bounds`
- `098_bertrand_s_postulate/psi_bounds_sustained_induct`
- `084_morley_s_theorem/Morley`
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt`
- `076_fourier_series/has_integral_Fejer_kernel`
- `076_fourier_series/trigonometric_set_mul_absolutely_integrable`
- `013_polyhedron_formula/Euler_polyhedral_cone`
- `013_polyhedron_formula/Euler_characterstic_lemma`
- `005_the_prime_number_theorem/analytic_zeta_derivdiff`
- `030_the_ballot_problem/valid_countings`
- `076_fourier_series/integral_tweak_ends`
- `076_fourier_series/simple_Fourier_convergence_periodic`
- `076_fourier_series/Riemann_localization`
- `076_fourier_series/Weierstrass_trig_polynomial`
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null`
- `005_the_prime_number_theorem/mertens_summable`
- `030_the_ballot_problem/valid_countings_Suc_Suc`
- `076_fourier_series/Fourier_series_l2_summable`
- `088_derangements_formula/card_derangements`
- `013_polyhedron_formula/Euler_Poincare_lemma`
- `076_fourier_series/Fourier_Dini_test`
- `036_brouwer_fixed_point_theorem/brouwer_cube`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma`
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected`
- `098_bertrand_s_postulate/psi_sqrt`
- `013_polyhedron_formula/Euler_characteristic`
- `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv`
- `076_fourier_series/Hoelder_Fourier_convergence_periodic`
- `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half`
- `049_the_cayley-hamilton_theorem/Cayley_Hamilton`
- `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel`
- `076_fourier_series/Fourier_sum_limit_sine_part`
- `076_fourier_series/Fourier_sum_offset`
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial`
- `076_fourier_series/orthonormal_system_trigonometric_set`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part`
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic`
- `005_the_prime_number_theorem/sum_goestozero_lemma`
- `076_fourier_series/Riemann_localization_integral_range_half`
- `076_fourier_series/Fourier_Fejer_Cesaro_summable`
- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy`
- `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous`
- `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle`
- `005_the_prime_number_theorem/sum_goestozero_theorem`
- `076_fourier_series/Fourier_sum_0_integral`
- `040_minkowski_s_fundamental_theorem/minkowski`
- `040_minkowski_s_fundamental_theorem/blichfeldt`
- `076_fourier_series/Fourier_series_l2_summable_strong`
- `036_brouwer_fixed_point_theorem/retract_of_contractible`
- `076_fourier_series/Dirichlet_kernel_continuous_strong`
- `013_polyhedron_formula/Euler_Poincare_full`
- `076_fourier_series/Riemann_localization_integral_range`
- `005_the_prime_number_theorem/Mertens_convergent`
- `098_bertrand_s_postulate/theta_double_lemma`
- `098_bertrand_s_postulate/ln_fact_diff_bounds`
- `036_brouwer_fixed_point_theorem/homotopic_into_retract`
- `076_fourier_series/bi_differentiable_Fourier_convergence_periodic`
- `036_brouwer_fixed_point_theorem/deformation_retract`
- `076_fourier_series/Weierstrass_l2_trig_polynomial`
- `076_fourier_series/Riemann_localization_integral`
- `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion`
- `036_brouwer_fixed_point_theorem/frontier_subset_retraction`
- `040_minkowski_s_fundamental_theorem/minkowski_compact`
- `036_brouwer_fixed_point_theorem/contractible_sphere`
- `076_fourier_series/Riemann_lebesgue`
- `013_polyhedron_formula/Euler_poincare_special`
- `076_fourier_series/Fourier_offset_term`
- `005_the_prime_number_theorem/analytic_newman_variant`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma`


## Isabelle proof check · `timeout` (6)

native operation timed out

- `013_polyhedron_formula/hyperplane_cell_Int_open_affine` (translation line 27)
  - Translation <code>using cell hyperplane_cell_Un by blast</code>
- `089_the_factor_and_remainder_theorems/poly_IVT_pos` (translation line 7)
  - Translation <code>by (meson IVT IVT' atLeastAtMost_iff less_imp_le poly_isCont)</code>
- `036_brouwer_fixed_point_theorem/retract_of_path_connected` (translation line 2)
  - Translation <code>by (metis image_eqI image_subsetI path_connected_continuous_image subset_antisym subsetD)</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_Compl` (translation line 39)
  - Translation <code>unfolding hyperplane_cellcomplex_def by blast</code>
- `013_polyhedron_formula/hyperplane_cell_Un` (translation line 24)
  - Translation <code>using c1 c2 hyperplane_cell by blast</code>
- `034_divergence_of_the_harmonic_series/not_convergent_harm` (translation line 6)
  - Translation <code>using lim unfolding tendsto_iff by (metis zero_less_divide_iff zero_less_numeral)</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/itpeval-statement`.
