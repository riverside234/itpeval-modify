# Failure summary

[Run summary](../hundred-theorems-n325-seed-42-atp-p2.md)

**276 of 325 targets** did not verify.

## Isabelle proof check · `proof_step_failure` (134)

Undefined method: "nlinarith" (line 36)

- `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` (proof line 35)
  - Proof <code>by (simp only: inner_add_left inner_add_right inner_scaleR_left</code>

Bad arguments for method "linarith" (line 10)

- `078_the_cauchy-schwarz_inequality/dot_norm` (proof line 9)
  - Proof <code>by (simp only: norm_sq inner_add_left inner_add_right';</code>

Illegal application of proof command in "prove" mode

- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` (proof line 1)
  - Proof <code>have "Dirichlet_kernel n 0 = real n + 1/2"</code>
- `076_fourier_series/orthonormal_partial_sum_diff` (proof line 1)
  - Proof <code>have orth: "l2product S (w i) (w j) = (if i = j then 1 else 0)" for i j</code>
- `088_derangements_formula/card_derangements` (proof line 1)
  - Proof <code>have "n = 0 ⟹ S = {}"</code>
- `005_the_prime_number_theorem/sum_goestozero_theorem` (proof line 1)
  - Proof <code>have "(\&lt;lambda&gt;n. a n / n) \&lt;longlonglongrightarrow&gt; 0"</code>
- `095_ptolemy_s_theorem/ptolemy` (proof line 1)
  - Proof <code>have "0 ≤ radius"</code>
- `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` (proof line 1)
  - Proof <code>have cell_saturation:</code>

Undefined fact: "brouwer" (line 7)

- `036_brouwer_fixed_point_theorem/brouwer_weak` (proof line 7)
  - Proof <code>using assms that by (meson brouwer)</code>

Failed to finish proof (line 9)

- `011_the_infinitude_of_primes/prime_power_exp_nat` (proof line 9)
  - Proof <code>using less.prems True by simp</code>
- `078_the_cauchy-schwarz_inequality/norm_gt_square` (proof line 9)
  - Proof <code>then show ?thesis using n by auto</code>

Undefined method: "field_simp" (line 42)

- `098_bertrand_s_postulate/ln_fact_bounds` (proof line 42)
  - Proof <code>using pn by (field_simp; nlinarith)</code>

Undefined fact: "prime_nat_iff" (line 1)

- `011_the_infinitude_of_primes/prime_ge_2_nat` (proof line 1)
  - Proof <code>using that by (auto simp: prime_nat_iff)</code>

Failed to apply initial proof method (line 12)

- `094_the_law_of_cosines/cosine_law_triangle` (proof line 12)
  - Proof <code>using Cauchy_Schwarz_ineq[of x y] by linarith</code>

Undefined fact: "brouwer" (line 8)

- `036_brouwer_fixed_point_theorem/brouwer_ball` (proof line 8)
  - Proof <code>by (metis brouwer compact_cball convex_cball)</code>

Failed to apply initial proof method (line 8)

- `011_the_infinitude_of_primes/bezout_prime` (proof line 8)
  - Proof <code>by (metis coprime_def)</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_mono` (proof line 8)
  - Proof <code>using that(1) T(2) by blast</code>

Undefined fact: "absolutely_integrable_mult_bounded" (line 13)

- `076_fourier_series/trigonometric_set_mul_absolutely_integrable` (proof line 13)
  - Proof <code>by (rule absolutely_integrable_mult_bounded[OF assms int B])</code>

No such variable in theorem: "?a" (line 19)

- `089_the_factor_and_remainder_theorems/pderiv_add` (proof line 19)
  - Proof <code>using addCons[where a=0 and b=0 and r="pderiv p" and s="pderiv r"]</code>

Failed to finish proof (line 7)

- `076_fourier_series/square_integrable_trigonometric_set` (proof line 7)
  - Proof <code>by (auto split: if_splits; measurable)</code>
- `013_polyhedron_formula/not_hyperplane_cell_empty` (proof line 7)
  - Proof <code>ultimately show False by simp</code>

Failed to finish proof (line 38)

- `013_polyhedron_formula/hyperplane_cell_singleton` (proof line 38)
  - Proof <code>by (rule exI[of _ ?z]) (simp add: forms z)</code>

Type unification failed: Variable 'c::type not of sort real_inner

- `013_polyhedron_formula/finite_restrict_hyperplane_cells` (proof line 8)
  - Proof <code>then show "hyperplane_side h x \&lt;in&gt; {-1, 0, 1}"</code>

Type unification failed

- `013_polyhedron_formula/Union_hyperplane_cells` (proof line 8)
  - Proof <code>let ?C = "{y. hyperplane_equiv A x y}"</code>
- `089_the_factor_and_remainder_theorems/order_mult` (proof line 12)
  - Proof <code>have ex: "\&lt;exists&gt;n. \&lt;not&gt; ?l ^ Suc n dvd f"</code>

Undefined method: "nlinarith" (line 12)

- `078_the_cauchy-schwarz_inequality/norm_le` (proof line 12)
  - Proof <code>using x y xx yy by nlinarith</code>
- `065_isosceles_triangle_theorem/isosceles_triangle` (proof line 11)
  - Proof <code>by (simp only: inner_simps;</code>
- `078_the_cauchy-schwarz_inequality/norm_eq_1` (proof line 12)
  - Proof <code>with nonneg square show "norm x = 1" by nlinarith</code>

Failed to finish proof (line 26)

- `013_polyhedron_formula/hyperplane_cell_relatively_open` (proof line 26)
  - Proof <code>using h z by (auto simp: C_mem sign_eq)</code>

Inner syntax error (line 5)

- `055_product_of_segments_of_chords/product_of_chord_segments` (proof line 2)
  - Proof <code>have chord:</code>

Failed to finish proof (line 59)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` (proof line 59)
  - Proof <code>have r_ne: "?r \&lt;noteq&gt; 0" using r_pos by simp</code>

Failed to finish proof (line 6)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` (proof line 6)
  - Proof <code>by (induction e) (auto split: if_splits; linarith)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/upmost_radical_sqrt2` (proof line 6)
  - Proof <code>by (induction x) (auto split: if_splits; linarith)</code>
- `089_the_factor_and_remainder_theorems/pderiv_smult` (proof line 6)
  - Proof <code>by (simp only: pCons_zero if_True)</code>

Undefined method: "ring" (line 23)

- `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` (proof line 22)
  - Proof <code>by (simp only: inner_add_left add_right inner_scaleR_left scale_right</code>

Failed to refine any pending goal

- `013_polyhedron_formula/hyperplane_cell_Int_open_affine` (proof line 35)
  - Proof <code>show "open</code>
- `013_polyhedron_formula/hyperplane_cell_Un` (proof line 13)
  - Proof <code>show ?thesis</code>

Failed to finish proof (line 12)

- `089_the_factor_and_remainder_theorems/pderiv_power_Suc` (proof line 12)
  - Proof <code>by (simp add: Suc.IH add_mult_distrib)</code>
- `088_derangements_formula/count_derangements` (proof line 12)
  - Proof <code>by simp</code>
- `089_the_factor_and_remainder_theorems/order_root` (proof line 12)
  - Proof <code>by (simp add: degree_power_eq)</code>

Undefined fact: "assms" (line 18)

- `089_the_factor_and_remainder_theorems/poly_IVT_pos` (proof line 18)
  - Proof <code>using assms cont cont_on</code>

exception Interrupt_Breakdown raised

- `100_descartes_rule_of_signs/even_sign_changes_iff` (proof line 51)
  - Proof <code>by (cases "x = y") (auto simp: Cons)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` (proof line 8)
  - Proof <code>using that by (simp add: diff_conv_add_uminus radical_sqrt.Neg radical_sqrt.Plus)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` (proof line 5)
  - Proof <code>by (simp add: diff_conv_add_uminus)</code>
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` (proof line 11)
  - Proof <code>by (simp add: diff_conv_add_uminus)</code>

Undefined fact: "assms" (line 4)

- `036_brouwer_fixed_point_theorem/retract_of_path_connected` (proof line 4)
  - Proof <code>using assms(2) unfolding retract_of_def retraction_def by blast</code>

Undefined method: "ring" (line 24)

- `076_fourier_series/Fejer_kernel_pos_le` (proof line 24)
  - Proof <code>by ring</code>

Undefined fact: "sum.subset" (line 10)

- `076_fourier_series/Fourier_sum_0` (proof line 10)
  - Proof <code>by (rule sum.subset) (auto simp: trigonometric_set_def)</code>

Failed to finish proof (line 3)

- `036_brouwer_fixed_point_theorem/brouwer_cube` (proof line 3)
  - Proof <code>by (simp add: mem_box inner_commute)</code>

Failed to apply initial proof method (line 9)

- `013_polyhedron_formula/hyperplane_cellcomplex_Compl` (proof line 9)
  - Proof <code>using that(1) S_eq by blast</code>

Failed to finish proof (line 13)

- `089_the_factor_and_remainder_theorems/pderiv_iszero` (proof line 12)
  - Proof <code>by (cases "q = 0"; cases n)</code>
- `089_the_factor_and_remainder_theorems/order_decomp` (proof line 13)
  - Proof <code>using q0 by (simp add: degree_mult_eq degree_power_eq degree_pCons_eq)</code>
- `089_the_factor_and_remainder_theorems/poly_eq_0_iff_dvd` (proof line 13)
  - Proof <code>then show ?case by simp</code>

Failed to apply initial proof method (line 1)

- `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` (proof line 1)
  - Proof <code>by (metis inner_eq_zero_iff inner_ge_zero le_less)</code>
- `013_polyhedron_formula/hyperplane_equiv_trans` (proof line 1)
  - Proof <code>unfolding hyperplane_equiv_def by blast</code>
- `076_fourier_series/integrable_cos_cx` (proof line 1)
  - Proof <code>by (intro integrable_continuous_real continuous_intros)</code>
- `076_fourier_series/integrable_sin_cx` (proof line 1)
  - Proof <code>by (intro integrable_continuous_real continuous_intros; simp)</code>

Undefined fact: "rel_frontier_deformation_retract_of_punctured_affine_hull" (line 2)

- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` (proof line 1)
  - Proof <code>by (meson assms deformation_retract_imp_homotopy_eqv</code>

Undefined fact: "retract_of_imp_closedin" (line 1)

- `036_brouwer_fixed_point_theorem/retract_of_locally_compact` (proof line 1)
  - Proof <code>by (meson locally_compact_closedin retract_of_imp_closedin)</code>

Failed to finish proof (line 10)

- `013_polyhedron_formula/Euler_characteristic` (proof line 10)
  - Proof <code>by (auto simp: PiE_def Pi_def extensional_def hyperplane_side_def sgn_if</code>
- `013_polyhedron_formula/finite_restrict_hyperplane_cellcomplexes` (proof line 10)
  - Proof <code>then show ?case by simp</code>

Type unification failed: Variable 'b::{one,plus,zero,ord} not of sort times

- `013_polyhedron_formula/hyperplane_cell_convex` (proof line 10)
  - Proof <code>have pos_mix: "\&lt;And&gt;r s::real. 0 &lt; r \&lt;Longrightarrow&gt; 0 &lt; s \&lt;Longrightarrow&gt; 0 &lt; u * r + v * s"</code>

Failed to apply initial proof method (line 2)

- `005_the_prime_number_theorem/prime_number_theorem'''` (proof line 2)
  - Proof <code>by simp</code>

Failed to apply initial proof method (line 3)

- `098_bertrand_s_postulate/floor_half_interval` (proof line 3)
  - Proof <code>by (simp add: div_mult2_eq mult.commute)</code>

Undefined fact: "brouwer" (line 1)

- `036_brouwer_fixed_point_theorem/brouwer` (proof line 1)
  - Proof <code>by (rule brouwer[OF S contf fim]) (rule that)</code>

Undefined method: "ring" (line 20)

- `076_fourier_series/Fejer_kernel` (proof line 20)
  - Proof <code>by (simp only: sum.lessThan_Suc Suc.IH of_nat_Suc; ring)</code>

Failed to finish proof (line 2)

- `089_the_factor_and_remainder_theorems/poly_isCont` (proof line 2)
  - Proof <code>by (induction "coeffs p") (auto intro!: continuous_intros)</code>
- `098_bertrand_s_postulate/psi_pos` (proof line 2)
  - Proof <code>by (intro sum_nonneg) simp</code>

Undefined fact: "DERIV_iff2" (line 10)

- `076_fourier_series/Dirichlet_kernel_continuous` (proof line 10)
  - Proof <code>using d1 unfolding DERIV_iff2 by simp</code>
- `076_fourier_series/Dirichlet_kernel_continuous_strong` (proof line 10)
  - Proof <code>using da by (simp add: DERIV_iff2)</code>

Outer syntax error (line 3): name expected,

- `100_descartes_rule_of_signs/sign_changes_decompose` (proof line 2)
  - Proof <code>have pos: "0 &lt; length (remdups_adj (a # as))"</code>

Undefined method: "field_simp" (line 15)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` (proof line 15)
  - Proof <code>using assms(4) a0 by (field_simp; nlinarith)</code>

Failed to finish proof (line 19)

- `076_fourier_series/Fourier_sum_0_integrals` (proof line 19)
  - Proof <code>by (simp only: eq integral_mult_left)</code>

Undefined method: "nlinarith" (line 7)

- `078_the_cauchy-schwarz_inequality/norm_le_square` (proof line 7)
  - Proof <code>using sq nonneg by nlinarith</code>

Undefined method: "omega" (line 8)

- `011_the_infinitude_of_primes/bezout_gcd_nat` (proof line 8)
  - Proof <code>using that by omega</code>

Undefined fact: "assms" (line 5)

- `013_polyhedron_formula/hyperplane_cellcomplex_Int` (proof line 5)
  - Proof <code>using assms unfolding hyperplane_cellcomplex_def by blast</code>
- `089_the_factor_and_remainder_theorems/poly_MVT` (proof line 5)
  - Proof <code>by (rule MVT) (use assms deriv in</code>

Undefined fact: "e_transcendental" (line 1)

- `067_e_is_transcendental/e_transcendental_real` (proof line 1)
  - Proof <code>by (metis algebraic_of_real_iff e_transcendental of_real_1 of_real_exp)</code>

Failed to finish proof (line 18)

- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` (proof line 18)
  - Proof <code>by (auto simp: PiE_def restrict_def hyperplane_side_def sgn_if</code>
- `011_the_infinitude_of_primes/divides_primepow_nat` (proof line 18)
  - Proof <code>using dvd p0 by auto</code>

Undefined fact: "sq_nonneg" (line 28)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` (proof line 28)
  - Proof <code>unfolding D_def using sq_nonneg[of d] sq_nonneg[of e] by linarith</code>

Undefined method: "positivity" (line 39)

- `005_the_prime_number_theorem/sum_goestozero_lemma` (proof line 39)
  - Proof <code>by (rule ln_le_minus_one) (use Mp Np in positivity)</code>

Undefined method: "field_simp" (line 14)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` (proof line 14)
  - Proof <code>using bx b0 by (field_simp; nlinarith)</code>

Undefined fact: "primes_infinite" (line 6)

- `011_the_infinitude_of_primes/bigger_prime` (proof line 6)
  - Proof <code>then show False using primes_infinite by blast</code>

Undefined fact: "power_dvd_power" (line 14)

- `089_the_factor_and_remainder_theorems/order_unique_lemma` (proof line 14)
  - Proof <code>by (rule power_dvd_power)</code>

Undefined method: "nlinarith" (line 19)

- `078_the_cauchy-schwarz_inequality/norm_ge_square` (proof line 19)
  - Proof <code>using norm_sq by nlinarith</code>

Failed to finish proof (line 1)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` (proof line 1)
  - Proof <code>by (induction r) (auto simp: max_def split: if_splits; linarith)</code>

Outer syntax error (line 5): command expected,

- `011_the_infinitude_of_primes/prime_power_mult_nat` (proof line 5)
  - Proof <code>using 0.prems by auto</code>

Failed to finish proof (line 14)

- `076_fourier_series/trigonometric_set` (proof line 14)
  - Proof <code>by (simp only: trigonometric_set_def if_True)</code>
- `098_bertrand_s_postulate/sum_expand_lemma` (proof line 14)
  - Proof <code>by (simp add: Suc.IH pow split: if_splits)</code>

Bad arguments for method "linarith" (line 7)

- `027_sum_of_the_angles_of_a_triangle/Pythagoras` (proof line 6)
  - Proof <code>by (simp only: dist_norm power2_norm_eq_inner inner_diff_left inner_diff_right;</code>

Undefined method: "ring" (line 8)

- `076_fourier_series/Dirichlet_kernel_cosine_sum` (proof line 8)
  - Proof <code>by (simp; ring)</code>

Failed to finish proof (line 11)

- `036_brouwer_fixed_point_theorem/retract_of_contractible` (proof line 11)
  - Proof <code>by (auto simp: contractible_def homotopic_with_def retract_of_def)</code>
- `076_fourier_series/Dirichlet_kernel_0` (proof line 11)
  - Proof <code>using bound by (auto simp: abs_less_iff; linarith)</code>

Failed to apply initial proof method (line 13)

- `011_the_infinitude_of_primes/next_prime_bound` (proof line 13)
  - Proof <code>using p(2) by (rule dvd_diff_nat)</code>
- `013_polyhedron_formula/hyperplane_cell_Inter` (proof line 13)
  - Proof <code>using yx unfolding hyperplane_equiv_def by blast</code>

Undefined fact: "differentiable_intros" (line 3)

- `089_the_factor_and_remainder_theorems/poly_differentiable` (proof line 3)
  - Proof <code>by (induction cs) (auto intro!: differentiable_intros)</code>

Inner syntax error (line 2)

- `078_the_cauchy-schwarz_inequality/norm_lt` (proof line 2)
  - Proof <code>have x: "norm x\&lt;^sup&gt;2 = inner x x"</code>

Undefined fact: "uncountable_UNIV_real" (line 1)

- `022_the_non-denumerability_of_the_continuum/uncountable_UNIV_real` (proof line 1)
  - Proof <code>by (rule uncountable_UNIV_real)</code>

Undefined fact: "pCons.IH" (line 8)

- `089_the_factor_and_remainder_theorems/poly_DERIV` (proof line 8)
  - Proof <code>using pCons.IH by (auto intro!: derivative_eq_intros)</code>

Undefined fact: "path_connected_sphere_gen" (line 1)

- `036_brouwer_fixed_point_theorem/path_connected_sphere_gen` (proof line 1)
  - Proof <code>by (rule path_connected_sphere_gen[OF assms])</code>

Undefined method: "ring" (line 13)

- `076_fourier_series/Fejer_kernel_continuous` (proof line 13)
  - Proof <code>by (simp; ring)</code>

Failed to finish proof (line 24)

- `076_fourier_series/Fourier_sum_0_explicit` (proof line 24)
  - Proof <code>by (simp add: trigonometric_set_def)</code>

Failed to apply initial proof method

- `089_the_factor_and_remainder_theorems/poly_roots_finite` (proof line 4)
  - Proof <code>proof</code>
- `013_polyhedron_formula/Euler_characteristic_cell` (proof line 1)
  - Proof <code>proof</code>

Undefined method: "nlinarith" (line 8)

- `078_the_cauchy-schwarz_inequality/norm_eq_square` (proof line 8)
  - Proof <code>using sq nn by (auto; nlinarith)</code>

Undefined fact: "fold_coeffs_pCons" (line 3)

- `089_the_factor_and_remainder_theorems/poly_mult` (proof line 3)
  - Proof <code>by (simp add: times_poly_def fold_coeffs_pCons)</code>

Outer syntax error (line 4): command expected,

- `089_the_factor_and_remainder_theorems/poly_add` (proof line 4)
  - Proof <code>have z: "horner_sum id x (map (coeff r) is) = 0" if "r = 0" for r is</code>

Undefined fact: "coprime_iff_invertible_nat" (line 12)

- `011_the_infinitude_of_primes/coprime_bezout_strong` (proof line 12)
  - Proof <code>using assms(1) by (simp add: coprime_iff_invertible_nat)</code>

Failed to apply initial proof method (line 4)

- `076_fourier_series/orthonormal_system_l2norm` (proof line 4)
  - Proof <code>unfolding orthonormal_system_def by blast</code>
- `076_fourier_series/Bessel_inequality` (proof line 4)
  - Proof <code>by (intro integral_nonneg) simp</code>

Failed to finish proof (line 8)

- `089_the_factor_and_remainder_theorems/poly_minus` (proof line 8)
  - Proof <code>then show ?thesis by simp</code>
- `011_the_infinitude_of_primes/prime_dvd_fact_iff` (proof line 8)
  - Proof <code>using assms by (simp add: prime_dvd_mult_iff)</code>

Failed to finish proof (line 17)

- `089_the_factor_and_remainder_theorems/order_divides` (proof line 17)
  - Proof <code>by (simp add: degree_power_eq degree_pCons_eq)</code>

Failed to finish proof (line 4)

- `013_polyhedron_formula/finite_hyperplane_cellcomplexes` (proof line 4)
  - Proof <code>by (auto simp: sgn_if)</code>

Failed to apply initial proof method (line 32)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_equation` (proof line 32)
  - Proof <code>by (simp only: diff_conv_add_uminus; intro radical_sqrt.Plus radical_sqrt.Neg; assumption)</code>

Undefined fact: "homotopic_with_canon_def" (line 10)

- `036_brouwer_fixed_point_theorem/homotopic_into_retract` (proof line 10)
  - Proof <code>using assms(4) unfolding homotopic_with_canon_def by blast</code>

Undefined method: "field_simp" (line 4)

- `076_fourier_series/cosine_sum_lemma` (proof line 4)
  - Proof <code>by (field_simp; ring)</code>

Undefined method: "nlinarith" (line 4)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/sqrt_roots` (proof line 4)
  - Proof <code>using h by nlinarith</code>

Undefined method: "ring" (line 6)

- `078_the_cauchy-schwarz_inequality/dot_norm_neg` (proof line 6)
  - Proof <code>by (simp add: inner_diff_left inner_diff_right inner_commute; ring)</code>

Undefined fact: "bezout_lemma" (line 6)

- `011_the_infinitude_of_primes/chinese_remainder` (proof line 6)
  - Proof <code>using bezout_lemma[of "int a" "int b"] by (metis mult.commute)</code>

Unable to figure out induct rule

- `077_sum_of_kth_powers/sum_binomial_times_bernoulli` (proof line 7)
  - Proof <code>by (induction j) (simp_all add: binomial_Suc_Suc)</code>

Undefined fact: "sum_content_tagged_division" (line 9)

- `015_the_fundamental_theorem_of_integral_calculus/rsum_diff_bound` (proof line 9)
  - Proof <code>using sum_content_tagged_division[OF assms(1)]</code>

Failed to finish proof (line 31)

- `013_polyhedron_formula/hyperplane_cell_relative_interior` (proof line 31)
  - Proof <code>using that C_cases by auto</code>

Failed to apply initial proof method (line 5)

- `011_the_infinitude_of_primes/primes_infinite` (proof line 5)
  - Proof <code>by simp</code>

Failed to retrieve literal fact (line 8)

- `089_the_factor_and_remainder_theorems/order` (proof line 8)
  - Proof <code>using \&lt;open&gt;p \&lt;noteq&gt; 0\&lt;close&gt; q by auto</code>

Undefined fact: "\&lt;leftarrow&gt;" (line 24)

- `034_divergence_of_the_harmonic_series/not_convergent_harm` (proof line 24)
  - Proof <code>by (simp only: dist_norm embed \&lt;leftarrow&gt; of_real_diff norm_of_real)</code>

Undefined method: "nlinarith" (line 14)

- `078_the_cauchy-schwarz_inequality/norm_lt_square` (proof line 14)
  - Proof <code>using a sq by nlinarith</code>

Outer syntax error (line 5): proposition expected,

- `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` (proof line 2)
  - Proof <code>have TS: "T \&lt;subseteq&gt; S"</code>

Failed to finish proof (line 29)

- `030_the_ballot_problem/all_countings` (proof line 29)
  - Proof <code>with False show ?thesis by simp</code>

Undefined method: "omega" (line 11)

- `011_the_infinitude_of_primes/prime_factor_nat` (proof line 11)
  - Proof <code>using False less.prems by omega</code>

Undefined fact: "binomial_absorb2" (line 6)

- `077_sum_of_kth_powers/has_field_derivative_bernpoly` (proof line 6)
  - Proof <code>using binomial_absorb2[of "Suc n" k] that by simp</code>

Failed to apply initial proof method (line 7)

- `013_polyhedron_formula/Euler_characteristic_cell_Union` (proof line 7)
  - Proof <code>unfolding hyperplane_cell_def hyperplane_equiv_def by blast</code>

Undefined fact: "Rats_minus" (line 3)

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational` (proof line 1)
  - Proof <code>by (induction e)</code>


## Isabelle proof check · `rejected_proof` (132)

forbidden proof command: I

- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt`
- `098_bertrand_s_postulate/psi_residues_compare_2`
- `098_bertrand_s_postulate/ln_primefact`
- `088_derangements_formula/derangements_formula`
- `070_the_perfect_number_theorem/perfect_number_theorem`
- `076_fourier_series/has_integral_Fejer_kernel_half`
- `098_bertrand_s_postulate/psi_bounds_sustained_induct`
- `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple`
- `076_fourier_series/Riemann_lebesgue_sin_half`
- `084_morley_s_theorem/Morley`
- `098_bertrand_s_postulate/ln_fact_conv_mangoldt`
- `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull`
- `076_fourier_series/has_integral_Fejer_kernel`
- `013_polyhedron_formula/Euler_polyhedral_cone`
- `076_fourier_series/differentiable_Fourier_convergence_periodic`
- `013_polyhedron_formula/Euler_characterstic_lemma`
- `092_pick_s_theorem/pick`
- `005_the_prime_number_theorem/analytic_zeta_derivdiff`
- `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected`
- `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half`
- `089_the_factor_and_remainder_theorems/poly_squarefree_decomp`
- `030_the_ballot_problem/valid_countings`
- `098_bertrand_s_postulate/psi_bounds_induct`
- `076_fourier_series/integral_tweak_ends`
- `076_fourier_series/simple_Fourier_convergence_periodic`
- `076_fourier_series/Riemann_localization`
- `076_fourier_series/Weierstrass_trig_polynomial`
- `098_bertrand_s_postulate/fact_psi_bound_even`
- `005_the_prime_number_theorem/mertens_summable`
- `076_fourier_series/Fourier_series_l2_summable`
- `013_polyhedron_formula/Euler_Poincare_lemma`
- `076_fourier_series/Riemann_lebesgue_sin`
- `013_polyhedron_formula/Euler_relation`
- `076_fourier_series/Fourier_Dini_test`
- `094_the_law_of_cosines/sine_law_triangle`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma`
- `076_fourier_series/orthonormal_optimal_partial_sum`
- `036_brouwer_fixed_point_theorem/retract_of_simply_connected`
- `098_bertrand_s_postulate/psi_sqrt`
- `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared`
- `098_bertrand_s_postulate/psi_bounds_ln_fact`
- `076_fourier_series/Fourier_coefficient_add`
- `076_fourier_series/Fourier_sum_limit_pair`
- `076_fourier_series/Fourier_sum_offset_unpaired`
- `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing`
- `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv`
- `098_bertrand_s_postulate/psi_ubound_log`
- `098_bertrand_s_postulate/psi_split`
- `076_fourier_series/Hoelder_Fourier_convergence_periodic`
- `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half`
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant`
- `049_the_cayley-hamilton_theorem/Cayley_Hamilton`
- `009_the_area_of_a_circle/circle_area`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel`
- `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel`
- `098_bertrand_s_postulate/fact_psi_bound_odd`
- `036_brouwer_fixed_point_theorem/retract_of_locally_connected`
- `076_fourier_series/Fourier_sum_limit_sine_part`
- `076_fourier_series/Fejer_kernel_continuous_strong`
- `076_fourier_series/Riemann_lebesgue_cos`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational`
- `019_four_squares_theorem/sum_of_four_squares`
- `076_fourier_series/Fourier_sum_offset`
- `076_fourier_series/absolutely_integrable_mult_Fejer_kernel`
- `076_fourier_series/Lipschitz_Fourier_convergence_periodic`
- `076_fourier_series/orthonormal_system_trigonometric_set`
- `076_fourier_series/square_integrable_approximate_continuous_ends`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part`
- `098_bertrand_s_postulate/psi_theta`
- `077_sum_of_kth_powers/diff_bernpoly`
- `098_bertrand_s_postulate/psi_ubound_3_2`
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic`
- `077_sum_of_kth_powers/sum_of_powers`
- `076_fourier_series/Fourier_series_l2`
- `076_fourier_series/Riemann_localization_integral_range_half`
- `089_the_factor_and_remainder_theorems/pderiv_mult`
- `076_fourier_series/Fourier_Fejer_Cesaro_summable`
- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy`
- `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous`
- `098_bertrand_s_postulate/psi_residues_compare`
- `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle`
- `065_isosceles_triangle_theorem/isosceles_triangle_converse`
- `013_polyhedron_formula/Euler_characterstic_invariant`
- `036_brouwer_fixed_point_theorem/rel_boundary_retract_of_punctured_affine_hull`
- `076_fourier_series/Fourier_sum_0_integral`
- `076_fourier_series/Weierstrass_l2_trigonometric_set`
- `040_minkowski_s_fundamental_theorem/minkowski`
- `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel`
- `040_minkowski_s_fundamental_theorem/blichfeldt`
- `070_the_perfect_number_theorem/Euclid_book9_prop36`
- `076_fourier_series/Fourier_series_l2_summable_strong`
- `098_bertrand_s_postulate/psi_double_lemma`
- `013_polyhedron_formula/Euler_Poincare_full`
- `076_fourier_series/trigonometric_set_mul_integrable`
- `098_bertrand_s_postulate/psi_bounds_sustained`
- `100_descartes_rule_of_signs/odd_coeff_sign_changes_imp_pos_roots`
- `100_descartes_rule_of_signs/descartes_sign_rule`
- `076_fourier_series/Riemann_localization_integral_range`
- `005_the_prime_number_theorem/Mertens_convergent`
- `098_bertrand_s_postulate/theta_double_lemma`
- `098_bertrand_s_postulate/ln_fact_diff_bounds`
- `098_bertrand_s_postulate/fact_psi_bound_2_3`
- `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half`
- `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order`
- `076_fourier_series/bi_differentiable_Fourier_convergence_periodic`
- `030_the_ballot_problem/main_real`
- `036_brouwer_fixed_point_theorem/no_retraction_cball`
- `098_bertrand_s_postulate/fact_expand_psi`
- `098_bertrand_s_postulate/bertrand`
- `015_the_fundamental_theorem_of_integral_calculus/rsum_bound`
- `100_descartes_rule_of_signs/arthan`
- `076_fourier_series/Riemann_lebesgue_square_integrable`
- `076_fourier_series/Weierstrass_l2_trig_polynomial`
- `089_the_factor_and_remainder_theorems/rsquarefree_roots`
- `036_brouwer_fixed_point_theorem/frontier_subset_retraction`
- `040_minkowski_s_fundamental_theorem/minkowski_compact`
- `007_law_of_quadratic_reciprocity/Quadratic_Reciprocity_int`
- `076_fourier_series/Fourier_series_square_summable`
- `036_brouwer_fixed_point_theorem/contractible_sphere`
- `076_fourier_series/Fourier_coefficient_diff`
- `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges`
- `076_fourier_series/Riemann_lebesgue`
- `013_polyhedron_formula/Euler_poincare_special`
- `009_the_area_of_a_circle/sphere_volume`
- `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube`
- `036_brouwer_fixed_point_theorem/connected_sphere_gen`
- `076_fourier_series/Fourier_offset_term`
- `005_the_prime_number_theorem/analytic_newman_variant`
- `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma`
- `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex`

forbidden proof command: (

- `076_fourier_series/Fourier_coefficient_const`


## Isabelle proof check · `timeout` (5)

native operation timed out

- `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` (proof line 23)
  - Proof <code>using C reconstruct by blast</code>
- `089_the_factor_and_remainder_theorems/order_pderiv2` (proof line 1)
  - Proof <code>by (metis Suc_diff_1 Suc_pred' not0_implies_Suc order_pderiv pderiv_0)</code>
- `013_polyhedron_formula/cell_subset_cellcomplex` (proof line 3)
  - Proof <code>by blast</code>
- `098_bertrand_s_postulate/overpower_lemma` (proof line 4)
  - Proof <code>by (intro DERIV_nonneg_imp_nondecreasing) auto</code>
- `013_polyhedron_formula/hyperplane_cellcomplex_diff` (proof line 8)
  - Proof <code>by blast</code>


## Proof refused by the safety guard · `rejected_proof` (4)

proof contains admission or forbidden command: definition

- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null`
- `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial`

proof contains admission or forbidden command: syntax

- `030_the_ballot_problem/valid_countings_Suc_Suc`

proof contains admission or forbidden command: lemma

- `036_brouwer_fixed_point_theorem/deformation_retract`


## Isabelle proof check · `incomplete_proof` (1)

selected target did not finish its own proof

- `076_fourier_series/Riemann_localization_integral`


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/atp-p2`.
