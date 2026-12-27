# hundred-theorems · dsp · native search

Model **gpt-6.1-terra** · Thinking level **medium**

Seed **42** · **325/325** sampled · Sample `29e4e3e4ac8c` · Elapsed time **3610.2 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **116/325 (35.7%)** · Failed **209** · Blocked before Sketch **0**

Files passed **3/35 (8.6%)** · A file passes only if all theorems sampled from it pass.

| Failure category | Targets |
|---|---:|
| hammer_timeout | 139 |
| sketch_error | 48 |
| sketch_step_failure | 22 |

[Failure summary](failure/hundred-theorems-n325-seed-42-dsp.md)

## Work this invocation

- Reused 324 contexts, 0 Drafts, 0 Sketches and 0 proof results. Checked 277 Sketches.
- Draft and Sketch model `gpt-6.1-terra` (api, medium, concurrency 20)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Draft | 325 | 220,066 | 0 | 209,549 | 325/325 |
| Sketch | 325 | 708,785 | 0 | 331,737 | 325/325 |

Median per target for new work — Draft 7.5 s, Sketch 12.8 s, verification including completion 200.7 s.

- Schedule **overlap** with a shared limit of 60 workers
- Isabelle context worker limit 25
- Isabelle proof worker limit 24
- Draft prompt `dsp_draft_p1`
- Sketch prompt `dsp_sketch_p1`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `003_the_denumerability_of_the_rational_numbers` | 0/1 | Fail |
| `005_the_prime_number_theorem` | 0/7 | Fail |
| `007_law_of_quadratic_reciprocity` | 0/1 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 6/20 | Fail |
| `009_the_area_of_a_circle` | 0/2 | Fail |
| `011_the_infinitude_of_primes` | 12/18 | Fail |
| `013_polyhedron_formula` | 23/51 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 4/7 | Fail |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n` | 0/2 | Fail |
| `019_four_squares_theorem` | 0/1 | Fail |
| `022_the_non-denumerability_of_the_continuum` | 1/1 | Pass |
| `027_sum_of_the_angles_of_a_triangle` | 1/2 | Fail |
| `030_the_ballot_problem` | 0/4 | Fail |
| `034_divergence_of_the_harmonic_series` | 0/1 | Fail |
| `036_brouwer_fixed_point_theorem` | 7/26 | Fail |
| `038_arithmetic_mean___geometric_mean` | 0/1 | Fail |
| `040_minkowski_s_fundamental_theorem` | 0/3 | Fail |
| `049_the_cayley-hamilton_theorem` | 0/1 | Fail |
| `055_product_of_segments_of_chords` | 1/1 | Pass |
| `065_isosceles_triangle_theorem` | 2/2 | Pass |
| `067_e_is_transcendental` | 0/1 | Fail |
| `070_the_perfect_number_theorem` | 0/2 | Fail |
| `076_fourier_series` | 13/72 | Fail |
| `077_sum_of_kth_powers` | 3/6 | Fail |
| `078_the_cauchy-schwarz_inequality` | 14/17 | Fail |
| `081_divergence_of_the_prime_reciprocal_series` | 0/1 | Fail |
| `083_the_friendship_theorem` | 0/1 | Fail |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 0/3 | Fail |
| `089_the_factor_and_remainder_theorems` | 19/29 | Fail |
| `092_pick_s_theorem` | 0/1 | Fail |
| `094_the_law_of_cosines` | 1/2 | Fail |
| `095_ptolemy_s_theorem` | 0/1 | Fail |
| `098_bertrand_s_postulate` | 5/29 | Fail |
| `100_descartes_rule_of_signs` | 4/7 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Baseline | Final outcome | Sketch | Verification |
|---|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | — | Fail (`sketch_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare_2` | — | Fail (`sketch_error`) | new | — |
| `098_bertrand_s_postulate/ln_primefact` | — | Fail (`hammer_timeout`) | new | new |
| `088_derangements_formula/derangements_formula` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/perfect_number_theorem` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/has_integral_Fejer_kernel_half` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/integrals_eq` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/orthonormal_partial_sum_diff` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_lebesgue_sin_half` | — | Fail (`hammer_timeout`) | new | new |
| `094_the_law_of_cosines/cosine_law_triangle` | — | Pass (native) | new | new |
| `084_morley_s_theorem/Morley` | — | Fail (`sketch_error`) | new | — |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/has_integral_Fejer_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_polyhedral_cone` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_add` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characterstic_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `092_pick_s_theorem/pick` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/square_integrable_trigonometric_set` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton` | — | Fail (`hammer_timeout`) | new | new |
| `077_sum_of_kth_powers/sum_diff` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/Union_hyperplane_cells` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | — | Fail (`hammer_timeout`) | new | new |
| `055_product_of_segments_of_chords/product_of_chord_segments` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | — | Fail (`hammer_timeout`) | new | new |
| `030_the_ballot_problem/valid_countings` | — | Fail (`sketch_error`) | new | — |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_induct` | — | Fail (`sketch_error`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/integral_tweak_ends` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/simple_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_localization` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Weierstrass_trig_polynomial` | — | Fail (`sketch_error`) | new | — |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_hyperplane_cells` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_even` | — | Fail (`hammer_timeout`) | new | new |
| `005_the_prime_number_theorem/mertens_summable` | — | Fail (`sketch_error`) | new | — |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_series_l2_summable` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | — | Pass (native) | new | new |
| `088_derangements_formula/card_derangements` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fejer_kernel_pos_le` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_Poincare_lemma` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Riemann_lebesgue_sin` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_0` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_relation` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_Dini_test` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_odd_nat` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | — | Pass (native) | new | new |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_Un` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | — | Fail (`sketch_step_failure`) | new | new |
| `094_the_law_of_cosines/sine_law_triangle` | — | Fail (`hammer_timeout`) | new | new |
| `083_the_friendship_theorem/even_card_set` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/trigonometric_set_even` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/orthonormal_optimal_partial_sum` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | — | Fail (`sketch_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_sqrt` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_characteristic` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_ln_fact` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_coefficient_add` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/power2_norm_eq_inner` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_pair` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_offset_unpaired` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_convex` | — | Fail (`sketch_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_set_has_max` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/prime_number_theorem'''` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_empty` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/floor_half_interval` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fejer_kernel` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_isCont` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_ubound_log` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_split` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Hoelder_Fourier_convergence_periodic` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` | — | Fail (`hammer_timeout`) | new | new |
| `100_descartes_rule_of_signs/sign_changes_decompose` | — | Pass (native) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | — | Fail (`hammer_timeout`) | new | new |
| `049_the_cayley-hamilton_theorem/Cayley_Hamilton` | — | Fail (`sketch_error`) | new | — |
| `009_the_area_of_a_circle/circle_area` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_odd` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_connected` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_sine_part` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fejer_kernel_continuous_strong` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton_cases` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_0_integrals` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Riemann_lebesgue_cos` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | — | Fail (`sketch_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational` | — | Fail (`sketch_error`) | new | — |
| `011_the_infinitude_of_primes/bezout_gcd_nat` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Int` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell` | — | Pass (native) | new | new |
| `019_four_squares_theorem/sum_of_four_squares` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fourier_sum_offset` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Lipschitz_Fourier_convergence_periodic` | — | Fail (`sketch_error`) | new | — |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` | — | Pass (native) | new | new |
| `076_fourier_series/orthonormal_system_trigonometric_set` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Union` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/order_mult` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/square_integrable_approximate_continuous_ends` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` | — | Fail (`sketch_error`) | new | — |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | — | Fail (`hammer_timeout`) | new | new |
| `067_e_is_transcendental/e_transcendental_real` | — | Fail (`sketch_error`) | new | — |
| `098_bertrand_s_postulate/psi_theta` | — | Fail (`hammer_timeout`) | new | new |
| `077_sum_of_kth_powers/diff_bernpoly` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_3_2` | — | Fail (`sketch_error`) | new | — |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_UNIV` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_pderiv2` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_minus` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` | — | Fail (`sketch_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/sum_of_powers` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Un` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_power` | — | Pass (native) | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_series_l2` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range_half` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_mult` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/bigger_prime` | — | Pass (native) | new | new |
| `013_polyhedron_formula/cell_subset_cellcomplex` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_trans` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_unique_lemma` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_ge_square` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` | — | Fail (`sketch_error`) | new | — |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_power_mult_nat` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Fourier_coefficient_const` | — | Fail (`hammer_timeout`) | new | new |
| `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` | — | Fail (`hammer_timeout`) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_theorem` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_expansion_cutoff` | — | Pass (native) | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle_converse` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characterstic_invariant` | — | Fail (`sketch_error`) | new | — |
| `036_brouwer_fixed_point_theorem/rel_boundary_retract_of_punctured_affine_hull` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fourier_sum_0_integral` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Weierstrass_l2_trigonometric_set` | — | Fail (`hammer_timeout`) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/upmost_radical_sqrt2` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/integrable_cos_cx` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/overpower_lemma` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set` | — | Pass (native) | new | new |
| `027_sum_of_the_angles_of_a_triangle/Pythagoras` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `040_minkowski_s_fundamental_theorem/blichfeldt` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/Euclid_book9_prop36` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_series_l2_summable_strong` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Dirichlet_kernel_cosine_sum` | — | Pass (native) | new | new |
| `088_derangements_formula/count_derangements` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_contractible` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_double_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous_strong` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_Poincare_full` | — | Fail (`sketch_error`) | new | — |
| `011_the_infinitude_of_primes/next_prime_bound` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_differentiable` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/trigonometric_set_mul_integrable` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/divides_primepow_nat` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained` | — | Fail (`sketch_error`) | new | — |
| `098_bertrand_s_postulate/psi_pos` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` | — | Fail (`hammer_timeout`) | new | new |
| `100_descartes_rule_of_signs/odd_coeff_sign_changes_imp_pos_roots` | — | Fail (`hammer_timeout`) | new | new |
| `100_descartes_rule_of_signs/descartes_sign_rule` | — | Fail (`sketch_error`) | new | — |
| `078_the_cauchy-schwarz_inequality/norm_lt` | — | Pass (native) | new | new |
| `022_the_non-denumerability_of_the_continuum/uncountable_UNIV_real` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_refl` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_DERIV` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_gt_square` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/path_connected_sphere_gen` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Fejer_kernel_continuous` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_0_explicit` | — | Pass (native) | new | new |
| `013_polyhedron_formula/not_hyperplane_cell_empty` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_decomp` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_roots_finite` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_square` | — | Pass (native) | new | new |
| `076_fourier_series/integrable_sin_cx` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_mult` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_null` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_diff` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_add` | — | Fail (`sketch_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_smult` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_left` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_empty` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/Mertens_convergent` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_eq_0_iff_dvd` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_1` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/coprime_bezout_strong` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_MVT` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Dirichlet_kernel_0` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/theta_double_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_mono` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/orthonormal_system_l2norm` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_minus` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact_diff_bounds` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/order_divides` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_hyperplane_cellcomplexes` | — | Fail (`sketch_error`) | new | — |
| `100_descartes_rule_of_signs/sign_changes_singleton` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Inter` | — | Pass (native) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_mono` | — | Fail (`hammer_timeout`) | new | new |
| `095_ptolemy_s_theorem/ptolemy` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_equation` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/homotopic_into_retract` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_2_3` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_sym` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half` | — | Fail (`sketch_error`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_IVT_neg` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/bi_differentiable_Fourier_convergence_periodic` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/cosine_sum_lemma` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/sqrt_roots` | — | Pass (native) | new | new |
| `030_the_ballot_problem/main_real` | — | Fail (`sketch_error`) | new | — |
| `078_the_cauchy-schwarz_inequality/dot_norm_neg` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/no_retraction_cball` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/chinese_remainder` | — | Fail (`hammer_timeout`) | new | new |
| `077_sum_of_kth_powers/sum_binomial_times_bernoulli` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cells_distinct_lemma` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_dvd_fact_iff` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_diff_bound` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/fact_expand_psi` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/bertrand` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cell` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_bound` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/arthan` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_lebesgue_square_integrable` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells_eq` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relative_interior` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_empty` | — | Pass (native) | new | new |
| `076_fourier_series/Weierstrass_l2_trig_polynomial` | — | Fail (`sketch_error`) | new | — |
| `011_the_infinitude_of_primes/primes_infinite` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/rsquarefree_roots` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_localization_integral` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Un` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/frontier_subset_retraction` | — | Fail (`hammer_timeout`) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski_compact` | — | Fail (`sketch_error`) | new | — |
| `007_law_of_quadratic_reciprocity/Quadratic_Reciprocity_int` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_series_square_summable` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order` | — | Fail (`sketch_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/contractible_sphere` | — | Fail (`hammer_timeout`) | new | new |
| `034_divergence_of_the_harmonic_series/not_convergent_harm` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_lt_square` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_coefficient_diff` | — | Fail (`hammer_timeout`) | new | new |
| `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_lebesgue` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_poincare_special` | — | Fail (`hammer_timeout`) | new | new |
| `009_the_area_of_a_circle/sphere_volume` | — | Fail (`hammer_timeout`) | new | new |
| `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube` | — | Fail (`sketch_error`) | new | — |
| `076_fourier_series/Bessel_inequality` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/connected_sphere_gen` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/pairwise_disjoint_hyperplane_cells` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/two_is_prime_nat` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_offset_term` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` | — | Fail (`sketch_step_failure`) | new | new |
| `030_the_ballot_problem/all_countings` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/prime_factor_nat` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_root` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/has_field_derivative_bernpoly` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cellcomplexes` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/analytic_newman_variant` | — | Fail (`sketch_error`) | new | — |
| `013_polyhedron_formula/Euler_characteristic_cell_Union` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/sum_expand_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` | — | Fail (`sketch_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex` | — | Fail (`sketch_error`) | new | — |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/dsp`.
