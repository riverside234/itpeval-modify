# hundred-theorems · atp · no search

Model **gpt-6.1-terra** · Thinking level **medium**

Seed **42** · **325/325** sampled · Sample `29e4e3e4ac8c` · Elapsed time **1758.0 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **49/325 (15.1%)** · Failed **276** · Blocked before the request **0**

Files passed **2/35 (5.7%)** · A file passes only if all theorems sampled from it pass.

Isabelle runs each proof as it stands, in the original context and against the reference statement. A pass proves the reference theorem.

| Failure category | Targets |
|---|---:|
| rejected_proof | 136 |
| proof_step_failure | 134 |
| timeout | 5 |
| incomplete_proof | 1 |

[Failure summary](failure/hundred-theorems-n325-seed-42-atp-p2.md)

## Work this invocation

- Reused 0 contexts, 0 proofs and 0 Isabelle results. Checked 321 proofs.
- Proof model `gpt-6.1-terra` (api, medium, Batch API)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Proof | 325 | 105,070 | 0 | 478,820 | 325/325 |

Median per target for new work — Isabelle check 27.7 s.

- Schedule **staged** with a shared limit of 60 workers
- Isabelle context worker limit 29
- Proof prompt `direct_proof_p2`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `003_the_denumerability_of_the_rational_numbers` | 1/1 | Pass |
| `005_the_prime_number_theorem` | 0/7 | Fail |
| `007_law_of_quadratic_reciprocity` | 0/1 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 2/20 | Fail |
| `009_the_area_of_a_circle` | 0/2 | Fail |
| `011_the_infinitude_of_primes` | 5/18 | Fail |
| `013_polyhedron_formula` | 20/51 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 3/7 | Fail |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n` | 0/2 | Fail |
| `019_four_squares_theorem` | 0/1 | Fail |
| `022_the_non-denumerability_of_the_continuum` | 0/1 | Fail |
| `027_sum_of_the_angles_of_a_triangle` | 0/2 | Fail |
| `030_the_ballot_problem` | 0/4 | Fail |
| `034_divergence_of_the_harmonic_series` | 0/1 | Fail |
| `036_brouwer_fixed_point_theorem` | 0/26 | Fail |
| `038_arithmetic_mean___geometric_mean` | 0/1 | Fail |
| `040_minkowski_s_fundamental_theorem` | 0/3 | Fail |
| `049_the_cayley-hamilton_theorem` | 0/1 | Fail |
| `055_product_of_segments_of_chords` | 0/1 | Fail |
| `065_isosceles_triangle_theorem` | 0/2 | Fail |
| `067_e_is_transcendental` | 0/1 | Fail |
| `070_the_perfect_number_theorem` | 0/2 | Fail |
| `076_fourier_series` | 2/72 | Fail |
| `077_sum_of_kth_powers` | 2/6 | Fail |
| `078_the_cauchy-schwarz_inequality` | 4/17 | Fail |
| `081_divergence_of_the_prime_reciprocal_series` | 0/1 | Fail |
| `083_the_friendship_theorem` | 1/1 | Pass |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 0/3 | Fail |
| `089_the_factor_and_remainder_theorems` | 4/29 | Fail |
| `092_pick_s_theorem` | 0/1 | Fail |
| `094_the_law_of_cosines` | 0/2 | Fail |
| `095_ptolemy_s_theorem` | 0/1 | Fail |
| `098_bertrand_s_postulate` | 3/29 | Fail |
| `100_descartes_rule_of_signs` | 2/7 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Outcome | Proof | Isabelle check |
|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare_2` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/ln_primefact` | Fail (`rejected_proof`) | new | new |
| `088_derangements_formula/derangements_formula` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | Fail (`proof_step_failure`) | new | new |
| `070_the_perfect_number_theorem/perfect_number_theorem` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel_half` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | Pass | new | new |
| `077_sum_of_kth_powers/integrals_eq` | Pass | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/orthonormal_partial_sum_diff` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Riemann_lebesgue_sin_half` | Fail (`rejected_proof`) | new | new |
| `094_the_law_of_cosines/cosine_law_triangle` | Fail (`proof_step_failure`) | new | new |
| `084_morley_s_theorem/Morley` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | Pass | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | Pass | new | new |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_polyhedral_cone` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_add` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_fact` | Pass | new | new |
| `013_polyhedron_formula/Euler_characterstic_lemma` | Fail (`rejected_proof`) | new | new |
| `092_pick_s_theorem/pick` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/square_integrable_trigonometric_set` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton` | Fail (`proof_step_failure`) | new | new |
| `077_sum_of_kth_powers/sum_diff` | Pass | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Union_hyperplane_cells` | Fail (`proof_step_failure`) | new | new |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | Fail (`rejected_proof`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | Pass | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | Fail (`proof_step_failure`) | new | new |
| `055_product_of_segments_of_chords/product_of_chord_segments` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | Fail (`rejected_proof`) | new | new |
| `030_the_ballot_problem/valid_countings` | Fail (`rejected_proof`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | Pass | new | new |
| `098_bertrand_s_postulate/psi_bounds_induct` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/integral_tweak_ends` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/simple_Fourier_convergence_periodic` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Weierstrass_trig_polynomial` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | Pass | new | new |
| `013_polyhedron_formula/finite_hyperplane_cells` | Pass | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_even` | Fail (`rejected_proof`) | new | new |
| `005_the_prime_number_theorem/mertens_summable` | Fail (`rejected_proof`) | new | new |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | Fail (`rejected_proof`) | new | — |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | Fail (`proof_step_failure`) | new | new |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_series_l2_summable` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | Pass | new | new |
| `088_derangements_formula/card_derangements` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel_pos_le` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_Poincare_lemma` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Riemann_lebesgue_sin` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_0` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | Pass | new | new |
| `013_polyhedron_formula/Euler_relation` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_Dini_test` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | Pass | new | new |
| `011_the_infinitude_of_primes/prime_odd_nat` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | Pass | new | new |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | Pass | new | new |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_equiv_Un` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | Fail (`proof_step_failure`) | new | new |
| `094_the_law_of_cosines/sine_law_triangle` | Fail (`rejected_proof`) | new | new |
| `083_the_friendship_theorem/even_card_set` | Pass | new | new |
| `076_fourier_series/trigonometric_set_even` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/orthonormal_optimal_partial_sum` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` | Fail (`timeout`) | new | new |
| `098_bertrand_s_postulate/psi_sqrt` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/Euler_characteristic` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_ln_fact` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_coefficient_add` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/power2_norm_eq_inner` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_pair` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_offset_unpaired` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_convex` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_set_has_max` | Pass | new | new |
| `005_the_prime_number_theorem/prime_number_theorem'''` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_empty` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/floor_half_interval` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_isCont` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_log` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_split` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Hoelder_Fourier_convergence_periodic` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` | Fail (`rejected_proof`) | new | new |
| `100_descartes_rule_of_signs/sign_changes_decompose` | Fail (`proof_step_failure`) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | Fail (`rejected_proof`) | new | new |
| `049_the_cayley-hamilton_theorem/Cayley_Hamilton` | Fail (`rejected_proof`) | new | new |
| `009_the_area_of_a_circle/circle_area` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_odd` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_connected` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_limit_sine_part` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fejer_kernel_continuous_strong` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton_cases` | Pass | new | new |
| `076_fourier_series/Fourier_sum_0_integrals` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Riemann_lebesgue_cos` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/bezout_gcd_nat` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Int` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell` | Pass | new | new |
| `019_four_squares_theorem/sum_of_four_squares` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_offset` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Lipschitz_Fourier_convergence_periodic` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` | Fail (`rejected_proof`) | new | — |
| `076_fourier_series/orthonormal_system_trigonometric_set` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Union` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/order_mult` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/square_integrable_approximate_continuous_ends` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` | Fail (`rejected_proof`) | new | new |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | Pass | new | new |
| `067_e_is_transcendental/e_transcendental_real` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_theta` | Fail (`rejected_proof`) | new | new |
| `077_sum_of_kth_powers/diff_bernpoly` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_3_2` | Fail (`rejected_proof`) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_UNIV` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/order_pderiv2` | Fail (`timeout`) | new | new |
| `076_fourier_series/Dirichlet_kernel_minus` | Pass | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` | Fail (`proof_step_failure`) | new | new |
| `077_sum_of_kth_powers/sum_of_powers` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Un` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_power` | Pass | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle` | Fail (`proof_step_failure`) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_lemma` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_series_l2` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range_half` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_mult` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/bigger_prime` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/cell_subset_cellcomplex` | Fail (`timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_trans` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/order_unique_lemma` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_ge_square` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` | Fail (`proof_step_failure`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` | Fail (`rejected_proof`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/prime_power_mult_nat` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_coefficient_const` | Fail (`rejected_proof`) | new | new |
| `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` | Fail (`rejected_proof`) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_theorem` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_expansion_cutoff` | Pass | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle_converse` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/Euler_characterstic_invariant` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/rel_boundary_retract_of_punctured_affine_hull` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_sum_0_integral` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Weierstrass_l2_trigonometric_set` | Fail (`rejected_proof`) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/upmost_radical_sqrt2` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/integrable_cos_cx` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/overpower_lemma` | Fail (`timeout`) | new | new |
| `076_fourier_series/trigonometric_set` | Fail (`proof_step_failure`) | new | new |
| `027_sum_of_the_angles_of_a_triangle/Pythagoras` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel` | Fail (`rejected_proof`) | new | new |
| `040_minkowski_s_fundamental_theorem/blichfeldt` | Fail (`rejected_proof`) | new | new |
| `070_the_perfect_number_theorem/Euclid_book9_prop36` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_series_l2_summable_strong` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Dirichlet_kernel_cosine_sum` | Fail (`proof_step_failure`) | new | new |
| `088_derangements_formula/count_derangements` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_contractible` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_double_lemma` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous_strong` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_Poincare_full` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/next_prime_bound` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_differentiable` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/trigonometric_set_mul_integrable` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/divides_primepow_nat` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_pos` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` | Fail (`proof_step_failure`) | new | new |
| `100_descartes_rule_of_signs/odd_coeff_sign_changes_imp_pos_roots` | Fail (`rejected_proof`) | new | new |
| `100_descartes_rule_of_signs/descartes_sign_rule` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_lt` | Fail (`proof_step_failure`) | new | new |
| `022_the_non-denumerability_of_the_continuum/uncountable_UNIV_real` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_refl` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_DERIV` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_gt_square` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/path_connected_sphere_gen` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel_continuous` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_0_explicit` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/not_hyperplane_cell_empty` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/order_decomp` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_roots_finite` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_square` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/integrable_sin_cx` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_mult` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range` | Fail (`rejected_proof`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_null` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_diff` | Fail (`timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_add` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_smult` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_left` | Pass | new | new |
| `013_polyhedron_formula/Euler_characteristic_empty` | Pass | new | new |
| `005_the_prime_number_theorem/Mertens_convergent` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_eq_0_iff_dvd` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_1` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/coprime_bezout_strong` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_MVT` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Dirichlet_kernel_0` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/theta_double_lemma` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_mono` | Pass | new | new |
| `076_fourier_series/orthonormal_system_l2norm` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_minus` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_fact_diff_bounds` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/order_divides` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/finite_hyperplane_cellcomplexes` | Fail (`proof_step_failure`) | new | new |
| `100_descartes_rule_of_signs/sign_changes_singleton` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cell_Inter` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_mono` | Fail (`proof_step_failure`) | new | new |
| `095_ptolemy_s_theorem/ptolemy` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_equation` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopic_into_retract` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_2_3` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_sym` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_neg` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/bi_differentiable_Fourier_convergence_periodic` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/cosine_sum_lemma` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/sqrt_roots` | Fail (`proof_step_failure`) | new | new |
| `030_the_ballot_problem/main_real` | Fail (`rejected_proof`) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm_neg` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/no_retraction_cball` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/chinese_remainder` | Fail (`proof_step_failure`) | new | new |
| `077_sum_of_kth_powers/sum_binomial_times_bernoulli` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cells_distinct_lemma` | Pass | new | new |
| `011_the_infinitude_of_primes/prime_dvd_fact_iff` | Fail (`proof_step_failure`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_diff_bound` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/fact_expand_psi` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/bertrand` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cell` | Fail (`proof_step_failure`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_bound` | Fail (`rejected_proof`) | new | new |
| `100_descartes_rule_of_signs/arthan` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Riemann_lebesgue_square_integrable` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells_eq` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cell_relative_interior` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cellcomplex_empty` | Pass | new | new |
| `076_fourier_series/Weierstrass_l2_trig_polynomial` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/primes_infinite` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/rsquarefree_roots` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Riemann_localization_integral` | Fail (`incomplete_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Un` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/frontier_subset_retraction` | Fail (`rejected_proof`) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski_compact` | Fail (`rejected_proof`) | new | new |
| `007_law_of_quadratic_reciprocity/Quadratic_Reciprocity_int` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_series_square_summable` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/order` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/contractible_sphere` | Fail (`rejected_proof`) | new | new |
| `034_divergence_of_the_harmonic_series/not_convergent_harm` | Fail (`proof_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_lt_square` | Fail (`proof_step_failure`) | new | new |
| `076_fourier_series/Fourier_coefficient_diff` | Fail (`rejected_proof`) | new | new |
| `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Riemann_lebesgue` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/Euler_poincare_special` | Fail (`rejected_proof`) | new | new |
| `009_the_area_of_a_circle/sphere_volume` | Fail (`rejected_proof`) | new | new |
| `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Bessel_inequality` | Fail (`proof_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/connected_sphere_gen` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/pairwise_disjoint_hyperplane_cells` | Pass | new | new |
| `011_the_infinitude_of_primes/two_is_prime_nat` | Pass | new | new |
| `076_fourier_series/Fourier_offset_term` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` | Fail (`proof_step_failure`) | new | new |
| `030_the_ballot_problem/all_countings` | Fail (`proof_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_factor_nat` | Fail (`proof_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/order_root` | Fail (`proof_step_failure`) | new | new |
| `077_sum_of_kth_powers/has_field_derivative_bernpoly` | Fail (`proof_step_failure`) | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cellcomplexes` | Fail (`proof_step_failure`) | new | new |
| `005_the_prime_number_theorem/analytic_newman_variant` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cell_Union` | Fail (`proof_step_failure`) | new | new |
| `098_bertrand_s_postulate/sum_expand_lemma` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational` | Fail (`proof_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex` | Fail (`rejected_proof`) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/atp-p2`.
