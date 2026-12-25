# hundred-theorems · expand · native search

Model **gpt-6.1-terra** · Thinking level **medium**

Seed **42** · **325/325** sampled · Sample `29e4e3e4ac8c` · Elapsed time **1457.7 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **254/325 (78.2%)** · Failed **71** · Blocked before Sketch **0**

Files passed **16/35 (45.7%)** · A file passes only if all theorems sampled from it pass.

| Failure category | Targets |
|---|---:|
| hammer_timeout | 52 |
| sketch_step_failure | 19 |

[Failure summary](failure/hundred-theorems-n325-seed-42-expand.md)

## Work this invocation

- Reused 181 contexts, 181 Sketches and 181 proof results. Checked 144 Sketches.
- Sketch model `gpt-6.1-terra` (api, medium, concurrency 20)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Sketch | 144 | 811,869 | 314,352 | 183,907 | 144/144 |

Median per target for new work — Sketch 29.6 s, verification including completion 46.6 s.

- Schedule **overlap** with a shared limit of 60 workers
- Isabelle context worker limit 32
- Isabelle proof worker limit 32
- Sketch prompt `hundred_theorems_dsp_isabelle2026_direct_p14_expand_p5`
- Source helper proofs 972 across 280 targets

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `003_the_denumerability_of_the_rational_numbers` | 1/1 | Pass |
| `005_the_prime_number_theorem` | 2/7 | Fail |
| `007_law_of_quadratic_reciprocity` | 1/1 | Pass |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 17/20 | Fail |
| `009_the_area_of_a_circle` | 2/2 | Pass |
| `011_the_infinitude_of_primes` | 16/18 | Fail |
| `013_polyhedron_formula` | 42/51 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 5/7 | Fail |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n` | 1/2 | Fail |
| `019_four_squares_theorem` | 1/1 | Pass |
| `022_the_non-denumerability_of_the_continuum` | 1/1 | Pass |
| `027_sum_of_the_angles_of_a_triangle` | 1/2 | Fail |
| `030_the_ballot_problem` | 1/4 | Fail |
| `034_divergence_of_the_harmonic_series` | 0/1 | Fail |
| `036_brouwer_fixed_point_theorem` | 15/26 | Fail |
| `038_arithmetic_mean___geometric_mean` | 1/1 | Pass |
| `040_minkowski_s_fundamental_theorem` | 0/3 | Fail |
| `049_the_cayley-hamilton_theorem` | 0/1 | Fail |
| `055_product_of_segments_of_chords` | 1/1 | Pass |
| `065_isosceles_triangle_theorem` | 2/2 | Pass |
| `067_e_is_transcendental` | 1/1 | Pass |
| `070_the_perfect_number_theorem` | 2/2 | Pass |
| `076_fourier_series` | 56/72 | Fail |
| `077_sum_of_kth_powers` | 6/6 | Pass |
| `078_the_cauchy-schwarz_inequality` | 16/17 | Fail |
| `081_divergence_of_the_prime_reciprocal_series` | 1/1 | Pass |
| `083_the_friendship_theorem` | 1/1 | Pass |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 2/3 | Fail |
| `089_the_factor_and_remainder_theorems` | 26/29 | Fail |
| `092_pick_s_theorem` | 1/1 | Pass |
| `094_the_law_of_cosines` | 2/2 | Pass |
| `095_ptolemy_s_theorem` | 1/1 | Pass |
| `098_bertrand_s_postulate` | 24/29 | Fail |
| `100_descartes_rule_of_signs` | 5/7 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Baseline | Final outcome | Sketch | Verification |
|---|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_factorization_nat` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_residues_compare_2` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_primefact` | — | Fail (`hammer_timeout`) | reused | reused |
| `088_derangements_formula/derangements_formula` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/dot_norm` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | — | Pass (native) | reused | reused |
| `070_the_perfect_number_theorem/perfect_number_theorem` | — | Pass (native) | reused | reused |
| `076_fourier_series/has_integral_Fejer_kernel_half` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_power_cancel` | — | Pass (native) | reused | reused |
| `077_sum_of_kth_powers/integrals_eq` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact_bounds` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | — | Fail (`sketch_step_failure`) | reused | reused |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | — | Pass (native) | reused | reused |
| `076_fourier_series/orthonormal_partial_sum_diff` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | — | Pass (native) | reused | reused |
| `076_fourier_series/Riemann_lebesgue_sin_half` | — | Pass (native) | reused | reused |
| `094_the_law_of_cosines/cosine_law_triangle` | — | Pass (native) | reused | reused |
| `084_morley_s_theorem/Morley` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | — | Fail (`sketch_step_failure`) | reused | reused |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | — | Pass (native) | reused | reused |
| `076_fourier_series/has_integral_Fejer_kernel` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/bezout_prime` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | — | Pass (native) | reused | reused |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_polyhedral_cone` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_add` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characterstic_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `092_pick_s_theorem/pick` | — | Pass (native) | reused | reused |
| `076_fourier_series/square_integrable_trigonometric_set` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_singleton` | — | Pass (native) | reused | reused |
| `077_sum_of_kth_powers/sum_diff` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Union_hyperplane_cells` | — | Pass (native) | reused | reused |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | — | Fail (`hammer_timeout`) | reused | reused |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_le` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | — | Pass (native) | reused | reused |
| `055_product_of_segments_of_chords/product_of_chord_segments` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_Int` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | — | Pass (native) | reused | reused |
| `030_the_ballot_problem/valid_countings` | — | Fail (`hammer_timeout`) | reused | reused |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_bounds_induct` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | — | Pass (native) | reused | reused |
| `076_fourier_series/integral_tweak_ends` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/simple_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | reused | reused |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Riemann_localization` | — | Pass (native) | reused | reused |
| `076_fourier_series/Weierstrass_trig_polynomial` | — | Fail (`sketch_step_failure`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | — | Fail (`sketch_step_failure`) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/finite_hyperplane_cells` | — | Fail (`sketch_step_failure`) | reused | reused |
| `098_bertrand_s_postulate/fact_psi_bound_even` | — | Pass (native) | reused | reused |
| `005_the_prime_number_theorem/mertens_summable` | — | Fail (`hammer_timeout`) | reused | reused |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | — | Fail (`sketch_step_failure`) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | — | Pass (native) | reused | reused |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | — | Fail (`sketch_step_failure`) | reused | reused |
| `076_fourier_series/Fourier_series_l2_summable` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_smult` | — | Pass (native) | reused | reused |
| `088_derangements_formula/card_derangements` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fejer_kernel_pos_le` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_Poincare_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Riemann_lebesgue_sin` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_0` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_relation` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fourier_Dini_test` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_odd_nat` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_eq` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_equiv_Un` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | — | Pass (native) | reused | reused |
| `094_the_law_of_cosines/sine_law_triangle` | — | Pass (native) | reused | reused |
| `083_the_friendship_theorem/even_card_set` | — | Pass (native) | reused | reused |
| `076_fourier_series/trigonometric_set_even` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | — | Pass (native) | reused | reused |
| `076_fourier_series/orthonormal_optimal_partial_sum` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_sqrt` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characteristic` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_bounds_ln_fact` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fourier_coefficient_add` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/power2_norm_eq_inner` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_limit_pair` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fourier_sum_offset_unpaired` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_convex` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_set_has_max` | — | Pass (native) | reused | reused |
| `005_the_prime_number_theorem/prime_number_theorem'''` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_empty` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/floor_half_interval` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fejer_kernel` | — | Fail (`hammer_timeout`) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_isCont` | — | Pass (native) | reused | reused |
| `076_fourier_series/Dirichlet_kernel_continuous` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` | — | Fail (`hammer_timeout`) | reused | reused |
| `098_bertrand_s_postulate/psi_ubound_log` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_split` | — | Pass (native) | reused | reused |
| `076_fourier_series/Hoelder_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` | — | Fail (`sketch_step_failure`) | reused | reused |
| `100_descartes_rule_of_signs/sign_changes_decompose` | — | Fail (`hammer_timeout`) | reused | reused |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | — | Pass (native) | reused | reused |
| `049_the_cayley-hamilton_theorem/Cayley_Hamilton` | — | Fail (`hammer_timeout`) | reused | reused |
| `009_the_area_of_a_circle/circle_area` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` | — | Pass (native) | reused | reused |
| `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/fact_psi_bound_odd` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_locally_connected` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_limit_sine_part` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fejer_kernel_continuous_strong` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_singleton_cases` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_0_integrals` | — | Pass (native) | reused | reused |
| `076_fourier_series/Riemann_lebesgue_cos` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/bezout_gcd_nat` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Int` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell` | — | Pass (native) | reused | reused |
| `019_four_squares_theorem/sum_of_four_squares` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_offset` | — | Pass (native) | reused | reused |
| `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` | — | Fail (`sketch_step_failure`) | reused | reused |
| `076_fourier_series/Lipschitz_Fourier_convergence_periodic` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/orthonormal_system_trigonometric_set` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Union` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/order_mult` | — | Pass (native) | reused | reused |
| `076_fourier_series/square_integrable_approximate_continuous_ends` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` | — | Pass (native) | reused | reused |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | — | Pass (native) | reused | reused |
| `067_e_is_transcendental/e_transcendental_real` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_theta` | — | Pass (native) | reused | reused |
| `077_sum_of_kth_powers/diff_bernpoly` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_ubound_3_2` | — | Pass (native) | reused | reused |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_UNIV` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/order_pderiv2` | — | Pass (native) | reused | reused |
| `076_fourier_series/Dirichlet_kernel_minus` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` | — | Pass (native) | reused | reused |
| `077_sum_of_kth_powers/sum_of_powers` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Un` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_power` | — | Pass (native) | reused | reused |
| `065_isosceles_triangle_theorem/isosceles_triangle` | — | Pass (native) | reused | reused |
| `005_the_prime_number_theorem/sum_goestozero_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fourier_series_l2` | — | Pass (native) | reused | reused |
| `076_fourier_series/Riemann_localization_integral_range_half` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_mult` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable` | — | Fail (`hammer_timeout`) | reused | reused |
| `011_the_infinitude_of_primes/bigger_prime` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/cell_subset_cellcomplex` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_equiv_trans` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/order_unique_lemma` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_ge_square` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/in_radicals_smaller_order` | — | Fail (`hammer_timeout`) | reused | reused |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_continuous` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_power_mult_nat` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_coefficient_const` | — | Pass (native) | new | new |
| `027_sum_of_the_angles_of_a_triangle/angle_sum_triangle` | — | Fail (`hammer_timeout`) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_theorem` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_expansion_cutoff` | — | Pass (native) | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle_converse` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characterstic_invariant` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/rel_boundary_retract_of_punctured_affine_hull` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_0_integral` | — | Pass (native) | new | new |
| `076_fourier_series/Weierstrass_l2_trigonometric_set` | — | Pass (native) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/upmost_radical_sqrt2` | — | Pass (native) | new | new |
| `076_fourier_series/integrable_cos_cx` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/overpower_lemma` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set` | — | Pass (native) | new | new |
| `027_sum_of_the_angles_of_a_triangle/Pythagoras` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel` | — | Pass (native) | new | new |
| `040_minkowski_s_fundamental_theorem/blichfeldt` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/Euclid_book9_prop36` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_series_l2_summable_strong` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_cosine_sum` | — | Pass (native) | new | new |
| `088_derangements_formula/count_derangements` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_contractible` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_double_lemma` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous_strong` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_Poincare_full` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/next_prime_bound` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_differentiable` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set_mul_integrable` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/divides_primepow_nat` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_pos` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_line_intersection` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/odd_coeff_sign_changes_imp_pos_roots` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/descartes_sign_rule` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_lt` | — | Pass (native) | new | new |
| `022_the_non-denumerability_of_the_continuum/uncountable_UNIV_real` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_refl` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_DERIV` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_gt_square` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/path_connected_sphere_gen` | — | Pass (native) | new | new |
| `076_fourier_series/Fejer_kernel_continuous` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_0_explicit` | — | Pass (native) | new | new |
| `013_polyhedron_formula/not_hyperplane_cell_empty` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_decomp` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_roots_finite` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_square` | — | Pass (native) | new | new |
| `076_fourier_series/integrable_sin_cx` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_mult` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range` | — | Fail (`sketch_step_failure`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_null` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_diff` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_add` | — | Fail (`sketch_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_smult` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_left` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_empty` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/Mertens_convergent` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_eq_0_iff_dvd` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq_1` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/coprime_bezout_strong` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_MVT` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_0` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/theta_double_lemma` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_mono` | — | Pass (native) | new | new |
| `076_fourier_series/orthonormal_system_l2norm` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_minus` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact_diff_bounds` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_divides` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_hyperplane_cellcomplexes` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/sign_changes_singleton` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Inter` | — | Pass (native) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_mono` | — | Pass (native) | new | new |
| `095_ptolemy_s_theorem/ptolemy` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_equation` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/homotopic_into_retract` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_2_3` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_sym` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_half` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_neg` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` | — | Fail (`sketch_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_quadratic_quadratic` | — | Pass (native) | new | new |
| `076_fourier_series/bi_differentiable_Fourier_convergence_periodic` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/cosine_sum_lemma` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/sqrt_roots` | — | Pass (native) | new | new |
| `030_the_ballot_problem/main_real` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm_neg` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/no_retraction_cball` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/chinese_remainder` | — | Fail (`hammer_timeout`) | new | new |
| `077_sum_of_kth_powers/sum_binomial_times_bernoulli` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cells_distinct_lemma` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_dvd_fact_iff` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_diff_bound` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/fact_expand_psi` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/bertrand` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cell` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_bound` | — | Pass (native) | new | new |
| `100_descartes_rule_of_signs/arthan` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_lebesgue_square_integrable` | — | Pass (native) | new | new |
| `013_polyhedron_formula/disjoint_hyperplane_cells_eq` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relative_interior` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_empty` | — | Pass (native) | new | new |
| `076_fourier_series/Weierstrass_l2_trig_polynomial` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/primes_infinite` | — | Fail (`sketch_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/rsquarefree_roots` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_localization_integral` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Un` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_inclusion_exclusion` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/frontier_subset_retraction` | — | Fail (`hammer_timeout`) | new | new |
| `040_minkowski_s_fundamental_theorem/minkowski_compact` | — | Fail (`hammer_timeout`) | new | new |
| `007_law_of_quadratic_reciprocity/Quadratic_Reciprocity_int` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_series_square_summable` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/contractible_sphere` | — | Fail (`hammer_timeout`) | new | new |
| `034_divergence_of_the_harmonic_series/not_convergent_harm` | — | Fail (`sketch_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_lt_square` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_coefficient_diff` | — | Pass (native) | new | new |
| `081_divergence_of_the_prime_reciprocal_series/prime_harmonic_series_diverges` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_lebesgue` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_poincare_special` | — | Fail (`sketch_step_failure`) | new | new |
| `009_the_area_of_a_circle/sphere_volume` | — | Pass (native) | new | new |
| `038_arithmetic_mean___geometric_mean/arithmetic_geometric_mean` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube` | — | Pass (native) | new | new |
| `076_fourier_series/Bessel_inequality` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/connected_sphere_gen` | — | Pass (native) | new | new |
| `013_polyhedron_formula/pairwise_disjoint_hyperplane_cells` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/two_is_prime_nat` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_offset_term` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retraction_openin_vimage_iff` | — | Pass (native) | new | new |
| `030_the_ballot_problem/all_countings` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_factor_nat` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_root` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/has_field_derivative_bernpoly` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cellcomplexes` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/analytic_newman_variant` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cell_Union` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/sum_expand_lemma` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radicals_empty_rational` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_trisecting_pi_over_3_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_convex` | — | Pass (native) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n325-seed-42/expand`.
