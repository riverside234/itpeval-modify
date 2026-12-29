# hundred-theorems · itpeval-statement · no search

Model **claude-sonnet-5-5** · Thinking level **medium**

Seed **42** · **180/325** sampled · Sample `fa1d1c059ca2` · Elapsed time **1995.7 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **57/180 (31.7%)** · Failed **123** · Blocked before the request **0**

Files passed **4/27 (14.8%)** · A file passes only if all theorems sampled from it pass.

Isabelle runs each proof as it stands, in the original context and against the reference statement. A pass proves the reference theorem.

| Failure category | Targets |
|---|---:|
| translation_step_failure | 77 |
| rejected_proof | 38 |
| timeout | 5 |
| translation_error | 3 |

[Failure summary](failure/hundred-theorems-n180-seed-42-itpeval-statement-claude-sonnet-5-5.md)

## Work this invocation

- Reused 179 contexts, 0 translations and 0 Isabelle results. Checked 152 translations.
- Translation model `claude-sonnet-5-5` (api, medium, Batch API)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Translation | 180 | 2,962,523 | 0 | 596,042 | 180/180 |

Median per target for new work — Isabelle check 46.3 s.

- Schedule **staged** with a shared limit of 60 workers
- Isabelle context worker limit 28
- Translation prompt `itpeval_statement_p1`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `003_the_denumerability_of_the_rational_numbers` | 1/1 | Pass |
| `005_the_prime_number_theorem` | 0/4 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 5/11 | Fail |
| `009_the_area_of_a_circle` | 1/1 | Pass |
| `011_the_infinitude_of_primes` | 4/9 | Fail |
| `013_polyhedron_formula` | 20/29 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 1/2 | Fail |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n` | 1/2 | Fail |
| `019_four_squares_theorem` | 0/1 | Fail |
| `030_the_ballot_problem` | 0/2 | Fail |
| `036_brouwer_fixed_point_theorem` | 1/15 | Fail |
| `049_the_cayley-hamilton_theorem` | 0/1 | Fail |
| `055_product_of_segments_of_chords` | 0/1 | Fail |
| `065_isosceles_triangle_theorem` | 1/1 | Pass |
| `067_e_is_transcendental` | 0/1 | Fail |
| `070_the_perfect_number_theorem` | 0/1 | Fail |
| `076_fourier_series` | 8/45 | Fail |
| `077_sum_of_kth_powers` | 1/4 | Fail |
| `078_the_cauchy-schwarz_inequality` | 4/10 | Fail |
| `083_the_friendship_theorem` | 1/1 | Pass |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 1/2 | Fail |
| `089_the_factor_and_remainder_theorems` | 3/13 | Fail |
| `092_pick_s_theorem` | 0/1 | Fail |
| `094_the_law_of_cosines` | 1/2 | Fail |
| `098_bertrand_s_postulate` | 3/16 | Fail |
| `100_descartes_rule_of_signs` | 0/3 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Outcome | Translation | Isabelle check |
|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | Fail (`translation_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | Pass | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | Fail (`rejected_proof`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | Pass | new | new |
| `098_bertrand_s_postulate/psi_residues_compare_2` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_primefact` | Fail (`rejected_proof`) | new | — |
| `088_derangements_formula/derangements_formula` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm` | Pass | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | Fail (`translation_step_failure`) | new | new |
| `070_the_perfect_number_theorem/perfect_number_theorem` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel_half` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | Fail (`rejected_proof`) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | Fail (`rejected_proof`) | new | — |
| `077_sum_of_kth_powers/integrals_eq` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/orthonormal_partial_sum_diff` | Fail (`translation_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | Pass | new | new |
| `076_fourier_series/Riemann_lebesgue_sin_half` | Fail (`translation_step_failure`) | new | new |
| `094_the_law_of_cosines/cosine_law_triangle` | Pass | new | new |
| `084_morley_s_theorem/Morley` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel` | Fail (`translation_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | Pass | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | Fail (`rejected_proof`) | new | — |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_polyhedral_cone` | Fail (`translation_error`) | new | — |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | Fail (`translation_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_add` | Fail (`rejected_proof`) | new | — |
| `098_bertrand_s_postulate/ln_fact` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_characterstic_lemma` | Fail (`translation_step_failure`) | new | new |
| `092_pick_s_theorem/pick` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/square_integrable_trigonometric_set` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cell_singleton` | Pass | new | new |
| `077_sum_of_kth_powers/sum_diff` | Pass | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | Pass | new | new |
| `013_polyhedron_formula/Union_hyperplane_cells` | Pass | new | new |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | Fail (`rejected_proof`) | new | — |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | Pass | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | Fail (`timeout`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | Pass | new | new |
| `055_product_of_segments_of_chords/product_of_chord_segments` | Fail (`rejected_proof`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | Pass | new | new |
| `030_the_ballot_problem/valid_countings` | Fail (`translation_step_failure`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | Fail (`rejected_proof`) | new | — |
| `098_bertrand_s_postulate/psi_bounds_induct` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | Pass | new | new |
| `076_fourier_series/integral_tweak_ends` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/simple_Fourier_convergence_periodic` | Fail (`translation_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization` | Fail (`rejected_proof`) | new | — |
| `076_fourier_series/Weierstrass_trig_polynomial` | Fail (`timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | Fail (`rejected_proof`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | Pass | new | new |
| `013_polyhedron_formula/finite_hyperplane_cells` | Fail (`timeout`) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_even` | Fail (`translation_step_failure`) | new | new |
| `005_the_prime_number_theorem/mertens_summable` | Fail (`rejected_proof`) | new | — |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | Fail (`translation_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | Fail (`translation_step_failure`) | new | new |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_series_l2_summable` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | Fail (`timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | Fail (`rejected_proof`) | new | — |
| `088_derangements_formula/card_derangements` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel_pos_le` | Pass | new | new |
| `013_polyhedron_formula/Euler_Poincare_lemma` | Fail (`translation_error`) | new | — |
| `076_fourier_series/Riemann_lebesgue_sin` | Pass | new | new |
| `076_fourier_series/Fourier_sum_0` | Fail (`rejected_proof`) | new | — |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_relation` | Pass | new | new |
| `076_fourier_series/Fourier_Dini_test` | Fail (`rejected_proof`) | new | — |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | Pass | new | new |
| `011_the_infinitude_of_primes/prime_odd_nat` | Fail (`translation_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | Pass | new | new |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_equiv_Un` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | Fail (`rejected_proof`) | new | — |
| `094_the_law_of_cosines/sine_law_triangle` | Fail (`translation_step_failure`) | new | new |
| `083_the_friendship_theorem/even_card_set` | Pass | new | new |
| `076_fourier_series/trigonometric_set_even` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | Fail (`translation_error`) | new | — |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/orthonormal_optimal_partial_sum` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_sqrt` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` | Pass | new | new |
| `013_polyhedron_formula/Euler_characteristic` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_ln_fact` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_coefficient_add` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/power2_norm_eq_inner` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_pair` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_offset_unpaired` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_convex` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_set_has_max` | Pass | new | new |
| `005_the_prime_number_theorem/prime_number_theorem'''` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cell_empty` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/floor_half_interval` | Fail (`rejected_proof`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel` | Fail (`translation_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_isCont` | Fail (`rejected_proof`) | new | — |
| `076_fourier_series/Dirichlet_kernel_continuous` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_log` | Fail (`rejected_proof`) | new | new |
| `098_bertrand_s_postulate/psi_split` | Pass | new | new |
| `076_fourier_series/Hoelder_Fourier_convergence_periodic` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` | Fail (`translation_step_failure`) | new | new |
| `100_descartes_rule_of_signs/sign_changes_decompose` | Fail (`translation_step_failure`) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | Pass | new | new |
| `049_the_cayley-hamilton_theorem/Cayley_Hamilton` | Fail (`rejected_proof`) | new | — |
| `009_the_area_of_a_circle/circle_area` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` | Fail (`rejected_proof`) | new | — |
| `098_bertrand_s_postulate/fact_psi_bound_odd` | Fail (`rejected_proof`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` | Fail (`translation_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_connected` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_sine_part` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel_continuous_strong` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton_cases` | Pass | new | new |
| `076_fourier_series/Fourier_sum_0_integrals` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Riemann_lebesgue_cos` | Fail (`translation_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | Fail (`translation_step_failure`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational` | Pass | new | new |
| `011_the_infinitude_of_primes/bezout_gcd_nat` | Fail (`rejected_proof`) | new | — |
| `013_polyhedron_formula/hyperplane_cellcomplex_Int` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell` | Pass | new | new |
| `019_four_squares_theorem/sum_of_four_squares` | Fail (`rejected_proof`) | new | — |
| `076_fourier_series/Fourier_sum_offset` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Lipschitz_Fourier_convergence_periodic` | Pass | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/orthonormal_system_trigonometric_set` | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Union` | Fail (`translation_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/order_mult` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/square_integrable_approximate_continuous_ends` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` | Fail (`rejected_proof`) | new | — |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | Pass | new | new |
| `067_e_is_transcendental/e_transcendental_real` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_theta` | Fail (`rejected_proof`) | new | new |
| `077_sum_of_kth_powers/diff_bernpoly` | Fail (`translation_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_3_2` | Pass | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_UNIV` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/order_pderiv2` | Pass | new | new |
| `076_fourier_series/Dirichlet_kernel_minus` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` | Fail (`translation_step_failure`) | new | new |
| `077_sum_of_kth_powers/sum_of_powers` | Fail (`translation_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Un` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_power` | Pass | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle` | Pass | new | new |
| `005_the_prime_number_theorem/sum_goestozero_lemma` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Fourier_series_l2` | Fail (`translation_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range_half` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` | Fail (`timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_mult` | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable` | Fail (`translation_step_failure`) | new | new |
| `011_the_infinitude_of_primes/bigger_prime` | Pass | new | new |
| `013_polyhedron_formula/cell_subset_cellcomplex` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_equiv_trans` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/order_unique_lemma` | Fail (`translation_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_ge_square` | Fail (`rejected_proof`) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n180-seed-42/itpeval-statement-claude-sonnet-5-5`.
