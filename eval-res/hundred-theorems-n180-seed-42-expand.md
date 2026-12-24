# hundred-theorems · expand · native search

Model **gpt-6.1-terra** · Thinking level **high**

Seed **42** · **180/325** sampled · Sample `fa1d1c059ca2` · Elapsed time **958.4 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **135/180 (75.0%)** · Failed **45** · Blocked before Sketch **0**

Files passed **15/27 (55.6%)** · A file passes only if all theorems sampled from it pass.

| Failure category | Targets |
|---|---:|
| hammer_timeout | 33 |
| sketch_step_failure | 9 |
| sketch_error | 2 |
| rejected_proof | 1 |

[Failure summary](failure/hundred-theorems-n180-seed-42-expand.md)

## Work this invocation

- Reused 100 contexts, 100 Sketches and 96 proof results. Checked 82 Sketches.
- Sketch model `gpt-6.1-terra` (api, high, concurrency 20)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Sketch | 80 | 449,840 | 145,584 | 259,971 | 80/80 |

Median per target for new work — Sketch 51.7 s, verification including completion 56.1 s.

- Schedule **overlap** with a shared limit of 60 workers
- Isabelle context worker limit 32
- Isabelle proof worker limit 32
- Sketch prompt `hundred_theorems_dsp_isabelle2026_direct_p13_expand_p4`
- Source helper proofs 557 across 158 targets

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `003_the_denumerability_of_the_rational_numbers` | 1/1 | Pass |
| `005_the_prime_number_theorem` | 2/4 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 9/11 | Fail |
| `009_the_area_of_a_circle` | 0/1 | Fail |
| `011_the_infinitude_of_primes` | 9/9 | Pass |
| `013_polyhedron_formula` | 25/29 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 2/2 | Pass |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n` | 1/2 | Fail |
| `019_four_squares_theorem` | 1/1 | Pass |
| `030_the_ballot_problem` | 1/2 | Fail |
| `036_brouwer_fixed_point_theorem` | 12/15 | Fail |
| `049_the_cayley-hamilton_theorem` | 0/1 | Fail |
| `055_product_of_segments_of_chords` | 1/1 | Pass |
| `065_isosceles_triangle_theorem` | 1/1 | Pass |
| `067_e_is_transcendental` | 1/1 | Pass |
| `070_the_perfect_number_theorem` | 1/1 | Pass |
| `076_fourier_series` | 24/45 | Fail |
| `077_sum_of_kth_powers` | 4/4 | Pass |
| `078_the_cauchy-schwarz_inequality` | 10/10 | Pass |
| `083_the_friendship_theorem` | 1/1 | Pass |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 1/2 | Fail |
| `089_the_factor_and_remainder_theorems` | 13/13 | Pass |
| `092_pick_s_theorem` | 1/1 | Pass |
| `094_the_law_of_cosines` | 2/2 | Pass |
| `098_bertrand_s_postulate` | 9/16 | Fail |
| `100_descartes_rule_of_signs` | 3/3 | Pass |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Baseline | Final outcome | Sketch | Verification |
|---|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_factorization_nat` | — | Pass (native) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_residues_compare_2` | — | Fail (`hammer_timeout`) | reused | reused |
| `098_bertrand_s_postulate/ln_primefact` | — | Fail (`sketch_step_failure`) | reused | reused |
| `088_derangements_formula/derangements_formula` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/dot_norm` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | — | Fail (`hammer_timeout`) | reused | reused |
| `070_the_perfect_number_theorem/perfect_number_theorem` | — | Pass (native) | reused | reused |
| `076_fourier_series/has_integral_Fejer_kernel_half` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/prime_power_cancel` | — | Pass (native) | reused | reused |
| `077_sum_of_kth_powers/integrals_eq` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact_bounds` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | — | Pass (native) | reused | reused |
| `076_fourier_series/orthonormal_partial_sum_diff` | — | Fail (`hammer_timeout`) | reused | reused |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | — | Pass (native) | reused | reused |
| `076_fourier_series/Riemann_lebesgue_sin_half` | — | Pass (native) | reused | reused |
| `094_the_law_of_cosines/cosine_law_triangle` | — | Pass (native) | reused | reused |
| `084_morley_s_theorem/Morley` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | — | Pass (native) | reused | reused |
| `076_fourier_series/has_integral_Fejer_kernel` | — | Fail (`hammer_timeout`) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | — | Pass (native) | reused | reused |
| `011_the_infinitude_of_primes/bezout_prime` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | — | Pass (native) | reused | reused |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_polyhedral_cone` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | — | Pass (native) | reused | new |
| `089_the_factor_and_remainder_theorems/pderiv_add` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/ln_fact` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characterstic_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `092_pick_s_theorem/pick` | — | Pass (native) | reused | reused |
| `076_fourier_series/square_integrable_trigonometric_set` | — | Fail (`hammer_timeout`) | reused | reused |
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
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_Int` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | — | Pass (native) | reused | reused |
| `030_the_ballot_problem/valid_countings` | — | Pass (native) | reused | reused |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/psi_bounds_induct` | — | Fail (`sketch_step_failure`) | reused | reused |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | — | Pass (native) | reused | reused |
| `076_fourier_series/integral_tweak_ends` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/simple_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | reused | reused |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | — | Pass (native) | reused | reused |
| `076_fourier_series/Riemann_localization` | — | Pass (native) | reused | reused |
| `076_fourier_series/Weierstrass_trig_polynomial` | — | Fail (`rejected_proof`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/finite_hyperplane_cells` | — | Pass (native) | reused | reused |
| `098_bertrand_s_postulate/fact_psi_bound_even` | — | Fail (`sketch_error`) | reused | — |
| `005_the_prime_number_theorem/mertens_summable` | — | Fail (`hammer_timeout`) | reused | reused |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | — | Fail (`sketch_error`) | reused | — |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | — | Pass (native) | reused | reused |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_series_l2_summable` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | — | Pass (native) | reused | reused |
| `089_the_factor_and_remainder_theorems/poly_smult` | — | Pass (native) | reused | reused |
| `088_derangements_formula/card_derangements` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Fejer_kernel_pos_le` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_Poincare_lemma` | — | Fail (`hammer_timeout`) | reused | reused |
| `076_fourier_series/Riemann_lebesgue_sin` | — | Fail (`sketch_step_failure`) | reused | reused |
| `076_fourier_series/Fourier_sum_0` | — | Pass (native) | reused | reused |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_relation` | — | Pass (native) | reused | reused |
| `076_fourier_series/Fourier_Dini_test` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | — | Fail (`hammer_timeout`) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | — | Fail (`sketch_step_failure`) | reused | reused |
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
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | — | Pass (native) | reused | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | — | Pass (native) | reused | reused |
| `076_fourier_series/orthonormal_optimal_partial_sum` | — | Fail (`hammer_timeout`) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | — | Pass (native) | reused | reused |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | — | Pass (native) | reused | reused |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Un` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_sqrt` | — | Pass (native) | new | new |
| `076_fourier_series/orthonormal_Fourier_partial_sum_diff_squared` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_ln_fact` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_coefficient_add` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/power2_norm_eq_inner` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_pair` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset_unpaired` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_convex` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_set_has_max` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/prime_number_theorem'''` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_of_contractible_sing` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_empty` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_circle_circle_intersection` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/floor_half_interval` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer` | — | Pass (native) | new | new |
| `076_fourier_series/Fejer_kernel` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_isCont` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_continuous` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/deformation_retract_imp_homotopy_eqv` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_ubound_log` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_split` | — | Pass (native) | new | new |
| `076_fourier_series/Hoelder_Fourier_convergence_periodic` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Fejer_kernel_half` | — | Fail (`sketch_step_failure`) | new | new |
| `100_descartes_rule_of_signs/sign_changes_decompose` | — | Pass (native) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | — | Pass (native) | new | new |
| `049_the_cayley-hamilton_theorem/Cayley_Hamilton` | — | Fail (`hammer_timeout`) | new | new |
| `009_the_area_of_a_circle/circle_area` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel` | — | Pass (native) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Dirichlet_kernel` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_odd` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_linear_equation` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_connected` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_sine_part` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fejer_kernel_continuous_strong` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton_cases` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_0_integrals` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_lebesgue_cos` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/cubic_root_radical_sqrt_rational` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/bezout_gcd_nat` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Int` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell` | — | Pass (native) | new | new |
| `019_four_squares_theorem/sum_of_four_squares` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset` | — | Pass (native) | new | new |
| `076_fourier_series/absolutely_integrable_mult_Fejer_kernel` | — | Pass (native) | new | new |
| `076_fourier_series/Lipschitz_Fourier_convergence_periodic` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial` | — | Pass (native) | new | new |
| `076_fourier_series/orthonormal_system_trigonometric_set` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Union` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_mult` | — | Pass (native) | new | new |
| `076_fourier_series/square_integrable_approximate_continuous_ends` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Fourier_sum_limit_Dirichlet_kernel_part` | — | Pass (native) | new | new |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | — | Pass (native) | new | new |
| `067_e_is_transcendental/e_transcendental_real` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_theta` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/diff_bernpoly` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_ubound_3_2` | — | Pass (native) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_UNIV` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_pderiv2` | — | Pass (native) | new | new |
| `076_fourier_series/Dirichlet_kernel_minus` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characteristic_cellcomplex_Union` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_simultaneous_linear_quadratic` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/sum_of_powers` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Un` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_power` | — | Pass (native) | new | new |
| `065_isosceles_triangle_theorem/isosceles_triangle` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/sum_goestozero_lemma` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_series_l2` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Riemann_localization_integral_range_half` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_quadratic_equation` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_mult` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/bigger_prime` | — | Pass (native) | new | new |
| `013_polyhedron_formula/cell_subset_cellcomplex` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_trans` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_unique_lemma` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_ge_square` | — | Pass (native) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n180-seed-42/expand`.
