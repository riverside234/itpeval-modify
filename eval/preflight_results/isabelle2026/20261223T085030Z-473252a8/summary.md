# Isabelle2026 lab preflight

Status: **complete**; overall OK: **False**.
Backend OK: **False**; available dataset checks OK: **False**.

Scope: `all_targets`; 353 contexts.

| Check | Domain | Status | Failure | Details |
| --- | --- | --- | --- | --- |
| input_selection | selection | pass |  | [Line 1](checks.jsonl) |
| metadata | setup | pass |  | [Line 2](checks.jsonl) |
| infrastructure | setup | pass |  | [Line 3](checks.jsonl) |
| import_heaps | setup | fail | NativeFailure: original-import heap build failed (exit status 2); /data/not_backed_up/yxu209/itpeval-modify/itpeval/.runs/preflight/isabelle2026/20261223T085030Z-473252a8/import_heaps/build.log Building DSP_Imports_32047d542565e3de9554 ...  | [Line 4](checks.jsonl) |
| native_fixture | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 5](checks.jsonl) |
| explicit_draft | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 6](checks.jsonl) |
| explicit_direct | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 7](checks.jsonl) |
| hammer_configured | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 8](checks.jsonl) |
| hammer_native_tactic | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 9](checks.jsonl) |
| hammer_external_e | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 10](checks.jsonl) |
| using_reconstruction | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 11](checks.jsonl) |
| using_reconstruction_comments | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 12](checks.jsonl) |
| nested_gaps_symbols | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 13](checks.jsonl) |
| multiple_subgoals | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 14](checks.jsonl) |
| partial_goal_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 15](checks.jsonl) |
| zero_goal_done | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 16](checks.jsonl) |
| local_blocks | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 17](checks.jsonl) |
| local_definitions | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 18](checks.jsonl) |
| subgoal_block | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 19](checks.jsonl) |
| invalid_method | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 20](checks.jsonl) |
| admission_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 21](checks.jsonl) |
| quoted_ml_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 22](checks.jsonl) |
| quick_and_dirty_override_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 23](checks.jsonl) |
| smt_oracle_override_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 24](checks.jsonl) |
| self_reference_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 25](checks.jsonl) |
| later_fact_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 26](checks.jsonl) |
| unavailable_prover_rejected | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 27](checks.jsonl) |
| inherited_theory_search | backend | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 28](checks.jsonl) |
| ballot_explicit | dataset_proof | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 29](checks.jsonl) |
| context_hundred-theorems_003_the_denumerability_of_the_rational_numbers_rat_denum | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 30](checks.jsonl) |
| context_hundred-theorems_007_law_of_quadratic_reciprocity_Quadratic_Reciprocity_int | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 31](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bezout_gcd_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 32](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bezout_prime | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 33](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bigger_prime | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 34](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_chinese_remainder | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 35](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_coprime_bezout_strong | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 36](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_divides_primepow_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 37](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_gcd_bezout_sum_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 38](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_next_prime_bound | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 39](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_dvd_fact_iff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 40](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_factor_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 41](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_factorization_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 42](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_ge_2_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 43](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_odd_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 44](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_cancel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 45](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_exp_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 46](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_mult_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 47](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_primes_infinite | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 48](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_two_is_prime_nat | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 49](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integrable_Cauchy | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 50](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integrable_continuous | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 51](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_add | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 52](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_cmul | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 53](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_null | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 54](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_rsum_bound | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 55](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_rsum_diff_bound | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 56](checks.jsonl) |
| context_hundred-theorems_018_liouville_s_theorem_and_the_construction_of_transcendental_n_liouville_irrational_algebraic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 57](checks.jsonl) |
| context_hundred-theorems_018_liouville_s_theorem_and_the_construction_of_transcendental_n_transcendental_liouville_constant | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 58](checks.jsonl) |
| context_hundred-theorems_019_four_squares_theorem_sum_of_four_squares | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 59](checks.jsonl) |
| context_hundred-theorems_022_the_non-denumerability_of_the_continuum_uncountable_UNIV_real | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 60](checks.jsonl) |
| context_hundred-theorems_027_sum_of_the_angles_of_a_triangle_Pythagoras | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 61](checks.jsonl) |
| context_hundred-theorems_027_sum_of_the_angles_of_a_triangle_angle_sum_triangle | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 62](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_all_countings | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 63](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_main_real | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 64](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_valid_countings | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 65](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_valid_countings_Suc_Suc | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 66](checks.jsonl) |
| context_hundred-theorems_034_divergence_of_the_harmonic_series_not_convergent_harm | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 67](checks.jsonl) |
| context_hundred-theorems_038_arithmetic_mean___geometric_mean_arithmetic_geometric_mean | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 68](checks.jsonl) |
| context_hundred-theorems_049_the_cayley-hamilton_theorem_Cayley_Hamilton | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 69](checks.jsonl) |
| context_hundred-theorems_055_product_of_segments_of_chords_product_of_chord_segments | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 94](checks.jsonl) |
| context_hundred-theorems_065_isosceles_triangle_theorem_isosceles_triangle | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 95](checks.jsonl) |
| context_hundred-theorems_065_isosceles_triangle_theorem_isosceles_triangle_converse | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 96](checks.jsonl) |
| context_hundred-theorems_070_the_perfect_number_theorem_Euclid_book9_prop36 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 97](checks.jsonl) |
| context_hundred-theorems_070_the_perfect_number_theorem_perfect_number_theorem | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 98](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_diff_bernpoly | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 99](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_has_field_derivative_bernpoly | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 100](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_integrals_eq | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 101](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_binomial_times_bernoulli | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 102](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_diff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 103](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_of_powers | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 104](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_Cauchy_Schwarz_ineq2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 105](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_dot_norm | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 106](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_dot_norm_neg | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 107](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_gt_zero_iff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 108](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_sum_left | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 109](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_sum_right | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 110](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_cauchy_schwarz | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 111](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 112](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq_1 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 113](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq_square | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 114](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_ge_square | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 115](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_gt_square | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 116](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_le | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 117](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_le_square | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 118](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_lt | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 119](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_lt_square | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 120](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_power2_norm_eq_inner | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 121](checks.jsonl) |
| context_hundred-theorems_083_the_friendship_theorem_even_card_set | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 122](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_card_derangements | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 123](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_count_derangements | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 124](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_derangements_formula | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 125](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 126](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_decomp | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 127](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_divides | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 128](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_mult | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 129](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_pderiv2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 130](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_root | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 131](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_unique_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 132](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_add | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 133](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_iszero | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 134](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_minus | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 135](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_mult | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 136](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_power_Suc | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 137](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_smult | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 138](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_DERIV | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 139](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_IVT_neg | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 140](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_IVT_pos | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 141](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_MVT | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 142](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_add | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 143](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_differentiable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 144](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_eq_0_iff_dvd | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 145](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_isCont | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 146](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_minus | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 147](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_mult | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 148](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_power | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 149](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_roots_finite | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 150](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_smult | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 151](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_squarefree_decomp | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 152](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_squarefree_decomp_order | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 153](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_rsquarefree_roots | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 154](checks.jsonl) |
| context_hundred-theorems_094_the_law_of_cosines_cosine_law_triangle | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 155](checks.jsonl) |
| context_hundred-theorems_094_the_law_of_cosines_sine_law_triangle | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 156](checks.jsonl) |
| context_hundred-theorems_095_ptolemy_s_theorem_ptolemy | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 157](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_bertrand | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 158](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_expand_psi | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 159](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_2_3 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 160](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_even | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 161](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_odd | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 162](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_floor_half_interval | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 163](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 164](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_bounds | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 165](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_conv_mangoldt | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 166](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_diff_bounds | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 167](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_primefact | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 168](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_overpower_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 169](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_induct | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 170](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_ln_fact | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 171](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_sustained | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 172](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_sustained_induct | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 173](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_double_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 174](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_expansion_cutoff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 175](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_mono | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 176](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_pos | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 177](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_residues_compare | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 178](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_residues_compare_2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 179](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_split | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 180](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_sqrt | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 181](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_theta | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 182](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_ubound_3_2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 183](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_ubound_log | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 184](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_sum_expand_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 185](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_theta_double_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 186](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_Mertens_convergent | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 187](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_analytic_newman_variant | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 188](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_analytic_zeta_derivdiff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 189](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_mertens_summable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 190](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_prime_number_theorem''' | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 191](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_sum_goestozero_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 192](checks.jsonl) |
| context_hundred-theorems_005_the_prime_number_theorem_sum_goestozero_theorem | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 193](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_constructible_radical_sqrt | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 194](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_cubic_root_radical_sqrt_rational | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 195](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_finite_radicals | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 196](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_finite_set_has_max | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 197](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_impossibility_of_doubling_the_cube | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 198](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_impossibility_of_doubling_the_cube_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 199](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_impossibility_of_trisecting_pi_over_3_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 200](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_in_radicals_smaller_order | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 201](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_not_in_own_radicals | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 202](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_circle_circle_intersection | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 203](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_line_circle_intersection | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 204](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_line_line_intersection | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 205](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_linear_equation | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 206](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_quadratic_equation | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 207](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_simultaneous_linear_equation | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 208](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_simultaneous_linear_quadratic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 209](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radical_sqrt_simultaneous_quadratic_quadratic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 210](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_radicals_empty_rational | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 211](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_sqrt_roots | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 212](checks.jsonl) |
| context_hundred-theorems_008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c_upmost_radical_sqrt2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 213](checks.jsonl) |
| context_hundred-theorems_009_the_area_of_a_circle_circle_area | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 214](checks.jsonl) |
| context_hundred-theorems_009_the_area_of_a_circle_sphere_volume | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 215](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_Poincare_full | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 216](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_Poincare_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 217](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 218](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_cell | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 219](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_cell_Union | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 220](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_cellcomplex_Un | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 221](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_cellcomplex_Union | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 222](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_empty | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 223](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characteristic_inclusion_exclusion | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 224](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characterstic_invariant | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 225](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_characterstic_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 226](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_poincare_special | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 227](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_polyhedral_cone | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 228](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Euler_relation | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 229](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_Union_hyperplane_cells | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 230](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_cell_subset_cellcomplex | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 231](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_disjoint_hyperplane_cells | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 232](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_disjoint_hyperplane_cells_eq | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 233](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_finite_hyperplane_cellcomplexes | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 234](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_finite_hyperplane_cells | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 235](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_finite_restrict_hyperplane_cellcomplexes | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 236](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_finite_restrict_hyperplane_cells | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 237](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 238](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_Int | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 239](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_Int_open_affine | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 240](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_Inter | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 241](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_Un | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 242](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_cellcomplex | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 243](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_convex | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 244](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_empty | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 245](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_relative_interior | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 246](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_relatively_open | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 247](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_singleton | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 248](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cell_singleton_cases | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 249](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_Compl | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 250](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_Int | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 251](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_Inter | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 252](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_UNIV | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 253](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_Un | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 254](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_Union | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 255](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_diff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 256](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_empty | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 257](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cellcomplex_mono | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 258](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_cells_distinct_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 259](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_equiv_Un | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 260](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_equiv_refl | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 261](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_equiv_sym | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 262](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_hyperplane_equiv_trans | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 263](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_nonempty_hyperplane_cell | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 264](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_not_hyperplane_cell_empty | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 265](checks.jsonl) |
| context_hundred-theorems_013_polyhedron_formula_pairwise_disjoint_hyperplane_cells | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 266](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_brouwer | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 268](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_brouwer_ball | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 269](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_brouwer_cube | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 270](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_brouwer_weak | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 271](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_connected_sphere_gen | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 272](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_contractible_sphere | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 273](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_deformation_retract | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 274](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_deformation_retract_imp_homotopy_eqv | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 275](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_deformation_retract_of_contractible_sing | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 276](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_frontier_subset_retraction | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 277](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_homotopic_into_retract | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 278](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_homotopy_eqv_rel_frontier_punctured_affine_hull | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 279](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_homotopy_eqv_rel_frontier_punctured_convex | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 280](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_no_retraction_cball | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 281](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_path_connected_sphere_gen | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 282](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_rel_boundary_retract_of_punctured_affine_hull | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 283](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_rel_frontier_retract_of_punctured_affine_hull | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 284](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_contractible | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 285](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_homotopically_trivial | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 286](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_homotopically_trivial_null | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 287](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_locally_compact | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 288](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_locally_connected | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 289](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_locally_path_connected | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 290](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_path_connected | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 291](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retract_of_simply_connected | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 292](checks.jsonl) |
| context_hundred-theorems_036_brouwer_fixed_point_theorem_retraction_openin_vimage_iff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 293](checks.jsonl) |
| context_hundred-theorems_040_minkowski_s_fundamental_theorem_blichfeldt | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 294](checks.jsonl) |
| context_hundred-theorems_040_minkowski_s_fundamental_theorem_minkowski | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 295](checks.jsonl) |
| context_hundred-theorems_040_minkowski_s_fundamental_theorem_minkowski_compact | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 296](checks.jsonl) |
| context_hundred-theorems_053_pi_is_transcendental_transcendental_pi | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 297](checks.jsonl) |
| context_hundred-theorems_056_the_hermite-lindemann_transcendence_theorem_Hermite_Lindemann' | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 298](checks.jsonl) |
| context_hundred-theorems_056_the_hermite-lindemann_transcendence_theorem_Hermite_Lindemann_aux4 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 299](checks.jsonl) |
| context_hundred-theorems_067_e_is_transcendental_e_transcendental_real | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 300](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Bessel_inequality | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 301](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Dirichlet_kernel_0 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 302](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Dirichlet_kernel_continuous | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 303](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Dirichlet_kernel_continuous_strong | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 304](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Dirichlet_kernel_cosine_sum | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 305](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Dirichlet_kernel_minus | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 306](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fejer_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 307](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fejer_kernel_continuous | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 308](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fejer_kernel_continuous_strong | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 309](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fejer_kernel_pos_le | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 310](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_Dini_test | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 311](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_Fejer_Cesaro_summable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 312](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_Fejer_Cesaro_summable_simple | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 313](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_coefficient_add | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 314](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_coefficient_const | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 315](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_coefficient_diff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 316](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_offset_term | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 317](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_series_l2 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 318](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_series_l2_summable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 319](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_series_l2_summable_strong | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 320](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_series_square_summable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 321](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_0 | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 322](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_0_explicit | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 323](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_0_integral | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 324](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_0_integrals | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 325](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_Dirichlet_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 326](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_Dirichlet_kernel_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 327](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_Dirichlet_kernel_part | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 328](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_Fejer_kernel_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 329](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_pair | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 330](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_limit_sine_part | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 331](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_offset | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 332](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_offset_Dirichlet_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 333](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_offset_Dirichlet_kernel_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 334](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_offset_Fejer_kernel_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 335](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Fourier_sum_offset_unpaired | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 336](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Hoelder_Fourier_convergence_periodic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 337](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Lipschitz_Fourier_convergence_periodic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 338](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_lebesgue | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 339](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_lebesgue_cos | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 340](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_lebesgue_sin | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 341](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_lebesgue_sin_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 342](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_lebesgue_square_integrable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 343](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_localization | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 344](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_localization_integral | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 345](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_localization_integral_range | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 346](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Riemann_localization_integral_range_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 347](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Weierstrass_l2_trig_polynomial | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 348](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Weierstrass_l2_trigonometric_set | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 349](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_Weierstrass_trig_polynomial | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 350](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_absolutely_integrable_mult_Dirichlet_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 351](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_absolutely_integrable_mult_Fejer_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 352](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_bi_differentiable_Fourier_convergence_periodic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 353](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_cosine_sum_lemma | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 354](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_differentiable_Fourier_convergence_periodic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 355](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_has_integral_Fejer_kernel | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 356](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_has_integral_Fejer_kernel_half | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 357](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_integrable_cos_cx | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 358](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_integrable_sin_cx | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 359](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_integral_tweak_ends | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 360](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_orthonormal_Fourier_partial_sum_diff_squared | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 361](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_orthonormal_optimal_partial_sum | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 362](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_orthonormal_partial_sum_diff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 363](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_orthonormal_system_l2norm | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 364](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_orthonormal_system_trigonometric_set | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 365](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_simple_Fourier_convergence_periodic | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 366](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_square_integrable_approximate_continuous_ends | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 367](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_square_integrable_trigonometric_set | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 368](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_trigonometric_set | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 369](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_trigonometric_set_even | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 370](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_trigonometric_set_mul_absolutely_integrable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 371](checks.jsonl) |
| context_hundred-theorems_076_fourier_series_trigonometric_set_mul_integrable | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 372](checks.jsonl) |
| context_hundred-theorems_081_divergence_of_the_prime_reciprocal_series_prime_harmonic_series_diverges | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 373](checks.jsonl) |
| context_hundred-theorems_084_morley_s_theorem_Morley | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 374](checks.jsonl) |
| context_hundred-theorems_092_pick_s_theorem_pick | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 375](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_arthan | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 376](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_descartes_sign_rule | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 377](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_even_sign_changes_iff | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 378](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_odd_coeff_sign_changes_imp_pos_roots | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 379](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_sign_changes_decompose | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 380](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_sign_changes_singleton | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 381](checks.jsonl) |
| context_hundred-theorems_100_descartes_rule_of_signs_sign_changes_two | context | blocked | original-import heaps unavailable; see import_heaps diagnostics | [Line 382](checks.jsonl) |

## Unavailable context

25 selected contexts are unavailable; they remain in the candidate count.

| Target | Reason | Details |
| --- | --- | --- |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_UNIV | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 70](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_empty | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 71](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_insert | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 72](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_UNIV_not_empty | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 73](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_disjoint_insert | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 74](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_empty_Diff | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 75](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_empty_not_UNIV | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 76](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_Diff | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 77](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_UNIV | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 78](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_subset | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 79](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_not_psubset_empty | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 80](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_empty | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 81](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_image | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 82](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_insert | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 83](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_mono | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 84](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_psubset_subset_trans | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 85](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_psubset_trans | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 86](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_UNIV | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 87](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_antisym | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 88](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_empty | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 89](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_insert | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 90](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_psubset_trans | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 91](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_refl | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 92](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_trans | Isabelle's Main or the target's own imports already load a theory Set with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 93](checks.jsonl) |
| context_hundred-theorems_031_ramsey_s_theorem_ramsey | Isabelle's Main or the target's own imports already load a theory Ramsey with its proofs, so the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 267](checks.jsonl) |

Overall OK evaluates the backend and available contexts; it does not claim unavailable contexts passed.
An entirely unavailable selection cannot pass.

## Context scheduling

New checks completed: 353/353; batch wall time: 39.996 s; completed checks/minute: 529.555.
Overlap excludes unfinished jobs; it is not CPU utilization or serial speedup.

Expected negative controls pass only for their specific expected rejection.
Dataset failures do not turn into backend successes or disappear from the denominator.
Representative contexts do not establish readiness for every target; use --all-targets for that scope.

Push the compact report files in this directory. Full runtime artifacts are retained locally at: /data/not_backed_up/yxu209/itpeval-modify/itpeval/.runs/preflight/isabelle2026/20261223T085030Z-473252a8
