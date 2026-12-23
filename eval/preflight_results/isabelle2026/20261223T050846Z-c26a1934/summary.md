# Isabelle2026 lab preflight

Status: **complete**; overall OK: **True**.
Backend OK: **True**; available dataset checks OK: **True**.

Scope: `all_targets`; 157 contexts.

| Check | Domain | Status | Failure | Details |
| --- | --- | --- | --- | --- |
| input_selection | selection | pass |  | [Line 1](checks.jsonl) |
| metadata | setup | pass |  | [Line 2](checks.jsonl) |
| infrastructure | setup | pass |  | [Line 3](checks.jsonl) |
| import_heaps | setup | pass |  | [Line 4](checks.jsonl) |
| native_fixture | backend | pass |  | [Line 5](checks.jsonl) |
| explicit_draft | backend | pass |  | [Line 6](checks.jsonl) |
| explicit_direct | backend | pass |  | [Line 7](checks.jsonl) |
| hammer_configured | backend | pass |  | [Line 8](checks.jsonl) |
| hammer_native_tactic | backend | pass |  | [Line 9](checks.jsonl) |
| hammer_external_e | backend | pass |  | [Line 10](checks.jsonl) |
| using_reconstruction | backend | pass |  | [Line 11](checks.jsonl) |
| using_reconstruction_comments | backend | pass |  | [Line 12](checks.jsonl) |
| nested_gaps_symbols | backend | pass |  | [Line 13](checks.jsonl) |
| multiple_subgoals | backend | pass |  | [Line 14](checks.jsonl) |
| partial_goal_rejected | backend | pass |  | [Line 15](checks.jsonl) |
| zero_goal_done | backend | pass |  | [Line 16](checks.jsonl) |
| local_blocks | backend | pass |  | [Line 17](checks.jsonl) |
| local_definitions | backend | pass |  | [Line 18](checks.jsonl) |
| subgoal_block | backend | pass |  | [Line 19](checks.jsonl) |
| invalid_method | backend | pass |  | [Line 20](checks.jsonl) |
| admission_rejected | backend | pass |  | [Line 21](checks.jsonl) |
| quoted_ml_rejected | backend | pass |  | [Line 22](checks.jsonl) |
| quick_and_dirty_override_rejected | backend | pass |  | [Line 23](checks.jsonl) |
| smt_oracle_override_rejected | backend | pass |  | [Line 24](checks.jsonl) |
| self_reference_rejected | backend | pass |  | [Line 25](checks.jsonl) |
| later_fact_rejected | backend | pass |  | [Line 26](checks.jsonl) |
| unavailable_prover_rejected | backend | pass |  | [Line 27](checks.jsonl) |
| inherited_theory_search | backend | pass |  | [Line 28](checks.jsonl) |
| ballot_explicit | dataset_proof | pass |  | [Line 29](checks.jsonl) |
| context_hundred-theorems_007_law_of_quadratic_reciprocity_Quadratic_Reciprocity_int | context | pass |  | [Line 54](checks.jsonl) |
| context_hundred-theorems_003_the_denumerability_of_the_rational_numbers_rat_denum | context | pass |  | [Line 55](checks.jsonl) |
| context_hundred-theorems_038_arithmetic_mean___geometric_mean_arithmetic_geometric_mean | context | pass |  | [Line 56](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_valid_countings | context | pass |  | [Line 57](checks.jsonl) |
| context_hundred-theorems_018_liouville_s_theorem_and_the_construction_of_transcendental_n_transcendental_liouville_constant | context | pass |  | [Line 58](checks.jsonl) |
| context_hundred-theorems_019_four_squares_theorem_sum_of_four_squares | context | pass |  | [Line 59](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_valid_countings_Suc_Suc | context | pass |  | [Line 60](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_main_real | context | pass |  | [Line 61](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_dvd_fact_iff | context | pass |  | [Line 62](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_divides_primepow_nat | context | pass |  | [Line 63](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bigger_prime | context | pass |  | [Line 64](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bezout_gcd_nat | context | pass |  | [Line 65](checks.jsonl) |
| context_hundred-theorems_030_the_ballot_problem_all_countings | context | pass |  | [Line 66](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_chinese_remainder | context | pass |  | [Line 67](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_gcd_bezout_sum_nat | context | pass |  | [Line 68](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_exp_nat | context | pass |  | [Line 69](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_mult_nat | context | pass |  | [Line 70](checks.jsonl) |
| context_hundred-theorems_018_liouville_s_theorem_and_the_construction_of_transcendental_n_liouville_irrational_algebraic | context | pass |  | [Line 71](checks.jsonl) |
| context_hundred-theorems_022_the_non-denumerability_of_the_continuum_uncountable_UNIV_real | context | pass |  | [Line 72](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_has_field_derivative_bernpoly | context | pass |  | [Line 73](checks.jsonl) |
| context_hundred-theorems_070_the_perfect_number_theorem_Euclid_book9_prop36 | context | pass |  | [Line 74](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_odd_nat | context | pass |  | [Line 75](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_power_cancel | context | pass |  | [Line 76](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_primes_infinite | context | pass |  | [Line 77](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_integrals_eq | context | pass |  | [Line 78](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_binomial_times_bernoulli | context | pass |  | [Line 79](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_coprime_bezout_strong | context | pass |  | [Line 80](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_next_prime_bound | context | pass |  | [Line 81](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_dot_norm_neg | context | pass |  | [Line 82](checks.jsonl) |
| context_hundred-theorems_070_the_perfect_number_theorem_perfect_number_theorem | context | pass |  | [Line 83](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_of_powers | context | pass |  | [Line 84](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_bezout_prime | context | pass |  | [Line 85](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_ge_2_nat | context | pass |  | [Line 86](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_two_is_prime_nat | context | pass |  | [Line 87](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_diff_bernpoly | context | pass |  | [Line 88](checks.jsonl) |
| context_hundred-theorems_077_sum_of_kth_powers_sum_diff | context | pass |  | [Line 89](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_Cauchy_Schwarz_ineq2 | context | pass |  | [Line 90](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_dot_norm | context | pass |  | [Line 91](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_gt_zero_iff | context | pass |  | [Line 92](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_sum_left | context | pass |  | [Line 93](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_inner_sum_right | context | pass |  | [Line 94](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_cauchy_schwarz | context | pass |  | [Line 95](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq | context | pass |  | [Line 96](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_factor_nat | context | pass |  | [Line 97](checks.jsonl) |
| context_hundred-theorems_011_the_infinitude_of_primes_prime_factorization_nat | context | pass |  | [Line 98](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_rsum_diff_bound | context | pass |  | [Line 99](checks.jsonl) |
| context_hundred-theorems_027_sum_of_the_angles_of_a_triangle_Pythagoras | context | pass |  | [Line 100](checks.jsonl) |
| context_hundred-theorems_027_sum_of_the_angles_of_a_triangle_angle_sum_triangle | context | pass |  | [Line 101](checks.jsonl) |
| context_hundred-theorems_034_divergence_of_the_harmonic_series_not_convergent_harm | context | pass |  | [Line 102](checks.jsonl) |
| context_hundred-theorems_049_the_cayley-hamilton_theorem_Cayley_Hamilton | context | pass |  | [Line 103](checks.jsonl) |
| context_hundred-theorems_055_product_of_segments_of_chords_product_of_chord_segments | context | pass |  | [Line 104](checks.jsonl) |
| context_hundred-theorems_065_isosceles_triangle_theorem_isosceles_triangle | context | pass |  | [Line 105](checks.jsonl) |
| context_hundred-theorems_065_isosceles_triangle_theorem_isosceles_triangle_converse | context | pass |  | [Line 106](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq_1 | context | pass |  | [Line 107](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_eq_square | context | pass |  | [Line 108](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_cmul | context | pass |  | [Line 109](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_null | context | pass |  | [Line 110](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integrable_continuous | context | pass |  | [Line 111](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integrable_Cauchy | context | pass |  | [Line 112](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_integral_add | context | pass |  | [Line 113](checks.jsonl) |
| context_hundred-theorems_015_the_fundamental_theorem_of_integral_calculus_rsum_bound | context | pass |  | [Line 114](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_ge_square | context | pass |  | [Line 115](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_gt_square | context | pass |  | [Line 116](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_le | context | pass |  | [Line 117](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_le_square | context | pass |  | [Line 118](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_lt | context | pass |  | [Line 119](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_norm_lt_square | context | pass |  | [Line 120](checks.jsonl) |
| context_hundred-theorems_078_the_cauchy-schwarz_inequality_power2_norm_eq_inner | context | pass |  | [Line 121](checks.jsonl) |
| context_hundred-theorems_083_the_friendship_theorem_even_card_set | context | pass |  | [Line 122](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_card_derangements | context | pass |  | [Line 123](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_count_derangements | context | pass |  | [Line 124](checks.jsonl) |
| context_hundred-theorems_088_derangements_formula_derangements_formula | context | pass |  | [Line 125](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_add | context | pass |  | [Line 126](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_iszero | context | pass |  | [Line 127](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_pderiv2 | context | pass |  | [Line 128](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_decomp | context | pass |  | [Line 129](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_minus | context | pass |  | [Line 130](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_unique_lemma | context | pass |  | [Line 131](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order | context | pass |  | [Line 132](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_smult | context | pass |  | [Line 133](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_divides | context | pass |  | [Line 134](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_mult | context | pass |  | [Line 135](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_order_root | context | pass |  | [Line 136](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_mult | context | pass |  | [Line 137](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_pderiv_power_Suc | context | pass |  | [Line 138](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_DERIV | context | pass |  | [Line 139](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_conv_mangoldt | context | pass |  | [Line 140](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_MVT | context | pass |  | [Line 141](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_eq_0_iff_dvd | context | pass |  | [Line 142](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_isCont | context | pass |  | [Line 143](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_squarefree_decomp | context | pass |  | [Line 144](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_squarefree_decomp_order | context | pass |  | [Line 145](checks.jsonl) |
| context_hundred-theorems_094_the_law_of_cosines_sine_law_triangle | context | pass |  | [Line 146](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_expand_psi | context | pass |  | [Line 147](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_even | context | pass |  | [Line 148](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact | context | pass |  | [Line 149](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_bounds | context | pass |  | [Line 150](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_fact_diff_bounds | context | pass |  | [Line 151](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_ln_primefact | context | pass |  | [Line 152](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_overpower_lemma | context | pass |  | [Line 153](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_induct | context | pass |  | [Line 154](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_ln_fact | context | pass |  | [Line 155](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_IVT_neg | context | pass |  | [Line 156](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_IVT_pos | context | pass |  | [Line 157](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_add | context | pass |  | [Line 158](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_differentiable | context | pass |  | [Line 159](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_minus | context | pass |  | [Line 160](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_mult | context | pass |  | [Line 161](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_power | context | pass |  | [Line 162](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_roots_finite | context | pass |  | [Line 163](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_poly_smult | context | pass |  | [Line 164](checks.jsonl) |
| context_hundred-theorems_089_the_factor_and_remainder_theorems_rsquarefree_roots | context | pass |  | [Line 165](checks.jsonl) |
| context_hundred-theorems_094_the_law_of_cosines_cosine_law_triangle | context | pass |  | [Line 166](checks.jsonl) |
| context_hundred-theorems_095_ptolemy_s_theorem_ptolemy | context | pass |  | [Line 167](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_bertrand | context | pass |  | [Line 168](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_2_3 | context | pass |  | [Line 169](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_fact_psi_bound_odd | context | pass |  | [Line 170](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_floor_half_interval | context | pass |  | [Line 171](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_sustained | context | pass |  | [Line 172](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_bounds_sustained_induct | context | pass |  | [Line 173](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_double_lemma | context | pass |  | [Line 174](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_residues_compare_2 | context | pass |  | [Line 175](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_expansion_cutoff | context | pass |  | [Line 176](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_mono | context | pass |  | [Line 177](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_pos | context | pass |  | [Line 178](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_residues_compare | context | pass |  | [Line 179](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_split | context | pass |  | [Line 180](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_sqrt | context | pass |  | [Line 181](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_theta | context | pass |  | [Line 182](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_ubound_3_2 | context | pass |  | [Line 183](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_psi_ubound_log | context | pass |  | [Line 184](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_sum_expand_lemma | context | pass |  | [Line 185](checks.jsonl) |
| context_hundred-theorems_098_bertrand_s_postulate_theta_double_lemma | context | pass |  | [Line 186](checks.jsonl) |

## Unavailable context

24 selected contexts are unavailable; they remain in the candidate count.

| Target | Reason | Details |
| --- | --- | --- |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_disjoint_insert | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 30](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_empty_Diff | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 31](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_empty_not_UNIV | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 32](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_UNIV | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 33](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_empty | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 34](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_Diff_insert | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 35](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_UNIV_not_empty | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 36](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_Diff | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 37](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_UNIV | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 38](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_insert_subset | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 39](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_not_psubset_empty | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 40](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_empty | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 41](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_image | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 42](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_insert | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 43](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_pairwise_mono | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 44](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_psubset_subset_trans | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 45](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_psubset_trans | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 46](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_UNIV | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 47](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_antisym | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 48](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_empty | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 49](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_insert | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 50](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_psubset_trans | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 51](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_refl | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 52](checks.jsonl) |
| context_hundred-theorems_052_the_number_of_subsets_of_a_set_subset_trans | Theory Set is part of Isabelle's Main, so its proofs are already loaded and the target cannot be checked in isolation. Installing AFP does not change this restriction. | [Line 53](checks.jsonl) |

Overall OK evaluates the backend and available contexts; it does not claim unavailable contexts passed.
An entirely unavailable selection cannot pass.

## Context scheduling

New checks completed: 157/157; batch wall time: 144.306 s; completed checks/minute: 65.278.
Overlap excludes unfinished jobs; it is not CPU utilization or serial speedup.

Expected negative controls pass only for their specific expected rejection.
Dataset failures do not turn into backend successes or disappear from the denominator.
Representative contexts do not establish readiness for every target; use --all-targets for that scope.

Push the compact report files in this directory. Full runtime artifacts are retained locally at: /data/not_backed_up/yxu209/itpeval-modify/itpeval/.runs/preflight/isabelle2026/20261223T050846Z-c26a1934
