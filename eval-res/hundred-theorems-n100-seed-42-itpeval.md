# hundred-theorems · itpeval · direct translation

Model **gpt-6.1-terra** · Thinking level **high**

Seed **42** · **100/325** sampled · Sample `a129eda26872` · Elapsed time **1937.5 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Accepted by Isabelle **29/100 (29.0%)** · Failed **71**

Files passed **3/20 (15.0%)** · A file passes only if all theorems sampled from it pass.

A translation passes when Isabelle accepts the complete theory. As in ITPEval, nothing compares its theorem with the reference statement.

Passes that used something ITPEval's own check does not allow — library heap (21), Unicode symbols (19).

| Failure category | Targets |
|---|---:|
| isabelle_error | 38 |
| incomplete_translation | 31 |
| timeout | 2 |

[Failure summary](failure/hundred-theorems-n100-seed-42-itpeval.md)

## Work this invocation

- Reused 0 translations and 0 Isabelle results. Built 69 theories.
- Translation model `gpt-6.1-terra` (api, high, concurrency 12)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Translation | 100 | 701,030 | 0 | 439,873 | 100/100 |

Median per target for new work — Translation 63.9 s, Isabelle build 65.2 s.

- Isabelle worker limit 38, at most 1200 s per theory
- Prompt `itpeval_proofs`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `005_the_prime_number_theorem` | 0/2 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 1/5 | Fail |
| `011_the_infinitude_of_primes` | 2/7 | Fail |
| `013_polyhedron_formula` | 9/16 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 2/2 | Pass |
| `030_the_ballot_problem` | 0/2 | Fail |
| `036_brouwer_fixed_point_theorem` | 3/10 | Fail |
| `055_product_of_segments_of_chords` | 0/1 | Fail |
| `070_the_perfect_number_theorem` | 0/1 | Fail |
| `076_fourier_series` | 3/21 | Fail |
| `077_sum_of_kth_powers` | 2/2 | Pass |
| `078_the_cauchy-schwarz_inequality` | 3/7 | Fail |
| `083_the_friendship_theorem` | 0/1 | Fail |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 0/2 | Fail |
| `089_the_factor_and_remainder_theorems` | 2/7 | Fail |
| `092_pick_s_theorem` | 1/1 | Pass |
| `094_the_law_of_cosines` | 0/2 | Fail |
| `098_bertrand_s_postulate` | 0/8 | Fail |
| `100_descartes_rule_of_signs` | 1/2 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Outcome | Translation | Isabelle build |
|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | Fail (`isabelle_error`) | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | Fail (`incomplete_translation`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | Fail (`incomplete_translation`) | new | — |
| `098_bertrand_s_postulate/psi_residues_compare_2` | Fail (`isabelle_error`) | new | new |
| `098_bertrand_s_postulate/ln_primefact` | Fail (`incomplete_translation`) | new | — |
| `088_derangements_formula/derangements_formula` | Fail (`incomplete_translation`) | new | — |
| `078_the_cauchy-schwarz_inequality/dot_norm` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | Fail (`incomplete_translation`) | new | — |
| `070_the_perfect_number_theorem/perfect_number_theorem` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/has_integral_Fejer_kernel_half` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | Fail (`isabelle_error`) | new | new |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | Fail (`isabelle_error`) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | Fail (`isabelle_error`) | new | new |
| `077_sum_of_kth_powers/integrals_eq` | Pass | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | Fail (`isabelle_error`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/orthonormal_partial_sum_diff` | Fail (`isabelle_error`) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | Pass | new | new |
| `076_fourier_series/Riemann_lebesgue_sin_half` | Fail (`incomplete_translation`) | new | — |
| `094_the_law_of_cosines/cosine_law_triangle` | Fail (`isabelle_error`) | new | new |
| `084_morley_s_theorem/Morley` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | Fail (`isabelle_error`) | new | new |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/has_integral_Fejer_kernel` | Fail (`incomplete_translation`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | Pass | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | Fail (`isabelle_error`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | Pass | new | new |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/Euler_polyhedral_cone` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | Fail (`incomplete_translation`) | new | — |
| `089_the_factor_and_remainder_theorems/pderiv_add` | Fail (`isabelle_error`) | new | new |
| `098_bertrand_s_postulate/ln_fact` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/Euler_characterstic_lemma` | Fail (`incomplete_translation`) | new | — |
| `092_pick_s_theorem/pick` | Pass | new | new |
| `076_fourier_series/square_integrable_trigonometric_set` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton` | Pass | new | new |
| `077_sum_of_kth_powers/sum_diff` | Pass | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | Pass | new | new |
| `013_polyhedron_formula/Union_hyperplane_cells` | Fail (`isabelle_error`) | new | new |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | Fail (`isabelle_error`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | Pass | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | Pass | new | new |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | Fail (`incomplete_translation`) | new | — |
| `078_the_cauchy-schwarz_inequality/norm_le` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | Fail (`isabelle_error`) | new | new |
| `055_product_of_segments_of_chords/product_of_chord_segments` | Fail (`isabelle_error`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | Fail (`incomplete_translation`) | new | — |
| `030_the_ballot_problem/valid_countings` | Fail (`incomplete_translation`) | new | — |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | Pass | new | new |
| `098_bertrand_s_postulate/psi_bounds_induct` | Fail (`incomplete_translation`) | new | — |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/integral_tweak_ends` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/simple_Fourier_convergence_periodic` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/Riemann_localization` | Pass | new | new |
| `076_fourier_series/Weierstrass_trig_polynomial` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | Pass | new | new |
| `013_polyhedron_formula/finite_hyperplane_cells` | Pass | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_even` | Fail (`incomplete_translation`) | new | — |
| `005_the_prime_number_theorem/mertens_summable` | Fail (`incomplete_translation`) | new | — |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | Fail (`isabelle_error`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | Fail (`timeout`) | new | new |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/Fourier_series_l2_summable` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | Pass | new | new |
| `088_derangements_formula/card_derangements` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/Fejer_kernel_pos_le` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/Euler_Poincare_lemma` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/Riemann_lebesgue_sin` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/Fourier_sum_0` | Fail (`isabelle_error`) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | Pass | new | new |
| `013_polyhedron_formula/Euler_relation` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/Fourier_Dini_test` | Fail (`incomplete_translation`) | new | — |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | Fail (`isabelle_error`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | Fail (`isabelle_error`) | new | new |
| `011_the_infinitude_of_primes/prime_odd_nat` | Fail (`isabelle_error`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | Pass | new | new |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | Pass | new | new |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | Pass | new | new |
| `013_polyhedron_formula/hyperplane_equiv_Un` | Pass | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | Fail (`isabelle_error`) | new | new |
| `094_the_law_of_cosines/sine_law_triangle` | Fail (`isabelle_error`) | new | new |
| `083_the_friendship_theorem/even_card_set` | Fail (`isabelle_error`) | new | new |
| `076_fourier_series/trigonometric_set_even` | Pass | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | Pass | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | Fail (`isabelle_error`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | Fail (`incomplete_translation`) | new | — |
| `076_fourier_series/orthonormal_optimal_partial_sum` | Fail (`isabelle_error`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | Fail (`timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | Pass | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/itpeval`.
