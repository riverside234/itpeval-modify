# hundred-theorems · draft · native search

Model **gpt-6.1-terra** · Thinking level **high**

Seed **42** · **100/325** sampled · Sample `a129eda26872` · Elapsed time **1023.1 s** this invocation

The population leaves out 25 extracted targets, because Isabelle already loads their theory with its proofs (`Ramsey`, `Set`). They cannot be checked in isolation.

It also leaves out `Hermite_Lindemann'`, `Hermite_Lindemann_aux4`, `transcendental_pi`, because their HOL Light proofs are too long for a model request.

Verified **65/100 (65.0%)** · Failed **35** · Blocked before Sketch **0**

Files passed **9/20 (45.0%)** · A file passes only if all theorems sampled from it pass.

| Failure category | Targets |
|---|---:|
| hammer_timeout | 21 |
| sketch_step_failure | 11 |
| rejected_proof | 3 |

[Failure summary](failure/hundred-theorems-n100-seed-42-draft.md)

## Work this invocation

- Reused 100 contexts, 0 Drafts, 0 Sketches and 0 proof results. Checked 100 Sketches.
- Draft and Sketch model `gpt-6.1-terra` (api, high, concurrency 20)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Draft | 100 | 444,866 | 0 | 208,827 | 100/100 |
| Sketch | 100 | 372,094 | 154,880 | 343,468 | 100/100 |

Median per target for new work — Draft 25.1 s, Sketch 43.9 s, verification including completion 45.4 s.

- Schedule **overlap** with a shared limit of 60 workers
- Isabelle context worker limit 32
- Isabelle proof worker limit 32
- Draft prompt `draft_request_p2`
- Sketch prompt `hundred_theorems_dsp_isabelle2026_draft_p12`
- Source helper proofs 299 across 86 targets

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `005_the_prime_number_theorem` | 0/2 | Fail |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c` | 3/5 | Fail |
| `011_the_infinitude_of_primes` | 7/7 | Pass |
| `013_polyhedron_formula` | 12/16 | Fail |
| `015_the_fundamental_theorem_of_integral_calculus` | 2/2 | Pass |
| `030_the_ballot_problem` | 1/2 | Fail |
| `036_brouwer_fixed_point_theorem` | 7/10 | Fail |
| `055_product_of_segments_of_chords` | 1/1 | Pass |
| `070_the_perfect_number_theorem` | 0/1 | Fail |
| `076_fourier_series` | 7/21 | Fail |
| `077_sum_of_kth_powers` | 2/2 | Pass |
| `078_the_cauchy-schwarz_inequality` | 7/7 | Pass |
| `083_the_friendship_theorem` | 1/1 | Pass |
| `084_morley_s_theorem` | 0/1 | Fail |
| `088_derangements_formula` | 1/2 | Fail |
| `089_the_factor_and_remainder_theorems` | 6/7 | Fail |
| `092_pick_s_theorem` | 1/1 | Pass |
| `094_the_law_of_cosines` | 2/2 | Pass |
| `098_bertrand_s_postulate` | 3/8 | Fail |
| `100_descartes_rule_of_signs` | 2/2 | Pass |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Baseline | Final outcome | Sketch | Verification |
|---|---|---|---|---|
| `100_descartes_rule_of_signs/sign_changes_two` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/constructible_radical_sqrt` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare_2` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/ln_primefact` | — | Pass (native) | new | new |
| `088_derangements_formula/derangements_formula` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_offset_Dirichlet_kernel_half` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/perfect_number_theorem` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel_half` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_weak` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_power_exp_nat` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/integrals_eq` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_Fejer_Cesaro_summable_simple` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/orthonormal_partial_sum_diff` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_lebesgue_sin_half` | — | Pass (native) | new | new |
| `094_the_law_of_cosines/cosine_law_triangle` | — | Pass (native) | new | new |
| `084_morley_s_theorem/Morley` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_ball` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact_conv_mangoldt` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/rel_frontier_retract_of_punctured_affine_hull` | — | Pass (native) | new | new |
| `076_fourier_series/has_integral_Fejer_kernel` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/finite_radicals` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_minus` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set_mul_absolutely_integrable` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_polyhedral_cone` | — | Fail (`rejected_proof`) | new | new |
| `076_fourier_series/differentiable_Fourier_convergence_periodic` | — | Fail (`sketch_step_failure`) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_add` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_fact` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_characterstic_lemma` | — | Fail (`rejected_proof`) | new | new |
| `092_pick_s_theorem/pick` | — | Pass (native) | new | new |
| `076_fourier_series/square_integrable_trigonometric_set` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_singleton` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/sum_diff` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_restrict_hyperplane_cells` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Union_hyperplane_cells` | — | Pass (native) | new | new |
| `005_the_prime_number_theorem/analytic_zeta_derivdiff` | — | Fail (`hammer_timeout`) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_add` | — | Pass (native) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_path_connected` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_sum_limit_Fejer_kernel_half` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_relatively_open` | — | Pass (native) | new | new |
| `055_product_of_segments_of_chords/product_of_chord_segments` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/radical_sqrt_line_circle_intersection` | — | Fail (`sketch_step_failure`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp` | — | Pass (native) | new | new |
| `030_the_ballot_problem/valid_countings` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integral_cmul` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_induct` | — | Fail (`hammer_timeout`) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/not_in_own_radicals` | — | Pass (native) | new | new |
| `076_fourier_series/integral_tweak_ends` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/simple_Fourier_convergence_periodic` | — | Fail (`sketch_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/Cauchy_Schwarz_ineq2` | — | Pass (native) | new | new |
| `076_fourier_series/Riemann_localization` | — | Pass (native) | new | new |
| `076_fourier_series/Weierstrass_trig_polynomial` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_homotopically_trivial_null` | — | Fail (`hammer_timeout`) | new | new |
| `013_polyhedron_formula/hyperplane_cell_Int_open_affine` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cell_cellcomplex` | — | Pass (native) | new | new |
| `013_polyhedron_formula/finite_hyperplane_cells` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/fact_psi_bound_even` | — | Fail (`hammer_timeout`) | new | new |
| `005_the_prime_number_theorem/mertens_summable` | — | Fail (`hammer_timeout`) | new | new |
| `030_the_ballot_problem/valid_countings_Suc_Suc` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_pos` | — | Fail (`hammer_timeout`) | new | new |
| `100_descartes_rule_of_signs/even_sign_changes_iff` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_series_l2_summable` | — | Fail (`sketch_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_path_connected` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | — | Pass (native) | new | new |
| `088_derangements_formula/card_derangements` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Fejer_kernel_pos_le` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_Poincare_lemma` | — | Fail (`hammer_timeout`) | new | new |
| `076_fourier_series/Riemann_lebesgue_sin` | — | Fail (`sketch_step_failure`) | new | new |
| `076_fourier_series/Fourier_sum_0` | — | Fail (`sketch_step_failure`) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_sum_right` | — | Pass (native) | new | new |
| `013_polyhedron_formula/Euler_relation` | — | Pass (native) | new | new |
| `076_fourier_series/Fourier_Dini_test` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/brouwer_cube` | — | Fail (`rejected_proof`) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Compl` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_cellcomplex_Inter` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_odd_nat` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | — | Pass (native) | new | new |
| `013_polyhedron_formula/nonempty_hyperplane_cell` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/gcd_bezout_sum_nat` | — | Pass (native) | new | new |
| `013_polyhedron_formula/hyperplane_equiv_Un` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_iszero` | — | Pass (native) | new | new |
| `094_the_law_of_cosines/sine_law_triangle` | — | Pass (native) | new | new |
| `083_the_friendship_theorem/even_card_set` | — | Pass (native) | new | new |
| `076_fourier_series/trigonometric_set_even` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | — | Pass (native) | new | new |
| `008_the_impossibility_of_trisecting_the_angle_and_doubling_the_c/impossibility_of_doubling_the_cube_lemma` | — | Fail (`sketch_step_failure`) | new | new |
| `036_brouwer_fixed_point_theorem/homotopy_eqv_rel_frontier_punctured_affine_hull` | — | Pass (native) | new | new |
| `076_fourier_series/orthonormal_optimal_partial_sum` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_simply_connected` | — | Fail (`hammer_timeout`) | new | new |
| `036_brouwer_fixed_point_theorem/retract_of_locally_compact` | — | Pass (native) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n100-seed-42/draft`.
