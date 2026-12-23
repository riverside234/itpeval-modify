# hundred-theorems · expand · native search

Seed **42** · **60/133** sampled · Elapsed time **1038.7 s** this invocation

The population leaves out 24 extracted targets from theories in Isabelle's Main (`Set`). Isabelle always loads their proofs, so they cannot be checked in isolation.

Verified **34/60 (56.7%)** · Failed **26** · Blocked before Sketch **0**

| Failure category | Targets |
|---|---:|
| hammer_timeout | 16 |
| sketch_step_failure | 10 |

[Failure summary](failure/hundred-theorems-n60-seed-42-expand.md)

## Work this invocation

- Reused 0 contexts, 0 Sketches and 0 proof results. Checked 60 Sketches.
- Sketch model `gpt-6.1-terra` (api, high, concurrency 25)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Sketch | 60 | 285,114 | 106,613 | 224,988 | 60/60 |

Median per target for new work — Sketch 55.2 s, verification including completion 111.7 s.

- Schedule **overlap** with a shared limit of 60 workers
- Isabelle context worker limit 34
- Isabelle proof worker limit 34
- Sketch prompt `hundred_theorems_dsp_isabelle2026_direct_p11_expand_p2`
- Source helper proofs 208 across 54 targets

<details>
<summary>Theorem results</summary>

| Theorem | Baseline | Final outcome | Sketch | Verification |
|---|---|---|---|---|
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/transcendental_liouville_constant` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/coprime_bezout_strong` | — | Pass (native) | new | new |
| `088_derangements_formula/count_derangements` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_gt_square` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` | — | Fail (`sketch_step_failure`) | new | new |
| `030_the_ballot_problem/valid_countings` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_mult` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_ge_2_nat` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_IVT_neg` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_split` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/ln_primefact` | — | Fail (`hammer_timeout`) | new | new |
| `088_derangements_formula/card_derangements` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_factor_nat` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_mult` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/inner_gt_zero_iff` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/bigger_prime` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/bezout_prime` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_double_lemma` | — | Fail (`sketch_step_failure`) | new | new |
| `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` | — | Fail (`hammer_timeout`) | new | new |
| `019_four_squares_theorem/sum_of_four_squares` | — | Pass (native) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_le_square` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/order_root` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_induct` | — | Fail (`hammer_timeout`) | new | new |
| `088_derangements_formula/derangements_formula` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/rsum_bound` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_eq_0_iff_dvd` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/pderiv_power_Suc` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_add` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/psi_expansion_cutoff` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/dot_norm_neg` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/theta_double_lemma` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_theta` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained_induct` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_sqrt` | — | Fail (`hammer_timeout`) | new | new |
| `003_the_denumerability_of_the_rational_numbers/rat_denum` | — | Pass (native) | new | new |
| `089_the_factor_and_remainder_theorems/poly_smult` | — | Pass (native) | new | new |
| `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/fact_expand_psi` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/psi_bounds_sustained` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/Euclid_book9_prop36` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_squarefree_decomp_order` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/two_is_prime_nat` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_mono` | — | Fail (`hammer_timeout`) | new | new |
| `089_the_factor_and_remainder_theorems/poly_minus` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare_2` | — | Fail (`sketch_step_failure`) | new | new |
| `098_bertrand_s_postulate/overpower_lemma` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/sum_binomial_times_bernoulli` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_factorization_nat` | — | Pass (native) | new | new |
| `077_sum_of_kth_powers/diff_bernpoly` | — | Fail (`hammer_timeout`) | new | new |
| `070_the_perfect_number_theorem/perfect_number_theorem` | — | Fail (`hammer_timeout`) | new | new |
| `098_bertrand_s_postulate/ln_fact_bounds` | — | Fail (`hammer_timeout`) | new | new |
| `030_the_ballot_problem/all_countings` | — | Fail (`hammer_timeout`) | new | new |
| `011_the_infinitude_of_primes/chinese_remainder` | — | Fail (`hammer_timeout`) | new | new |
| `078_the_cauchy-schwarz_inequality/norm_eq` | — | Pass (native) | new | new |
| `083_the_friendship_theorem/even_card_set` | — | Fail (`sketch_step_failure`) | new | new |
| `011_the_infinitude_of_primes/prime_power_cancel` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_residues_compare` | — | Pass (native) | new | new |
| `011_the_infinitude_of_primes/prime_dvd_fact_iff` | — | Pass (native) | new | new |
| `098_bertrand_s_postulate/psi_ubound_log` | — | Fail (`sketch_step_failure`) | new | new |
| `034_divergence_of_the_harmonic_series/not_convergent_harm` | — | Fail (`hammer_timeout`) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n60-seed-42/expand`.
