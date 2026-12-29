# babel-formal · itpeval-statement · no search

Model **claude-sonnet-5-5** · Thinking level **medium**

Seed **42** · **163/163** sampled · Sample `e7cdd3760a67` · Elapsed time **648.0 s** this invocation

Verified **88/163 (54.0%)** · Failed **75** · Blocked before the request **0**

Files passed **1/16 (6.2%)** · A file passes only if all theorems sampled from it pass.

Isabelle runs each proof as it stands, in the original context and against the reference statement. A pass proves the reference theorem.

| Failure category | Targets |
|---|---:|
| rejected_proof | 56 |
| translation_step_failure | 15 |
| timeout | 3 |
| translation_error | 1 |

[Failure summary](failure/babel-formal-n163-seed-42-itpeval-statement-claude-sonnet-5-5.md)

## Work this invocation

- Reused 163 contexts, 0 translations and 0 Isabelle results. Checked 114 translations.
- Translation model `claude-sonnet-5-5` (api, medium, Batch API)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Translation | 163 | 443,957 | 0 | 41,794 | 163/163 |

Median per target for new work — Isabelle check 39.2 s.

- Schedule **staged** with a shared limit of 60 workers
- Isabelle context worker limit 32
- Translation prompt `itpeval_statement_p1`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `circle_average` | 8/17 | Fail |
| `comp_commute` | 6/10 | Fail |
| `galois` | 6/22 | Fail |
| `graph_paths` | 6/9 | Fail |
| `group` | 6/17 | Fail |
| `ideals` | 0/2 | Fail |
| `inner_product` | 3/6 | Fail |
| `integral_comp_neg_Iic` | 12/16 | Fail |
| `lattice_like` | 3/6 | Fail |
| `limits_uniqueness` | 0/2 | Fail |
| `linear_map` | 2/4 | Fail |
| `polynomial` | 14/19 | Fail |
| `probability` | 8/12 | Fail |
| `set_algebra` | 4/4 | Pass |
| `supinf` | 5/8 | Fail |
| `zero_le_one_elem` | 5/9 | Fail |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Outcome | Translation | Isabelle check |
|---|---|---|---|
| `galois/add_cancel_r` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_comm_add` | Fail (`rejected_proof`) | new | — |
| `group/stabilizer_conjugate` | Fail (`rejected_proof`) | new | — |
| `group/inv_mul` | Fail (`translation_step_failure`) | new | new |
| `graph_paths/reverse_path` | Fail (`rejected_proof`) | new | — |
| `galois/gal_isSolvable_quadruple_tower` | Pass | new | new |
| `comp_commute/comp_id_r` | Pass | new | new |
| `probability/prob_union_comm` | Fail (`rejected_proof`) | new | — |
| `comp_commute/commute_with_id_l` | Fail (`translation_step_failure`) | new | new |
| `supinf/limit_inv_succ` | Pass | new | new |
| `linear_map/im_smul` | Pass | new | new |
| `circle_average/circleAverage_fun_add` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_const` | Fail (`rejected_proof`) | new | — |
| `comp_commute/commute_with_id_r` | Fail (`translation_step_failure`) | new | new |
| `graph_paths/path_trans` | Pass | new | new |
| `group/act_inv_r` | Fail (`translation_step_failure`) | new | new |
| `polynomial/sub_eq_zero_l` | Fail (`rejected_proof`) | new | — |
| `zero_le_one_elem/matrix_le_trans` | Pass | new | new |
| `set_algebra/de_morgan_union` | Pass | new | new |
| `graph_paths/concat_edge_left` | Fail (`timeout`) | new | new |
| `zero_le_one_elem/matrix_eq_le` | Pass | new | new |
| `linear_map/im_add` | Pass | new | new |
| `graph_paths/reverse_in_Erev` | Pass | new | new |
| `polynomial/eval_X_minus` | Pass | new | new |
| `group/stabilizer_conjugate_orbit` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_add_assoc` | Pass | new | new |
| `galois/gal_isSolvable_triple_tower` | Pass | new | new |
| `supinf/rabs_pos` | Fail (`rejected_proof`) | new | new |
| `integral_comp_neg_Iic/preimage_comp` | Pass | new | new |
| `probability/prob_diff` | Pass | new | new |
| `galois/gal_isSolvable_tower_split` | Fail (`rejected_proof`) | new | — |
| `supinf/inv_succ_pos` | Pass | new | new |
| `integral_comp_neg_Iic/lt_trans_strict` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_refl` | Fail (`rejected_proof`) | new | — |
| `supinf/le_lim` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_preimage_neg_Ioi` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_shift` | Fail (`rejected_proof`) | new | — |
| `galois/mul_cancel_r` | Pass | new | new |
| `probability/law_total_prob` | Pass | new | new |
| `galois/mul_cancel_l` | Fail (`rejected_proof`) | new | — |
| `inner_product/ip_add_add` | Fail (`translation_step_failure`) | new | new |
| `galois/gal_isSolvable_mutual_split` | Fail (`rejected_proof`) | new | — |
| `lattice_like/sup_assoc` | Pass | new | new |
| `circle_average/circleAverage_center_independent` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_bilinear` | Pass | new | new |
| `group/act_inv` | Fail (`rejected_proof`) | new | — |
| `group/orbit_sym` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleMap_add` | Pass | new | new |
| `galois/zero_add` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_linear` | Pass | new | new |
| `zero_le_one_elem/matrix_le_refl` | Pass | new | new |
| `galois/gal_isSolvable_three_step_map` | Fail (`translation_step_failure`) | new | new |
| `limits_uniqueness/limit_unique` | Fail (`rejected_proof`) | new | new |
| `inner_product/ip_sub_sub` | Fail (`rejected_proof`) | new | — |
| `inner_product/ip_neg_right` | Pass | new | new |
| `galois/mul_inv_r` | Pass | new | new |
| `group/stabilizer_mul` | Fail (`translation_step_failure`) | new | new |
| `comp_commute/comp_assoc` | Pass | new | new |
| `integral_comp_neg_Iic/preimage_neg_Ioi` | Fail (`rejected_proof`) | new | new |
| `supinf/unique_max` | Pass | new | new |
| `polynomial/mynat_add_zero_r` | Pass | new | new |
| `integral_comp_neg_Iic/integral_sub` | Pass | new | new |
| `galois/gal_isSolvable_double_tower` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_split` | Pass | new | new |
| `polynomial/X_minus_nonzero` | Fail (`rejected_proof`) | new | — |
| `polynomial/degree_factorisation` | Pass | new | new |
| `lattice_like/inf_assoc` | Fail (`translation_step_failure`) | new | new |
| `polynomial/root_scale_constant` | Pass | new | new |
| `set_algebra/de_morgan_inter` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_sym` | Pass | new | new |
| `polynomial/mynat_add_S_r` | Pass | new | new |
| `inner_product/parallelogram` | Pass | new | new |
| `probability/prob_union_indep` | Pass | new | new |
| `comp_commute/commute_transport_left_id` | Pass | new | new |
| `galois/mul_one_r` | Fail (`rejected_proof`) | new | — |
| `polynomial/root_of_product` | Pass | new | new |
| `supinf/add_sub_cancel_r` | Fail (`rejected_proof`) | new | new |
| `integral_comp_neg_Iic/lt_irrefl` | Pass | new | new |
| `galois/gal_isSolvable_of_split` | Fail (`rejected_proof`) | new | — |
| `inner_product/pythagoras` | Pass | new | new |
| `circle_average/circleAverage_idempotent` | Fail (`rejected_proof`) | new | — |
| `polynomial/poly_of_roots_nonzero` | Pass | new | new |
| `comp_commute/commute_transport_right_id` | Fail (`translation_step_failure`) | new | new |
| `polynomial/mynat_add_S_left` | Pass | new | new |
| `galois/gal_isSolvable_map_poly` | Fail (`rejected_proof`) | new | — |
| `integral_comp_neg_Iic/preimage_neg_Iic` | Fail (`rejected_proof`) | new | — |
| `supinf/inf_lt` | Fail (`rejected_proof`) | new | new |
| `integral_comp_neg_Iic/sigma_empty` | Fail (`rejected_proof`) | new | — |
| `lattice_like/inf_comm` | Pass | new | new |
| `probability/indep_compl_right` | Pass | new | new |
| `zero_le_one_elem/zero_le_one_elem` | Fail (`rejected_proof`) | new | — |
| `galois/gal_isSolvable_two_step_map` | Fail (`rejected_proof`) | new | — |
| `supinf/le_of_le_add_eps` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_nonneg` | Pass | new | new |
| `circle_average/circleAverage_center_eq` | Pass | new | new |
| `probability/prob_bigUnion_disjoint` | Fail (`rejected_proof`) | new | — |
| `graph_paths/concat_edge_right` | Pass | new | new |
| `group/stabilizer_one` | Pass | new | new |
| `polynomial/mynat_succ_le_succ` | Pass | new | new |
| `galois/add_cancel_l` | Fail (`rejected_proof`) | new | — |
| `integral_comp_neg_Iic/sigma_abs_bound` | Pass | new | new |
| `group/inv_eq_of_mul_eq_one` | Pass | new | new |
| `galois/gal_isSolvable_split_tower` | Fail (`rejected_proof`) | new | — |
| `probability/prob_union_idem` | Pass | new | new |
| `probability/indep_symm` | Fail (`rejected_proof`) | new | — |
| `integral_comp_neg_Iic/preimage_union` | Pass | new | new |
| `circle_average/circleAverage_shift_commute` | Fail (`rejected_proof`) | new | new |
| `linear_map/ker_smul` | Fail (`rejected_proof`) | new | — |
| `inner_product/ip_neg_left` | Fail (`rejected_proof`) | new | — |
| `comp_commute/comp_id_l` | Pass | new | new |
| `probability/indep_compl_both` | Pass | new | new |
| `group/orbit_trans` | Fail (`rejected_proof`) | new | — |
| `integral_comp_neg_Iic/integral_neg` | Pass | new | new |
| `circle_average/circleMap_zero` | Fail (`rejected_proof`) | new | — |
| `group/mul_right_cancel` | Pass | new | new |
| `polynomial/mynat_add_O_left` | Pass | new | new |
| `polynomial/mynat_add_comm` | Pass | new | new |
| `group/mul_rotate'` | Fail (`rejected_proof`) | new | — |
| `graph_paths/concat3` | Pass | new | new |
| `lattice_like/inf_absorption` | Fail (`translation_step_failure`) | new | new |
| `group/mul_left_cancel` | Pass | new | new |
| `galois/inv_unique` | Fail (`rejected_proof`) | new | new |
| `graph_paths/edge_path` | Pass | new | new |
| `polynomial/roots_le_degree` | Fail (`rejected_proof`) | new | — |
| `circle_average/circleAverage_zero` | Pass | new | new |
| `ideals/inter_isIdeal` | Fail (`rejected_proof`) | new | — |
| `galois/gal_isSolvable_map_poly_comp` | Fail (`rejected_proof`) | new | — |
| `graph_paths/path_refl` | Pass | new | new |
| `lattice_like/sup_absorption` | Pass | new | new |
| `circle_average/circleAverage_center_comm` | Fail (`translation_step_failure`) | new | new |
| `polynomial/deg_poly_of_roots` | Pass | new | new |
| `set_algebra/inter_distrib_left` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_trans` | Pass | new | new |
| `zero_le_one_elem/matrix_le_antisymm` | Fail (`translation_step_failure`) | new | new |
| `group/orbit_refl` | Fail (`rejected_proof`) | new | — |
| `linear_map/ker_add` | Fail (`translation_step_failure`) | new | new |
| `ideals/sum_isIdeal` | Fail (`rejected_proof`) | new | — |
| `comp_commute/commute_symm` | Fail (`translation_step_failure`) | new | new |
| `circle_average/circleAverage_add_const` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_le_monotone` | Pass | new | new |
| `probability/indep_compl_left` | Pass | new | new |
| `group/stabilizer_inv` | Fail (`rejected_proof`) | new | — |
| `galois/gal_isSolvable_tower` | Fail (`translation_step_failure`) | new | new |
| `polynomial/root_factor` | Fail (`translation_error`) | new | — |
| `graph_paths/cycle_refl` | Fail (`timeout`) | new | new |
| `comp_commute/commute_congr` | Pass | new | new |
| `circle_average/circleAverage_add` | Fail (`rejected_proof`) | new | — |
| `polynomial/mynat_zero_le` | Pass | new | new |
| `polynomial/root_transfer` | Pass | new | new |
| `comp_commute/commute_refl` | Pass | new | new |
| `zero_le_one_elem/Zero_le_One_matrix` | Fail (`rejected_proof`) | new | — |
| `polynomial/root_factor_list` | Fail (`rejected_proof`) | new | new |
| `galois/gal_isSolvable_map_after_split` | Fail (`rejected_proof`) | new | — |
| `group/orbit_partition` | Pass | new | new |
| `probability/prob_bigUnion_disjoint_zero` | Fail (`timeout`) | new | new |
| `circle_average/circleAverage_of_zero_integral` | Pass | new | new |
| `integral_comp_neg_Iic/preimage_inter` | Pass | new | new |
| `probability/bayes_symm` | Pass | new | new |
| `set_algebra/inter_distrib_right` | Pass | new | new |
| `galois/inv_involutive` | Pass | new | new |
| `limits_uniqueness/abs_sub_triangle` | Fail (`rejected_proof`) | new | — |
| `lattice_like/sup_comm` | Fail (`rejected_proof`) | new | — |
| `group/inv_inv` | Pass | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/context_helpers/sampled/n163-seed-42/itpeval-statement-claude-sonnet-5-5`.
