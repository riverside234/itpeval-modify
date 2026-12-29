# babel-formal · itpeval · direct translation

Model **gpt-6.1-terra** · Thinking level **medium**

Seed **42** · **163/163** sampled · Sample `e7cdd3760a67` · Elapsed time **1465.7 s** this invocation

Accepted by Isabelle **116/163 (71.2%)** · Failed **47**

Files passed **3/16 (18.8%)** · A file passes only if all theorems sampled from it pass.

A translation passes when Isabelle accepts the complete theory. As in ITPEval, nothing compares its theorem with the reference statement.

Passes that used something ITPEval's own check does not allow — Unicode symbols (104), more than 120 s (2).

| Failure category | Targets |
|---|---:|
| isabelle_error | 27 |
| timeout | 20 |

[Failure summary](failure/babel-formal-n163-seed-42-itpeval.md)

## Work this invocation

- Reused 0 translations and 0 Isabelle results. Built 163 theories.
- Translation model `gpt-6.1-terra` (api, medium, Batch API)

| Stage | Attempts | Input tokens | Input from cache | Output tokens | Usage reported |
|---|---:|---:|---:|---:|---:|
| Translation | 163 | 143,654 | 0 | 213,242 | 163/163 |

Median per target for new work — Isabelle build 30.7 s.

- Isabelle worker limit 60, at most 1200 s per theory
- Prompt `itpeval_proofs`

<details>
<summary>File results</summary>

| File | Theorems passed | Outcome |
|---|---:|---|
| `circle_average` | 16/17 | Fail |
| `comp_commute` | 10/10 | Pass |
| `galois` | 21/22 | Fail |
| `graph_paths` | 7/9 | Fail |
| `group` | 14/17 | Fail |
| `ideals` | 1/2 | Fail |
| `inner_product` | 5/6 | Fail |
| `integral_comp_neg_Iic` | 4/16 | Fail |
| `lattice_like` | 4/6 | Fail |
| `limits_uniqueness` | 1/2 | Fail |
| `linear_map` | 3/4 | Fail |
| `polynomial` | 14/19 | Fail |
| `probability` | 3/12 | Fail |
| `set_algebra` | 4/4 | Pass |
| `supinf` | 0/8 | Fail |
| `zero_le_one_elem` | 9/9 | Pass |

</details>

<details>
<summary>Theorem results</summary>

| Theorem | Outcome | Translation | Isabelle build |
|---|---|---|---|
| `galois/add_cancel_r` | Fail (`isabelle_error`) | new | new |
| `circle_average/circleAverage_comm_add` | Pass | new | new |
| `group/stabilizer_conjugate` | Pass | new | new |
| `group/inv_mul` | Fail (`isabelle_error`) | new | new |
| `graph_paths/reverse_path` | Fail (`timeout`) | new | new |
| `galois/gal_isSolvable_quadruple_tower` | Pass | new | new |
| `comp_commute/comp_id_r` | Pass | new | new |
| `probability/prob_union_comm` | Pass | new | new |
| `comp_commute/commute_with_id_l` | Pass | new | new |
| `supinf/limit_inv_succ` | Fail (`timeout`) | new | new |
| `linear_map/im_smul` | Pass | new | new |
| `circle_average/circleAverage_fun_add` | Pass | new | new |
| `circle_average/circleAverage_const` | Pass | new | new |
| `comp_commute/commute_with_id_r` | Pass | new | new |
| `graph_paths/path_trans` | Pass | new | new |
| `group/act_inv_r` | Pass | new | new |
| `polynomial/sub_eq_zero_l` | Pass | new | new |
| `zero_le_one_elem/matrix_le_trans` | Pass | new | new |
| `set_algebra/de_morgan_union` | Pass | new | new |
| `graph_paths/concat_edge_left` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_le` | Pass | new | new |
| `linear_map/im_add` | Pass | new | new |
| `graph_paths/reverse_in_Erev` | Fail (`timeout`) | new | new |
| `polynomial/eval_X_minus` | Pass | new | new |
| `group/stabilizer_conjugate_orbit` | Pass | new | new |
| `circle_average/circleAverage_add_assoc` | Pass | new | new |
| `galois/gal_isSolvable_triple_tower` | Pass | new | new |
| `supinf/rabs_pos` | Fail (`isabelle_error`) | new | new |
| `integral_comp_neg_Iic/preimage_comp` | Pass | new | new |
| `probability/prob_diff` | Fail (`isabelle_error`) | new | new |
| `galois/gal_isSolvable_tower_split` | Pass | new | new |
| `supinf/inv_succ_pos` | Fail (`isabelle_error`) | new | new |
| `integral_comp_neg_Iic/lt_trans_strict` | Fail (`timeout`) | new | new |
| `zero_le_one_elem/matrix_eq_refl` | Pass | new | new |
| `supinf/le_lim` | Fail (`timeout`) | new | new |
| `integral_comp_neg_Iic/sigma_preimage_neg_Ioi` | Fail (`timeout`) | new | new |
| `circle_average/circleAverage_shift` | Pass | new | new |
| `galois/mul_cancel_r` | Pass | new | new |
| `probability/law_total_prob` | Fail (`isabelle_error`) | new | new |
| `galois/mul_cancel_l` | Pass | new | new |
| `inner_product/ip_add_add` | Pass | new | new |
| `galois/gal_isSolvable_mutual_split` | Pass | new | new |
| `lattice_like/sup_assoc` | Pass | new | new |
| `circle_average/circleAverage_center_independent` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_bilinear` | Fail (`timeout`) | new | new |
| `group/act_inv` | Pass | new | new |
| `group/orbit_sym` | Pass | new | new |
| `circle_average/circleMap_add` | Pass | new | new |
| `galois/zero_add` | Pass | new | new |
| `circle_average/circleAverage_linear` | Pass | new | new |
| `zero_le_one_elem/matrix_le_refl` | Pass | new | new |
| `galois/gal_isSolvable_three_step_map` | Pass | new | new |
| `limits_uniqueness/limit_unique` | Fail (`isabelle_error`) | new | new |
| `inner_product/ip_sub_sub` | Fail (`isabelle_error`) | new | new |
| `inner_product/ip_neg_right` | Pass | new | new |
| `galois/mul_inv_r` | Pass | new | new |
| `group/stabilizer_mul` | Fail (`isabelle_error`) | new | new |
| `comp_commute/comp_assoc` | Pass | new | new |
| `integral_comp_neg_Iic/preimage_neg_Ioi` | Fail (`timeout`) | new | new |
| `supinf/unique_max` | Fail (`timeout`) | new | new |
| `polynomial/mynat_add_zero_r` | Pass | new | new |
| `integral_comp_neg_Iic/integral_sub` | Fail (`timeout`) | new | new |
| `galois/gal_isSolvable_double_tower` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_split` | Fail (`timeout`) | new | new |
| `polynomial/X_minus_nonzero` | Pass | new | new |
| `polynomial/degree_factorisation` | Pass | new | new |
| `lattice_like/inf_assoc` | Pass | new | new |
| `polynomial/root_scale_constant` | Pass | new | new |
| `set_algebra/de_morgan_inter` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_sym` | Pass | new | new |
| `polynomial/mynat_add_S_r` | Pass | new | new |
| `inner_product/parallelogram` | Pass | new | new |
| `probability/prob_union_indep` | Pass | new | new |
| `comp_commute/commute_transport_left_id` | Pass | new | new |
| `galois/mul_one_r` | Pass | new | new |
| `polynomial/root_of_product` | Fail (`isabelle_error`) | new | new |
| `supinf/add_sub_cancel_r` | Fail (`timeout`) | new | new |
| `integral_comp_neg_Iic/lt_irrefl` | Fail (`timeout`) | new | new |
| `galois/gal_isSolvable_of_split` | Pass | new | new |
| `inner_product/pythagoras` | Pass | new | new |
| `circle_average/circleAverage_idempotent` | Pass | new | new |
| `polynomial/poly_of_roots_nonzero` | Fail (`isabelle_error`) | new | new |
| `comp_commute/commute_transport_right_id` | Pass | new | new |
| `polynomial/mynat_add_S_left` | Pass | new | new |
| `galois/gal_isSolvable_map_poly` | Pass | new | new |
| `integral_comp_neg_Iic/preimage_neg_Iic` | Fail (`timeout`) | new | new |
| `supinf/inf_lt` | Fail (`isabelle_error`) | new | new |
| `integral_comp_neg_Iic/sigma_empty` | Fail (`timeout`) | new | new |
| `lattice_like/inf_comm` | Pass | new | new |
| `probability/indep_compl_right` | Fail (`isabelle_error`) | new | new |
| `zero_le_one_elem/zero_le_one_elem` | Pass | new | new |
| `galois/gal_isSolvable_two_step_map` | Pass | new | new |
| `supinf/le_of_le_add_eps` | Fail (`isabelle_error`) | new | new |
| `integral_comp_neg_Iic/sigma_nonneg` | Fail (`timeout`) | new | new |
| `circle_average/circleAverage_center_eq` | Pass | new | new |
| `probability/prob_bigUnion_disjoint` | Fail (`isabelle_error`) | new | new |
| `graph_paths/concat_edge_right` | Pass | new | new |
| `group/stabilizer_one` | Pass | new | new |
| `polynomial/mynat_succ_le_succ` | Pass | new | new |
| `galois/add_cancel_l` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_abs_bound` | Pass | new | new |
| `group/inv_eq_of_mul_eq_one` | Pass | new | new |
| `galois/gal_isSolvable_split_tower` | Pass | new | new |
| `probability/prob_union_idem` | Fail (`isabelle_error`) | new | new |
| `probability/indep_symm` | Fail (`timeout`) | new | new |
| `integral_comp_neg_Iic/preimage_union` | Pass | new | new |
| `circle_average/circleAverage_shift_commute` | Pass | new | new |
| `linear_map/ker_smul` | Fail (`isabelle_error`) | new | new |
| `inner_product/ip_neg_left` | Pass | new | new |
| `comp_commute/comp_id_l` | Pass | new | new |
| `probability/indep_compl_both` | Pass | new | new |
| `group/orbit_trans` | Pass | new | new |
| `integral_comp_neg_Iic/integral_neg` | Fail (`timeout`) | new | new |
| `circle_average/circleMap_zero` | Pass | new | new |
| `group/mul_right_cancel` | Pass | new | new |
| `polynomial/mynat_add_O_left` | Pass | new | new |
| `polynomial/mynat_add_comm` | Pass | new | new |
| `group/mul_rotate'` | Pass | new | new |
| `graph_paths/concat3` | Pass | new | new |
| `lattice_like/inf_absorption` | Fail (`timeout`) | new | new |
| `group/mul_left_cancel` | Pass | new | new |
| `galois/inv_unique` | Pass | new | new |
| `graph_paths/edge_path` | Pass | new | new |
| `polynomial/roots_le_degree` | Fail (`isabelle_error`) | new | new |
| `circle_average/circleAverage_zero` | Pass | new | new |
| `ideals/inter_isIdeal` | Pass | new | new |
| `galois/gal_isSolvable_map_poly_comp` | Pass | new | new |
| `graph_paths/path_refl` | Pass | new | new |
| `lattice_like/sup_absorption` | Fail (`timeout`) | new | new |
| `circle_average/circleAverage_center_comm` | Pass | new | new |
| `polynomial/deg_poly_of_roots` | Pass | new | new |
| `set_algebra/inter_distrib_left` | Pass | new | new |
| `zero_le_one_elem/matrix_eq_trans` | Pass | new | new |
| `zero_le_one_elem/matrix_le_antisymm` | Pass | new | new |
| `group/orbit_refl` | Pass | new | new |
| `linear_map/ker_add` | Pass | new | new |
| `ideals/sum_isIdeal` | Fail (`isabelle_error`) | new | new |
| `comp_commute/commute_symm` | Pass | new | new |
| `circle_average/circleAverage_add_const` | Pass | new | new |
| `integral_comp_neg_Iic/sigma_le_monotone` | Fail (`isabelle_error`) | new | new |
| `probability/indep_compl_left` | Fail (`isabelle_error`) | new | new |
| `group/stabilizer_inv` | Pass | new | new |
| `galois/gal_isSolvable_tower` | Pass | new | new |
| `polynomial/root_factor` | Pass | new | new |
| `graph_paths/cycle_refl` | Pass | new | new |
| `comp_commute/commute_congr` | Pass | new | new |
| `circle_average/circleAverage_add` | Pass | new | new |
| `polynomial/mynat_zero_le` | Pass | new | new |
| `polynomial/root_transfer` | Fail (`isabelle_error`) | new | new |
| `comp_commute/commute_refl` | Pass | new | new |
| `zero_le_one_elem/Zero_le_One_matrix` | Pass | new | new |
| `polynomial/root_factor_list` | Fail (`isabelle_error`) | new | new |
| `galois/gal_isSolvable_map_after_split` | Pass | new | new |
| `group/orbit_partition` | Pass | new | new |
| `probability/prob_bigUnion_disjoint_zero` | Fail (`isabelle_error`) | new | new |
| `circle_average/circleAverage_of_zero_integral` | Fail (`isabelle_error`) | new | new |
| `integral_comp_neg_Iic/preimage_inter` | Pass | new | new |
| `probability/bayes_symm` | Fail (`isabelle_error`) | new | new |
| `set_algebra/inter_distrib_right` | Pass | new | new |
| `galois/inv_involutive` | Pass | new | new |
| `limits_uniqueness/abs_sub_triangle` | Pass | new | new |
| `lattice_like/sup_comm` | Pass | new | new |
| `group/inv_inv` | Fail (`isabelle_error`) | new | new |

</details>

Run artifacts under `eval/results/hol_light_to_isabelle_v2/context_helpers/sampled/n163-seed-42/itpeval`.
