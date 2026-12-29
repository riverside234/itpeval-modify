# Failure summary

[Run summary](../babel-formal-n163-seed-42-itpeval.md)

**47 of 163 targets** did not verify.

## Isabelle build · `isabelle_error` (27)

Failed to apply initial proof method (line 55 of "Add_Cancel_R.thy"). using this

- `galois/add_cancel_r`

Failed to apply initial proof method (line 18 of "Inv_Mul.thy"). using this

- `group/inv_mul`

Type unification failed

- `supinf/rabs_pos`
- `supinf/inv_succ_pos`
- `probability/law_total_prob`

(∀x. addR (oppR x) x = zeroR) ∧

- `probability/prob_diff`

Failed to apply initial proof method (line 50 of "Limit_Unique.thy"). using this

- `limits_uniqueness/limit_unique`

Failed to finish proof (line 54 of "Ip_Sub_Sub.thy"). goal (1 subgoal)

- `inner_product/ip_sub_sub`

Failed to apply initial proof method (line 34 of "Stabilizer_Mul.thy"). using this

- `group/stabilizer_mul`

(∀x y z. addR (addR x y) z = addR x (addR y z)) ∧

- `polynomial/root_of_product`

Outer syntax error (line 64 of "Poly_Of_Roots_Nonzero.thy"): proposition expected,

- `polynomial/poly_of_roots_nonzero`

Outer syntax error (line 82 of "Inf_Lt.thy"): proposition expected,

- `supinf/inf_lt`

Type unification failed: Clash of types "_ ⇒ _" and "bool"

- `probability/indep_compl_right`
- `probability/indep_compl_left`

Bad arguments on lhs: "of_nat"

- `supinf/le_of_le_add_eps`

Inner syntax error (line 98 of "Prob_BigUnion_Disjoint.thy")

- `probability/prob_bigUnion_disjoint`

Inner syntax error (line 86 of "Prob_Union_Idem.thy")

- `probability/prob_union_idem`

Failed to apply initial proof method (line 30 of "Ker_Smul.thy"). using this

- `linear_map/ker_smul`

Failed to apply initial proof method (line 265 of "Roots_Le_Degree.thy"). using this

- `polynomial/roots_le_degree`

Failed to apply initial proof method (line 81 of "Sum_IsIdeal.thy"). using this

- `ideals/sum_isIdeal`

Outer syntax error (line 7 of "Sigma_Le_Monotone.thy"): command expected,

- `integral_comp_neg_Iic/sigma_le_monotone`

Failed to apply initial proof method (line 133 of "Root_Transfer.thy"). using this

- `polynomial/root_transfer`

Outer syntax error (line 96 of "Root_Factor_List.thy"): proposition expected,

- `polynomial/root_factor_list`

Outer syntax error (line 117 of "Prob_BigUnion_Disjoint_Zero.thy"): proposition expected,

- `probability/prob_bigUnion_disjoint_zero`

Failed to apply initial proof method (line 36 of "Circle_Average.thy"). using this

- `circle_average/circleAverage_of_zero_integral`

(∀x. addR x (oppR x) = zeroR) ∧

- `probability/bayes_symm`

Failed to apply initial proof method (line 28 of "INV_INV.thy"). using this

- `group/inv_inv`


## Isabelle build · `timeout` (20)

Isabelle did not finish within 1200 s

- `graph_paths/reverse_path`
- `supinf/limit_inv_succ`
- `graph_paths/reverse_in_Erev`
- `integral_comp_neg_Iic/lt_trans_strict`
- `supinf/le_lim`
- `integral_comp_neg_Iic/sigma_preimage_neg_Ioi`
- `integral_comp_neg_Iic/sigma_bilinear`
- `integral_comp_neg_Iic/preimage_neg_Ioi`
- `supinf/unique_max`
- `integral_comp_neg_Iic/integral_sub`
- `integral_comp_neg_Iic/sigma_split`
- `supinf/add_sub_cancel_r`
- `integral_comp_neg_Iic/lt_irrefl`
- `integral_comp_neg_Iic/preimage_neg_Iic`
- `integral_comp_neg_Iic/sigma_empty`
- `integral_comp_neg_Iic/sigma_nonneg`
- `probability/indep_symm`
- `integral_comp_neg_Iic/integral_neg`
- `lattice_like/inf_absorption`
- `lattice_like/sup_absorption`


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/context_helpers/sampled/n163-seed-42/itpeval`.
