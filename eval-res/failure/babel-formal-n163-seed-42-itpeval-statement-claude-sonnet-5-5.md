# Failure summary

[Run summary](../babel-formal-n163-seed-42-itpeval-statement-claude-sonnet-5-5.md)

**75 of 163 targets** did not verify.

## Translation refused by the safety guard · `rejected_proof` (48)

proof contains admission or forbidden command: locale

- `galois/add_cancel_r`
- `group/act_inv`
- `group/orbit_sym`
- `galois/gal_isSolvable_of_split`
- `galois/gal_isSolvable_map_poly`
- `galois/gal_isSolvable_split_tower`
- `probability/indep_symm`
- `galois/gal_isSolvable_map_after_split`

proof contains admission or forbidden command: context, locale

- `circle_average/circleAverage_comm_add`
- `circle_average/circleAverage_const`
- `galois/gal_isSolvable_tower_split`
- `circle_average/circleAverage_shift`
- `galois/gal_isSolvable_mutual_split`
- `inner_product/ip_sub_sub`
- `galois/gal_isSolvable_two_step_map`
- `linear_map/ker_smul`
- `inner_product/ip_neg_left`
- `ideals/inter_isIdeal`
- `galois/gal_isSolvable_map_poly_comp`
- `circle_average/circleAverage_add`

proof contains admission or forbidden command: definition

- `group/stabilizer_conjugate`

proof contains admission or forbidden command: context

- `graph_paths/reverse_path`
- `polynomial/roots_le_degree`

proof contains admission or forbidden command: context, lemma, locale

- `probability/prob_union_comm`
- `circle_average/circleAverage_fun_add`
- `galois/mul_cancel_l`
- `galois/mul_one_r`
- `galois/add_cancel_l`
- `group/stabilizer_inv`
- `zero_le_one_elem/Zero_le_One_matrix`

proof contains admission or forbidden command: lemma

- `polynomial/sub_eq_zero_l`
- `integral_comp_neg_Iic/sigma_preimage_neg_Ioi`
- `polynomial/X_minus_nonzero`
- `integral_comp_neg_Iic/preimage_neg_Iic`
- `integral_comp_neg_Iic/sigma_empty`

proof contains admission or forbidden command: context, definition, locale

- `group/stabilizer_conjugate_orbit`
- `group/orbit_trans`
- `circle_average/circleMap_zero`

proof contains admission or forbidden command: lemma, locale, theory

- `zero_le_one_elem/matrix_eq_refl`

proof contains admission or forbidden command: context, lemma

- `galois/zero_add`

proof contains admission or forbidden command: context, lemma, locale, text

- `circle_average/circleAverage_idempotent`

proof contains admission or forbidden command: definition, lemma, locale

- `zero_le_one_elem/zero_le_one_elem`

proof contains admission or forbidden command: fun

- `probability/prob_bigUnion_disjoint`

proof contains admission or forbidden command: lemma, locale

- `group/mul_rotate'`

proof contains admission or forbidden command: context, definition

- `group/orbit_refl`

proof contains admission or forbidden command: axioms, locale

- `ideals/sum_isIdeal`
- `lattice_like/sup_comm`

proof contains admission or forbidden command: instantiation

- `limits_uniqueness/abs_sub_triangle`


## Isabelle proof check · `translation_step_failure` (15)

Failed to finish proof (line 5)

- `group/inv_mul` (translation line 5)
  - Translation <code>by (simp add: mul_assoc)</code>

Outer syntax error (line 3): command expected,

- `comp_commute/commute_with_id_l` (translation line 1)
  - Translation <code>unfolding commute_def comp_id_l comp_id_r by simp</code>
- `comp_commute/commute_with_id_r` (translation line 1)
  - Translation <code>unfolding commute_def comp_id_l comp_id_r by simp</code>
- `galois/gal_isSolvable_three_step_map` (translation line 1)
  - Translation <code>.</code>
- `lattice_like/inf_assoc` (translation line 1)
  - Translation <code>.</code>
- `linear_map/ker_add` (translation line 1)
  - Translation <code>.</code>
- `comp_commute/commute_symm` (translation line 1)
  - Translation <code>unfolding commute_def by (rule sym)</code>

Outer syntax error (line 1): command expected,

- `group/act_inv_r` (translation line 1)
  - Translation <code>proof: g acts (inv g acts x) = (g ** inv g) acts x = one acts x = x.</code>
- `group/stabilizer_mul` (translation line 1)
  - Translation <code>proof unfolds `stabilizer` and rewrites with `act_mul`, then uses the two stabilizer hypotheses.</code>
- `lattice_like/inf_absorption` (translation line 1)
  - Translation <code>proof uses antisymmetry on `a ⊓ (a ⊔ b)` and `a`.</code>
- `zero_le_one_elem/matrix_le_antisymm` (translation line 1)
  - Translation <code>unfolding the definitions, the goal follows from it pointwise.</code>
- `galois/gal_isSolvable_tower` (translation line 1)
  - Translation <code>proof body is:</code>

Failed to apply initial proof method (line 1)

- `inner_product/ip_add_add` (translation line 1)
  - Translation <code>by (simp only: lin_left_add lin_right_add add_R_assoc, subst add_R_left_comm[of "ip u v"], rule refl)</code>
- `comp_commute/commute_transport_right_id` (translation line 1)
  - Translation <code>using comp_id_l by simp</code>

Outer syntax error (line 4): command expected,

- `circle_average/circleAverage_center_comm` (translation line 2)
  - Translation <code>by (simp add: add_comm)</code>


## Isabelle proof check · `rejected_proof` (8)

forbidden proof command: Using

- `supinf/rabs_pos`

forbidden proof command: Proof

- `limits_uniqueness/limit_unique`
- `supinf/inf_lt`
- `galois/inv_unique`
- `polynomial/root_factor_list`

forbidden proof command: The

- `integral_comp_neg_Iic/preimage_neg_Ioi`
- `circle_average/circleAverage_shift_commute`

forbidden proof command: Goal

- `supinf/add_sub_cancel_r`


## Isabelle proof check · `timeout` (3)

native operation timed out

- `graph_paths/concat_edge_left` (translation line 1)
  - Translation <code>using edge_path path_trans by blast</code>
- `graph_paths/cycle_refl` (translation line 1)
  - Translation <code>using path_trans by blast</code>
- `probability/prob_bigUnion_disjoint_zero` (translation line 10)
  - Translation <code>have h1: "prob x = zero" using ConsL.prems In_head by blast</code>


## Translation generation · `translation_error` (1)

Claude declined the request (category reasoning_extraction)

- `polynomial/root_factor`


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/context_helpers/sampled/n163-seed-42/itpeval-statement-claude-sonnet-5-5`.
