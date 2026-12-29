# Failure summary

[Run summary](../babel-formal-n163-seed-42-itpeval-statement.md)

**12 of 163 targets** did not verify.

## Isabelle proof check · `translation_step_failure` (8)

Failed to apply initial proof method (line 15)

- `supinf/limit_inv_succ` (translation line 15)
  - Translation <code>using N by (rule rle_trans)</code>

Failed to finish proof (line 1)

- `polynomial/root_scale_constant` (translation line 1)
  - Translation <code>by (auto simp: is_root_def eval_mul eval_C r_mul_zero dest: r_no_zero_div)</code>
- `polynomial/root_of_product` (translation line 1)
  - Translation <code>by (auto simp: is_root_def eval_mul dest: r_no_zero_div)</code>
- `polynomial/poly_of_roots_nonzero` (translation line 1)
  - Translation <code>by (induction xs) (auto intro: p_one_neq_zero dest: p_no_zero_div simp: X_minus_nonzero)</code>

Failed to apply initial proof method (line 1)

- `zero_le_one_elem/matrix_eq_sym` (translation line 1)
  - Translation <code>unfolding matrix_eq_def by blast</code>

Failed to apply initial proof method

- `probability/prob_bigUnion_disjoint` (translation line 7)
  - Translation <code>proof</code>

Failed to apply initial proof method (line 11)

- `polynomial/roots_le_degree` (translation line 11)
  - Translation <code>using ConsL.prems(2) InL.In_head by blast</code>

Failed to finish proof (line 8)

- `polynomial/root_factor_list` (translation line 8)
  - Translation <code>using ConsL.prems(1) by (cases rule: NoDupL.cases) auto</code>


## Translation refused by the safety guard · `rejected_proof` (3)

proof contains admission or forbidden command: sorry

- `galois/gal_isSolvable_of_split`
- `galois/gal_isSolvable_map_poly`
- `galois/gal_isSolvable_tower`


## Isabelle proof check · `timeout` (1)

native operation timed out

- `probability/prob_bigUnion_disjoint_zero` (translation line 12)
  - Translation <code>using ConsL.prems In_head by blast</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/context_helpers/sampled/n163-seed-42/itpeval-statement`.
