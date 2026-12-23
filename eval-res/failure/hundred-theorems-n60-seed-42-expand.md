# Failure summary

[Run summary](../hundred-theorems-n60-seed-42-expand.md)

**26 of 60 targets** did not verify.

## Isabelle proof check (Sledgehammer) · `hammer_timeout` (16)

native Sledgehammer timed out

- `030_the_ballot_problem/valid_countings` (after sketch line 79)
  - Preceding Sketch command <code>have fac_pos: "0 &lt; fact a * fact b" by simp</code>
  - Open goal <code>0 &lt; fact a * fact b</code>
- `098_bertrand_s_postulate/ln_primefact` (after sketch line 170)
  - Preceding Sketch command <code>using pk_mem</code>
  - Open goal <code>(\&lt;Sum&gt;d = 1..N. if primepow d \&lt;and&gt; d dvd N then ln (real (aprimedivisor d)) else 0) = (if primepow (p ^ Max {j. 1 \&lt;le&gt; j \&lt;and&gt; p ^ j dvd N}) \&lt;and&gt; p ^ Max {j. 1 \&lt;le&gt; j \&lt;and&gt; p ^ j dvd N} dvd N then ln (real (apri</code>
- `018_liouville_s_theorem_and_the_construction_of_transcendental_n/liouville_irrational_algebraic` (after sketch line 62)
  - Preceding Sketch command <code>have derivative_cont:</code>
  - Open goal <code>continuous_on {y. \&lt;bar&gt;y - x\&lt;bar&gt; \&lt;le&gt; d} (poly (pderiv (map_poly real_of_int P)))</code>
- `098_bertrand_s_postulate/psi_bounds_induct` (after sketch line 15)
  - Preceding Sketch command <code>then show ?thesis using mang[of d] True by simp</code>
  - Open goal <code>0 \&lt;le&gt; mangoldt d</code>
- `098_bertrand_s_postulate/psi_expansion_cutoff` (after sketch line 40)
  - Preceding Sketch command <code>have positive: "0 &lt; 2*k+1" by simp</code>
  - Open goal <code>0 &lt; (2::'a) * k + 1</code>
- `098_bertrand_s_postulate/psi_bounds_sustained` (after sketch line 16)
  - Preceding Sketch command <code>using m power_le by (rule order_trans)</code>
  - Open goal <code>m \&lt;le&gt; (2::'a) ^ k</code>
- `070_the_perfect_number_theorem/Euclid_book9_prop36` (after sketch line 98)
  - Preceding Sketch command <code>using divisor_decomp</code>
  - Open goal <code>{d. d dvd 2 ^ n * (2 ^ (n + 1) - 1)} = (\&lt;lambda&gt;z. fst z * snd z) ` ({d. d dvd 2 ^ n} \&lt;times&gt; {d. d dvd 2 ^ (n + 1) - 1})</code>
- `077_sum_of_kth_powers/diff_bernpoly` (after sketch line 86)
  - Preceding Sketch command <code>using value_one sum_split bernoulli_sum by simp</code>
  - Open goal <code>bernpoly (Suc n) 1 - bernpoly (Suc n) 0 = (if n = 0 then 1 else 0)</code>
- `070_the_perfect_number_theorem/perfect_number_theorem` (after sketch line 102)
  - Preceding Sketch command <code>using divisor_decomp</code>
  - Open goal <code>{d. d dvd 2 ^ r * s} = (\&lt;lambda&gt;p. fst p * snd p) ` ({d. d dvd 2 ^ r} \&lt;times&gt; {d. d dvd s})</code>
- `098_bertrand_s_postulate/ln_fact_bounds` (after sketch line 25)
  - Preceding Sketch command <code>using xpos</code>
  - Open goal <code>((\&lt;lambda&gt;t. t * ln t) has_real_derivative ln x + 1) (at x)</code>
- `011_the_infinitude_of_primes/chinese_remainder` (after sketch line 64)
  - Preceding Sketch command <code>using result by (intro exI[where x="c * x - x"]) auto</code>
  - Open goal <code>\&lt;exists&gt;y. c * (d * x - y) = d * y + 1</code>
- `034_divergence_of_the_harmonic_series/not_convergent_harm` (after sketch line 77)
  - Preceding Sketch command <code>using lim</code>
  - Open goal <code>(\&lt;And&gt;N. (\&lt;And&gt;n. N \&lt;le&gt; n \&lt;Longrightarrow&gt; norm (harm n - l) &lt; 1 / 4) \&lt;Longrightarrow&gt; thesis) \&lt;Longrightarrow&gt; thesis</code>

native operation timed out

- `089_the_factor_and_remainder_theorems/poly_add` (after sketch line 17)
  - Preceding Sketch command <code>then show ?case by (simp add: eval_nil)</code>
  - Open goal <code>horner_sum id x (plus_coeffs [] ys) = horner_sum id x [] + horner_sum id x ys</code>
- `098_bertrand_s_postulate/psi_sqrt` (after sketch line 85)
  - Preceding Sketch command <code>using prime_div_power</code>
  - Open goal <code>\&lt;And&gt;p k. \&lt;lbrakk&gt;prime p; 1 \&lt;le&gt; k\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; aprimedivisor (p ^ k) = p</code>
- `098_bertrand_s_postulate/psi_mono` (after sketch line 21)
  - Preceding Sketch command <code>using prime_div_pow_unique prime_dvd_pow</code>
  - Open goal <code>\&lt;And&gt;p k. \&lt;lbrakk&gt;prime p; 1 \&lt;le&gt; k\&lt;rbrakk&gt; \&lt;Longrightarrow&gt; aprimedivisor (p ^ k) = p</code>
- `030_the_ballot_problem/all_countings` (after sketch line 37)
  - Preceding Sketch command <code>using fresh c</code>
  - Open goal <code>(\&lt;lambda&gt;f. f(i := c)) \&lt;in&gt; {f \&lt;in&gt; S \&lt;rightarrow&gt;\&lt;^sub&gt;E {x, y}. P (f(i := c))} \&lt;rightarrow&gt; {f \&lt;in&gt; insert i S \&lt;rightarrow&gt;\&lt;^sub&gt;E {x, y}. P f \&lt;and&gt; f i = c}</code>


## Isabelle proof check (Isar command) · `sketch_step_failure` (10)

Undefined method: "ring" (line 63)

- `078_the_cauchy-schwarz_inequality/norm_cauchy_schwarz` (sketch line 63)
  - Sketch <code>by (subst inner_commute[of y x], ring)</code>

Type unification failed: Clash of types "nat" and "_ \&lt;Rightarrow&gt; _"

- `088_derangements_formula/card_derangements` (sketch line 9)
  - Sketch <code>have swap_back:</code>

Undefined method: "norm_num" (line 13)

- `098_bertrand_s_postulate/psi_double_lemma` (sketch line 13)
  - Sketch <code>using ub_ln_1200 by (norm_num; linarith)</code>

Undefined fact: "div_mult_le_self" (line 87)

- `098_bertrand_s_postulate/psi_bounds_sustained_induct` (sketch line 87)
  - Sketch <code>by (rule div_mult_le_self)</code>

Type unification failed: Clash of types "nat" and "_ set"

- `015_the_fundamental_theorem_of_integral_calculus/integrable_Cauchy` (sketch line 111)
  - Sketch <code>using gclose[of N "D m" "D n"] Ddiv[of m] Ddiv[of n] fm fn by blast</code>

Outer syntax error (line 118): proposition expected,

- `098_bertrand_s_postulate/fact_expand_psi` (sketch line 118)
  - Sketch <code>have constant:</code>

Outer syntax error (line 2): proposition expected,

- `098_bertrand_s_postulate/psi_residues_compare_2` (sketch line 2)
  - Sketch <code>have pow_ge2:</code>

Undefined method: "field_simp" (line 32)

- `077_sum_of_kth_powers/sum_binomial_times_bernoulli` (sketch line 32)
  - Sketch <code>using nonzero by (field_simp; ring)</code>

Failed to refine any pending goal

- `083_the_friendship_theorem/even_card_set` (sketch line 91)
  - Sketch <code>qed</code>

Undefined method: "norm_num" (line 8)

- `098_bertrand_s_postulate/psi_ubound_log` (sketch line 8)
  - Sketch <code>then have "m \&lt;le&gt; 1024" by norm_num</code>


Full diagnostics under `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/sampled/n60-seed-42/expand`.
