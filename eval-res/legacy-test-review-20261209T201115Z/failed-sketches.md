# Numbered sketches for failed tests

[Failure summary](failures.md)

The `>` marker points to the line cited in the failure summary.

## hol-most-match / Conformal_Mappings / `Bloch`

Run `eval/results/hol_light_to_isabelle_v2/most-match/context_helpers/Conformal_Mappings/Bloch/expand`

Failure reference **After sketch line 41**

~~~text
    1 | proof -
    2 |   show ?thesis
    3 |   proof (cases "deriv f a = 0")
    4 |     case True
    5 |     have "r' \<le> 0"
    6 |       using r' True by simp
    7 |     then have sub: "ball (f a) r' \<subseteq> f ` ball a r"
    8 |       by simp
    9 |     show ?thesis by (rule that[OF sub])
   10 |   next
   11 |     case False
   12 |     define C :: complex where "C = deriv f a"
   13 |     define h :: "complex \<Rightarrow> complex"
   14 |       where "h = (\<lambda>z. a + of_real r * z)"
   15 |     define D :: complex where "D = C * of_real r"
   16 |     define g :: "complex \<Rightarrow> complex"
   17 |       where "g = (\<lambda>z. f (h z) / D)"
   18 | 
   19 |     have Cnz: "C \<noteq> 0"
   20 |       using False by (simp add: C_def)
   21 |     have rnz: "(of_real r :: complex) \<noteq> 0"
   22 |       using \<open>0 < r\<close> by simp
   23 |     have Dnz: "D \<noteq> 0"
   24 |       using Cnz rnz by (simp add: D_def)
   25 |     have realnorm: "norm (of_real r :: complex) = r"
   26 |       using \<open>0 < r\<close> by simp
   27 | 
   28 |     have hball: "h ` ball 0 1 \<subseteq> ball a r"
   29 |     proof
   30 |       fix w
   31 |       assume "w \<in> h ` ball 0 1"
   32 |       then obtain z where z: "z \<in> ball 0 1" and w: "w = h z"
   33 |         by blast
   34 |       have znorm: "norm z < 1"
   35 |         using z by (simp add: dist_norm)
   36 |       have hnorm: "norm (h z - a) = r * norm z"
   37 |         using realnorm by (simp add: h_def norm_mult)
   38 |       have "r * norm z < r * 1"
   39 |         using znorm \<open>0 < r\<close> by (rule mult_strict_left_mono)
   40 |       then show "w \<in> ball a r"
>  41 |         using hnorm w by (simp add: dist_norm)
   42 |     qed
   43 | 
   44 |     have hderiv: "(h has_field_derivative of_real r) (at z)" for z
   45 |       unfolding h_def
   46 |       sledgehammer
   47 | 
   48 |     have gderiv:
   49 |       "(g has_field_derivative (deriv f (h z) / C)) (at z)"
   50 |       if z: "z \<in> ball 0 1" for z
   51 |     proof -
   52 |       have hz: "h z \<in> ball a r"
   53 |         using hball z by blast
   54 |       have fderiv:
   55 |         "(f has_field_derivative deriv f (h z)) (at (h z))"
   56 |         using holf hz
   57 |         sledgehammer
   58 |       have chain:
   59 |         "((\<lambda>w. f (h w)) has_field_derivative
   60 |           (deriv f (h z) * of_real r)) (at z)"
   61 |         using hderiv[of z] fderiv
   62 |         sledgehammer
   63 |       have quotient:
   64 |         "(g has_field_derivative
   65 |           ((deriv f (h z) * of_real r) / D)) (at z)"
   66 |         using chain Dnz unfolding g_def
   67 |         sledgehammer
   68 |       have cancel:
   69 |         "(deriv f (h z) * of_real r) / D = deriv f (h z) / C"
   70 |         using Cnz rnz unfolding D_def
   71 |         sledgehammer
   72 |       show ?thesis using quotient cancel by simp
   73 |     qed
   74 | 
   75 |     have ghol: "g holomorphic_on ball 0 1"
   76 |       using gderiv
   77 |       sledgehammer
   78 |     have gzero: "(g has_field_derivative 1) (at 0)"
   79 |       using gderiv[of 0] Cnz by (simp add: h_def C_def)
   80 |     have gzero_deriv: "deriv g 0 = 1"
   81 |       using gzero
   82 |       sledgehammer
   83 | 
   84 |     obtain b t where t: "1 / 12 < t"
   85 |       and cover: "ball b t \<subseteq> g ` ball 0 1"
   86 |       using Bloch_unit[OF ghol gzero_deriv] by blast
   87 | 
   88 |     have Dnorm: "norm D = r * norm C"
   89 |       using realnorm by (simp add: D_def norm_mult mult.commute)
   90 |     have Dpos: "0 < norm D"
   91 |       using Dnz by simp
   92 |     have rbound: "r' \<le> norm D * (1 / 12)"
   93 |       using r' Dnorm unfolding C_def
   94 |       sledgehammer
   95 |     have scaled_lt: "norm D * (1 / 12) < norm D * t"
   96 |       using t Dpos by (rule mult_strict_left_mono)
   97 |     have radius_lt: "r' < norm D * t"
   98 |       using rbound scaled_lt by (rule le_less_trans)
   99 |     have recover: "D * g z = f (h z)" for z
  100 |       using Dnz unfolding g_def
  101 |       sledgehammer
  102 | 
  103 |     have sub: "ball (D * b) r' \<subseteq> f ` ball a r"
  104 |     proof
  105 |       fix x
  106 |       assume x: "x \<in> ball (D * b) r'"
  107 |       have nx: "norm (x - D * b) < r'"
  108 |         using x by (simp add: dist_norm)
  109 |       have nx': "norm (x - D * b) < norm D * t"
  110 |         using nx radius_lt by (rule less_trans)
  111 |       have decomp: "D * (x / D - b) = x - D * b"
  112 |         using Dnz
  113 |         sledgehammer
  114 |       have scale_eq:
  115 |         "norm D * norm (x / D - b) = norm (x - D * b)"
  116 |         using decomp by (metis norm_mult)
  117 |       have scaled: "norm D * norm (x / D - b) < norm D * t"
  118 |         using nx' scale_eq by simp
  119 |       have "norm (x / D - b) < t"
  120 |         using scaled Dpos
  121 |         sledgehammer
  122 |       then have y: "x / D \<in> ball b t"
  123 |         by (simp add: dist_norm)
  124 |       obtain z where z: "z \<in> ball 0 1" and gz: "g z = x / D"
  125 |         using cover y by blast
  126 |       have hz: "h z \<in> ball a r"
  127 |         using hball z by blast
  128 |       have "f (h z) = x"
  129 |         using recover[of z] gz Dnz
  130 |         sledgehammer
  131 |       then show "x \<in> f ` ball a r"
  132 |         using hz by blast
  133 |     qed
  134 |     show ?thesis by (rule that[OF sub])
  135 |   qed
  136 | qed
~~~

## hol-most-match / Polytope / `Krein_Milman`

Run `eval/results/hol_light_to_isabelle_v2/most-match/context_helpers/Polytope/Krein_Milman/expand`

Failure reference **After sketch line 53**

~~~text
    1 | proof (cases "S = {}")
    2 |   case True
    3 |   have "{x. x extreme_point_of S} = {}"
    4 |     using True unfolding extreme_point_of_def by auto
    5 |   then show ?thesis
    6 |     using True
    7 |     sledgehammer
    8 | next
    9 |   case False
   10 |   let ?E = "{x. x extreme_point_of S}"
   11 |   let ?H = "convex hull ?E"
   12 |   let ?C = "closure ?H"
   13 | 
   14 |   have EsubS: "?E \<subseteq> S"
   15 |     unfolding extreme_point_of_def by auto
   16 |   have HsubS: "?H \<subseteq> S"
   17 |     using EsubS assms(2)
   18 |     sledgehammer
   19 |   have Sclosed: "closed S"
   20 |     using assms(1)
   21 |     sledgehammer
   22 |   have CsubS: "?C \<subseteq> S"
   23 |     using HsubS Sclosed
   24 |     sledgehammer
   25 | 
   26 |   have Hconv: "convex ?H"
   27 |     sledgehammer
   28 |   have Cconv: "convex ?C"
   29 |     using Hconv
   30 |     sledgehammer
   31 |   have Cclosed: "closed ?C"
   32 |     sledgehammer
   33 |   have EsubH: "?E \<subseteq> ?H"
   34 |     sledgehammer
   35 |   have HsubC: "?H \<subseteq> ?C"
   36 |     sledgehammer
   37 | 
   38 |   have SsubC: "S \<subseteq> ?C"
   39 |   proof
   40 |     fix u
   41 |     assume uS: "u \<in> S"
   42 |     show "u \<in> ?C"
   43 |     proof (rule ccontr)
   44 |       assume uout: "u \<notin> ?C"
   45 |       have sep:
   46 |         "\<exists>a::'a. \<exists>b::real. a \<bullet> u < b \<and> (\<forall>x\<in>?C. b < a \<bullet> x)"
   47 |         using Cconv Cclosed uout
   48 |         sledgehammer
   49 |       then obtain a :: 'a and b :: real where
   50 |         uless: "a \<bullet> u < b" and above: "\<forall>x\<in>?C. b < a \<bullet> x"
   51 |         by blast
   52 | 
>  53 |       have cont: "continuous_on S (\<lambda>x. a \<bullet> x)"
   54 |         sledgehammer
   55 |       have min_exists: "\<exists>m\<in>S. \<forall>x\<in>S. a \<bullet> m \<le> a \<bullet> x"
   56 |         using assms(1) False cont
   57 |         sledgehammer
   58 |       then obtain m where mS: "m \<in> S"
   59 |         and mmin: "\<forall>x\<in>S. a \<bullet> m \<le> a \<bullet> x"
   60 |         by blast
   61 | 
   62 |       let ?T = "S \<inter> {x. a \<bullet> x = a \<bullet> m}"
   63 |       have Tface: "?T face_of S"
   64 |       proof (rule face_of_Int_supporting_hyperplane_ge)
   65 |         show "convex S" by (rule assms(2))
   66 |         fix x
   67 |         assume "x \<in> S"
   68 |         then show "a \<bullet> m \<le> a \<bullet> x"
   69 |           using mmin by blast
   70 |       qed
   71 |       have Tcompact: "compact ?T"
   72 |         by (rule face_of_imp_compact[OF assms(2) assms(1) Tface])
   73 |       have Tconv: "convex ?T"
   74 |         using Tface unfolding face_of_def by blast
   75 |       have Tnonempty: "?T \<noteq> {}"
   76 |         using mS by blast
   77 |       obtain v where vT: "v extreme_point_of ?T"
   78 |         by (rule extreme_point_exists_convex[OF Tcompact Tconv Tnonempty])
   79 | 
   80 |       have sing_conv: "convex ({v}::'a set)"
   81 |         sledgehammer
   82 |       have sing_T: "{v} face_of ?T"
   83 |         using vT sing_conv
   84 |         unfolding face_of_def extreme_point_of_def by blast
   85 |       have sing_S: "{v} face_of S"
   86 |         by (rule face_of_trans[OF sing_T Tface])
   87 |       have vS: "v \<in> S"
   88 |         using sing_S unfolding face_of_def by blast
   89 |       have no_segment: "\<forall>p\<in>S. \<forall>q\<in>S. v \<notin> open_segment p q"
   90 |       proof (intro ballI notI)
   91 |         fix p q
   92 |         assume pS: "p \<in> S" and qS: "q \<in> S"
   93 |           and vin: "v \<in> open_segment p q"
   94 |         have pq: "p = v \<and> q = v"
   95 |           using sing_S pS qS vin unfolding face_of_def by blast
   96 |         have emptyseg: "open_segment v v = {}"
   97 |           sledgehammer
   98 |         show False
   99 |           using pq vin emptyseg by simp
  100 |       qed
  101 |       have vext: "v extreme_point_of S"
  102 |         using vS no_segment unfolding extreme_point_of_def by blast
  103 |       have vC: "v \<in> ?C"
  104 |         using vext EsubH HsubC by blast
  105 |       have bv: "b < a \<bullet> v"
  106 |         using above vC by blast
  107 |       have vm: "a \<bullet> v = a \<bullet> m"
  108 |         using vT unfolding extreme_point_of_def by auto
  109 |       have mu: "a \<bullet> m \<le> a \<bullet> u"
  110 |         using mmin uS by blast
  111 |       have "a \<bullet> v \<le> a \<bullet> u"
  112 |         using vm mu by simp
  113 |       then show False
  114 |         using bv uless by linarith
  115 |     qed
  116 |   qed
  117 |   show ?thesis
  118 |     using SsubC CsubS by blast
  119 | qed
~~~

## hundred-theorems / 015_the_fundamental_theorem_of_integral_calculus / `integrable_continuous`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/v2-dsp-isabelle2026/integrable_continuous/direct`

Failure reference **After sketch line 13**

~~~text
   1 | proof -
   2 |   have compact_box: "compact (cbox a b)"
   3 |     by simp
   4 |   show ?thesis
   5 |   proof (rule integrable_uniform_limit)
   6 |     fix e :: real
   7 |     assume e: "e > 0"
   8 |     have enonneg: "0 \<le> e"
   9 |       using e by simp
  10 |     obtain d :: real where d: "d > 0"
  11 |       and uniform: "\<forall>x\<in>cbox a b. \<forall>y\<in>cbox a b.
  12 |         dist x y < d \<longrightarrow> norm (f x - f y) < e"
> 13 |       using assms compact_box e
  14 |       sledgehammer
  15 | 
  16 |     have gauge: "gauge (\<lambda>x::'b. ball x (d / 2))"
  17 |       using d
  18 |       sledgehammer
  19 |     obtain p where
  20 |       pd: "p tagged_division_of cbox a b"
  21 |       and pf: "(\<lambda>x::'b. ball x (d / 2)) fine p"
  22 |       using gauge
  23 |       sledgehammer
  24 | 
  25 |     define D where "D = snd ` p"
  26 |     have div: "D division_of cbox a b"
  27 |       using pd unfolding D_def
  28 |       sledgehammer
  29 |     have local_approx:
  30 |       "\<forall>K\<in>D. \<exists>g. (\<forall>x\<in>K. norm (f x - g x) \<le> e) \<and>
  31 |         g integrable_on K"
  32 |     proof
  33 |       fix K
  34 |       assume KD: "K \<in> D"
  35 |       obtain t u v where
  36 |         Kbox: "K = cbox u v"
  37 |         and Kne: "K \<noteq> {}"
  38 |         and Ksub: "K \<subseteq> cbox a b"
  39 |         and Kball: "K \<subseteq> ball t (d / 2)"
  40 |         using pd pf KD unfolding D_def
  41 |         sledgehammer
  42 |       obtain y where y: "y \<in> K"
  43 |         using Kne by blast
  44 |       have close: "\<And>x. x \<in> K \<Longrightarrow> dist x y < d"
  45 |       proof -
  46 |         fix x
  47 |         assume x: "x \<in> K"
  48 |         have dx: "dist x t < d / 2"
  49 |           using Kball x by (auto simp: dist_commute)
  50 |         have dy: "dist t y < d / 2"
  51 |           using Kball y by (auto simp: dist_commute)
  52 |         have "dist x y \<le> dist x t + dist t y"
  53 |           by (rule dist_triangle)
  54 |         with dx dy show "dist x y < d"
  55 |           by linarith
  56 |       qed
  57 |       have bound: "\<forall>x\<in>K. norm (f x - f y) \<le> e"
  58 |       proof
  59 |         fix x
  60 |         assume x: "x \<in> K"
  61 |         have "norm (f x - f y) < e"
  62 |           using uniform Ksub x y close[OF x] by blast
  63 |         then show "norm (f x - f y) \<le> e"
  64 |           by simp
  65 |       qed
  66 |       have const: "(\<lambda>z::'b. f y) integrable_on K"
  67 |         unfolding Kbox
  68 |         by (meson has_integral_const has_integral_integrable)
  69 |       show "\<exists>g. (\<forall>x\<in>K. norm (f x - g x) \<le> e) \<and>
  70 |         g integrable_on K"
  71 |         using bound const by blast
  72 |     qed
  73 |     obtain g where
  74 |       "\<forall>x\<in>cbox a b. norm (f x - g x) \<le> e"
  75 |       "g integrable_on cbox a b"
  76 |       using approximable_on_division[OF enonneg div local_approx] by blast
  77 |     then show "\<exists>g. (\<forall>x\<in>cbox a b. norm (f x - g x) \<le> e) \<and>
  78 |       g integrable_on cbox a b"
  79 |       by blast
  80 |   qed
  81 | qed
~~~

## hundred-theorems / 030_the_ballot_problem / `all_countings`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/context_helpers/030_the_ballot_problem/all_countings/expand`

Failure reference **After sketch line 2**

~~~text
   1 | proof -
>  2 |   have count_zero: "\<And>n::nat. all_countings n 0 = 1 \<and> all_countings 0 n = 1"
   3 |     sledgehammer
   4 | 
   5 |   have count_step:
   6 |     "\<And>m n::nat. all_countings (Suc m) (Suc n) =
   7 |       all_countings m (Suc n) + all_countings (Suc m) n"
   8 |     sledgehammer
   9 | 
  10 |   have pascal:
  11 |     "\<And>m n::nat. (Suc m + Suc n) choose Suc m =
  12 |       (m + Suc n) choose m + (Suc m + n) choose Suc m"
  13 |     by simp
  14 | 
  15 |   show ?thesis
  16 |   proof (induction a arbitrary: b)
  17 |     case 0
  18 |     show ?case using count_zero[of b] by simp
  19 |   next
  20 |     case (Suc a)
  21 |     note outer_IH = Suc.IH
  22 |     show ?case
  23 |     proof (induction b)
  24 |       case 0
  25 |       show ?case using count_zero[of "Suc a"] by simp
  26 |     next
  27 |       case (Suc b)
  28 |       have first: "all_countings a (Suc b) = (a + Suc b) choose a"
  29 |         by (rule outer_IH)
  30 |       have second: "all_countings (Suc a) b = (Suc a + b) choose Suc a"
  31 |         by (rule Suc.IH)
  32 |       show ?case
  33 |         using count_step[of a b] first second pascal[of a b]
  34 |         by simp
  35 |     qed
  36 |   qed
  37 | qed
~~~

## hundred-theorems / 078_the_cauchy-schwarz_inequality / `norm_cauchy_schwarz`

Run `eval/results/hol_light_to_isabelle_v2/hundred-theorems/v2-dsp-isabelle2026/norm_cauchy_schwarz/prompt-v2/direct`

Failure reference **After sketch line 31**

~~~text
   1 | proof -
   2 |   have nx: "0 \<le> norm x"
   3 |     by (simp add: norm_eq_sqrt_inner)
   4 |   have ny: "0 \<le> norm y"
   5 |     by (simp add: norm_eq_sqrt_inner)
   6 |   show ?thesis
   7 |   proof (cases "norm x = 0")
   8 |     case True
   9 |     have "x = 0"
  10 |       using True power2_norm_eq_inner[of x] by simp
  11 |     then have "inner x y = 0" by simp
  12 |     with True show ?thesis by simp
  13 |   next
  14 |     case False
  15 |     have xp: "0 < norm x" using nx False by linarith
  16 |     show ?thesis
  17 |     proof (cases "norm y = 0")
  18 |       case True
  19 |       have "y = 0"
  20 |         using True power2_norm_eq_inner[of y] by simp
  21 |       then have "inner x y = 0" by simp
  22 |       with True show ?thesis by simp
  23 |     next
  24 |       case False
  25 |       have yp: "0 < norm y" using ny False by linarith
  26 |       have product_pos: "0 < norm x * norm y"
  27 |         by (rule mult_pos_pos[OF xp yp])
  28 |       let ?v = "scaleR (norm y) x - scaleR (norm x) y"
  29 |       have nonneg: "0 \<le> inner ?v ?v"
  30 |         by (rule inner_ge_zero)
> 31 |       have expanded:
  32 |         "inner ?v ?v =
  33 |           norm y * (norm y * inner x x - norm x * inner x y) -
  34 |           norm x * (norm y * inner y x - norm x * inner y y)"
  35 |         by (simp only: inner_diff_left inner_diff_right
  36 |             inner_scaleR_left inner_scaleR_right)
  37 |       have identity:
  38 |         "inner ?v ?v =
  39 |           2 * (norm x * norm y * (norm x * norm y) -
  40 |             norm x * norm y * inner x y)"
  41 |         using expanded dot_square_norm[of x] dot_square_norm[of y]
  42 |           inner_commute[of x y]
  43 |         sledgehammer
  44 |       have scaled:
  45 |         "norm x * norm y * inner x y \<le>
  46 |           norm x * norm y * (norm x * norm y)"
  47 |         using nonneg identity by linarith
  48 |       show ?thesis
  49 |         using scaled product_pos
  50 |         sledgehammer
  51 |     qed
  52 |   qed
  53 | qed
~~~

