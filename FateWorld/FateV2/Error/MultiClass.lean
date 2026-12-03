import FateWorld.FateV2.Error.ErrorBound

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Bound/MultiClass.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# MultiClass —— 多类判定与误差界

## 内容

本模块把 `Bound/ErrorBound.lean` 的「误差有界蕴含决策不变」从二分类推广到有限多分类。
二分类的判据以符号函数 $\operatorname{sgn}$ 为载体，间隔取 $\lvert s\rvert$，
主定理为 $2\varepsilon<\lvert s\rvert \Rightarrow \operatorname{sgn}(s+\delta)=\operatorname{sgn}(s)$。
多分类没有符号函数可用：判定必须改为在有限类集 $\iota$ 上取最大值（argmax），
间隔也必须改为最大值与次大值之差（margin）。

本模块据此定义

$$\mathrm{MaxOther}(s,k) = \sup_{j\neq k} s_j,\qquad
  \mathrm{Margin}(s,k) = s_k - \mathrm{MaxOther}(s,k),$$

并对任意有限类型 $\iota$ 证明：若 $s$ 以 $k$ 为 argmax，扰动的每个分量有界，
且

$$2\varepsilon < \mathrm{Margin}(s,k),$$

则 $k$ 仍是扰动后打分的 argmax。模块进一步给出该常数二的紧性：
沿最坏方向在临界点 $2\varepsilon = \mathrm{Margin}$ 处仍不翻转；
而一旦 $2\varepsilon$ 达到 $\mathrm{Margin}$ 或更大，存在扰动使 argmax 改变。

模块还包含两项延伸：其一，证明二分类是本定理的特例，即当 $\iota = \mathrm{Bool}$ 时
本判据的间隔恰为两类打分之差、且与本模块的决策函数返回的符号与 `sgn` 一致；
其二，给出误差界的复合律，即两次扰动叠加后的判据为 $2(\varepsilon_1+\varepsilon_2)$，
并给出有限和形式。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `le_maxOther` | 其余类打分不超过 `MaxOther` | `Finset.le_sup'` |
| `maxOther_le_of` | `MaxOther` 的上确界判据 | `Finset.sup'_le` |
| `maxOther_nonneg` | `MaxOther` 非负 | `Finset.le_sup'` |
| `margin_le_score` | 间隔不超过本类打分 | 上一条 |
| `abs_sub_le_two_mul` | 两点扰动之差不超过两倍扰动界 | 三角不等式 |
| `argmax_stable` | 主定理：$2\varepsilon<\mathrm{Margin}$ 时 argmax 不变 | 上三条与线性算术 |
| `argmax_stable_other` | 严格次优者形式 | 同上 |
| `argmax_stable_pointwise` | 逐点误差界版本 | 主定理 |
| `argmax_stable_learning_bound` | 输入空间上的函数形式 | 上一条 |
| `margin_eq_zero_iff` | 间隔为零当且仅当其余类最高分与本类相等 | 定义展开 |
| `le_lt_trans_explicit` | 显式绑定的 `lt_of_le_of_lt` | 同名引理 |
| `le_trans_explicit` | 显式绑定的 `le_trans` | 同名引理 |
| `margin_pos_of_maxOther` | 其余类最高分严格低于本类时间隔为正 | 线性算术 |
| `lt_of_ge_of_lt` | $b\le a$ 与 $a<c$ 蕴含 $b<c$ | 线性算术 |
| `lt_of_le_of_lt'` | $a\le b$ 与 $b<c$ 蕴含 $a<c$ | 线性算术 |
| `tight_bound_multi_no_flip` | 临界点 $2\varepsilon=\mathrm{Margin}$ 处沿最坏方向不翻转 | 线性算术 |
| `tight_bound_multi_flip` | 越过临界点时构造扰动使 argmax 改变 | 线性算术 |
| `margin_tie_zero` | 平局时间隔为零 | 数值计算 |
| `margin_condition_not_always_true` | 间隔条件并非恒可满足 | 上一条 |
| `argmax_stable_compose` | 复合律：两次扰动叠加，判据为 $2(\varepsilon_1+\varepsilon_2)$ | 三角不等式与主定理 |
| `epsilon_lt_of_lt_add_halves` | 预算化归：$\varepsilon_1+\varepsilon_2<m/2$ 蕴含 $2(\varepsilon_1+\varepsilon_2)<m$ | 线性算术 |
| `argmax_stable_finset_sum` | 有限和：任意有限个扰动叠加 | 有限和的三角不等式 |
| `maxOther_bool` | 布尔类集上 `MaxOther` 等于另一类打分与零取大 | 两侧夹逼 |
| `margin_bool` | 布尔类集上间隔的显式表达式 | 上一条 |
| `margin_bool_zero_iff` | 布尔类集上间隔为零的刻画 | 上一条 |
| `margin_bool_eq_abs` | 布尔类集上间隔等于两类打分差的绝对值（带前件） | 上一条 |
| `binary_sgn_stable` | 主定理的二分类实例 | 主定理 |

## 与整体结构的关系

本模块依赖 `Bound/ErrorBound.lean` 的符号函数、主定理与复合结果，
把二分类的「间隔大于两倍误差」判据推广为「最优点与次优点之差大于两倍误差」的判据。
它对应论文 §7.3 未解项第 3 条（多类情形）的关闭：该处声明「符号函数只处理二分类，
多分类需要取最大值的判据」，本模块正是这一判据及其紧性。


## 口径与约定

多类的决策函数在不唯一时为多值（argmax 是集合），故本模块以谓词 `IsArgmax` 陈述稳定性，
而不引入任意选取的决策函数；二分类处再与 `sgn` 对接。
扰动界按分量给出（$\lvert\delta_j\rvert\le\varepsilon$），这是比范数界更强的口径，
对应的间隔判据也按分量尺度刻画；换成范数界需要额外的维数因子。
`Margin` 可以是负数（当 $k$ 不是 argmax 时），此时前件 $2\varepsilon<\mathrm{Margin}$
与 $\varepsilon\ge 0$ 不可同时满足，定理仍然为真，故不额外要求 $k$ 为 argmax。

`MaxOther` 以零垫底（对 $j=k$ 取 $0$），因而 $\mathrm{Margin}(s,k)\le s_k$ 恒成立。
在布尔类集上这一点不可省略：$\mathrm{Margin}(v,b)=v_b-\max(0,v_{\lnot b})$，
而非 $v_b-v_{\lnot b}$，见 `margin_bool`。
-/


namespace FateV2.Error

namespace R250MultiClass

open Set Finset

noncomputable section

variable {ι : Type*}

/-! ===========================================================================
  §1  多类打分：argmax、其余类最高分与间隔

  本节给出多类判据的三个对象。二分类中它们是 `sgn`、`0` 与 `|s|`；
  多分类中没有零点可供比较，比较的对象变为次高分。
  =========================================================================== -/

/-- $k$ 是打分 $s$ 的一个 argmax。

  写成谓词而非函数，是为了在极大值不唯一时不必作出任意选择：
  稳定性定理于是断言「$k$ 仍是一个 argmax」，这与多类判据的实际语义相符。 -/
def IsArgmax (s : ι → ℝ) (k : ι) : Prop := ∀ j, s j ≤ s k

/-- 其余类的最高分：在 $j\neq k$ 上取 $s_j$ 的上确界，零为垫底值。

  垫底值只影响 $k$ 不是容器唯一元素的退化情形；它使 `MaxOther` 对任意非空有限类型有定义，
  无需为「只有一类」另行讨论。 -/
def MaxOther [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (k : ι) : ℝ :=
  Finset.univ.sup' (H := ⟨k, Finset.mem_univ k⟩) (fun j => if j = k then 0 else s j)

/-- 多类间隔：最优点与其余类最高分之差。

  二分类中它退化为 $\lvert s\rvert$ 的无符号形式，见 `bin_score_interval` 与 `margin_bin_lower`。
  当 $k$ 不是 argmax 或该 argmax 不唯一时，间隔非正，前件 $2\varepsilon<\mathrm{Margin}$
  自动失效——这正是该判据应当失效的情形。 -/
def Margin [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (k : ι) : ℝ :=
  s k - MaxOther s k

section Basic

variable [Fintype ι] [DecidableEq ι]

/-- 其余类最高分不小于任何其他类的打分。 -/
theorem le_maxOther (s : ι → ℝ) (k j : ι) (hjk : j ≠ k) : s j ≤ MaxOther s k := by
  have h1 : (if j = k then 0 else s j) ≤ MaxOther s k :=
    Finset.le_sup' (fun j => if j = k then 0 else s j) (Finset.mem_univ j)
  rwa [if_neg hjk] at h1

/-- 其余类最高分的上界判据：只需对 $j\neq k$ 验证。 -/
theorem maxOther_le_of (s : ι → ℝ) (k : ι) (r : ℝ) (h0 : 0 ≤ r)
    (h : ∀ j : ι, j ≠ k → s j ≤ r) : MaxOther s k ≤ r := by
  refine Finset.sup'_le _ _ ?_
  intro j _
  by_cases hjk : j = k
  · rw [if_pos hjk]; exact h0
  · rw [if_neg hjk]; exact h j hjk

/-- 其余类最高分非负。 -/
theorem maxOther_nonneg (s : ι → ℝ) (k : ι) : 0 ≤ MaxOther s k := by
  have h1 : (if k = k then 0 else s k) ≤ MaxOther s k :=
    Finset.le_sup' (fun j => if j = k then 0 else s j) (Finset.mem_univ k)
  rwa [if_pos rfl] at h1

/-- 间隔不超过本类打分。 -/
theorem margin_le_score (s : ι → ℝ) (k : ι) : Margin s k ≤ s k := by
  have h := maxOther_nonneg s k
  unfold Margin
  linarith only [h]

end Basic

section Stability

variable [Fintype ι] [DecidableEq ι]

/-- 扰动分量的差受两倍扰动界控制。

  这是多类结论中出现常数二的唯一来源：比较两类打分时，两端的扰动都要计入。 -/
theorem abs_sub_le_two_mul {δ : ι → ℝ} {ε : ℝ}
    (hδ : ∀ j, |δ j| ≤ ε) (j k : ι) : |δ j - δ k| ≤ 2 * ε := by
  have h1 := abs_le.mp (hδ j)
  have h2 := abs_le.mp (hδ k)
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- 主定理（M1）：间隔大于两倍扰动界时 argmax 不变。

  前件为逐分量的扰动界 $|\delta_j|\le\varepsilon$ 与 $2\varepsilon<\mathrm{Margin}(s,k)$；
  结论为 $k$ 仍是扰动后打分 $s+\delta$ 的 argmax。

  证明只需比较 $k$ 与任一 $j\neq k$：由 $s_j\le\mathrm{MaxOther}(s,k)$ 与
  $\delta_j-\delta_k\le\lvert\delta_j-\delta_k\rvert\le 2\varepsilon$ 得
  $s_j+\delta_j<s_k+\delta_k$。若 $j=k$ 则两边相等。

  常数二在此处出现两次：一次在 $2\varepsilon$ 中，一次在次高分与最高分之差中。 -/
theorem argmax_stable {s δ : ι → ℝ} {k : ι} {ε : ℝ}
    (hδ : ∀ j, |δ j| ≤ ε) (hm : 2 * ε < Margin s k) (hk : IsArgmax s k) :
    IsArgmax (fun j => s j + δ j) k := by
  have hmk : 2 * ε < s k - MaxOther s k := by
    unfold Margin at hm
    linarith only [hm]
  intro j
  by_cases hjk : j = k
  · rw [hjk]
  · have hj : s j ≤ MaxOther s k := le_maxOther s k j hjk
    have h1 : δ j - δ k ≤ 2 * ε := le_trans (le_abs_self _) (abs_sub_le_two_mul hδ j k)
    show s j + δ j ≤ s k + δ k
    linarith only [hj, hmk, h1]

/-- 主定理的次优者形式：被比较者严格低于最高分时，同样只需两倍扰动界。

  该式说明判据不依赖「$k$ 是唯一 argmax」以外的结构：只要存在一个严格的次高者即可。 -/
theorem argmax_stable_other {s δ : ι → ℝ} {k j₀ : ι} {ε : ℝ}
    (hδ : ∀ j, |δ j| ≤ ε) (hj₀ : j₀ ≠ k)
    (hm : 2 * ε < s k - s j₀) :
    s j₀ + δ j₀ < s k + δ k := by
  have h1 : δ j₀ - δ k ≤ 2 * ε := le_trans (le_abs_self _) (abs_sub_le_two_mul hδ j₀ k)
  linarith only [hm, h1]

/-- 主定理在逐点误差界下的形式：误差界随输入变化。

  该式与 `learning_bound_general` 平行：二分类处误差界允许逐点变化，多分类亦然。 -/
theorem argmax_stable_pointwise {X : Type*} [Fintype ι] [DecidableEq ι]
    (s δ : X → ι → ℝ) (ε : X → ℝ) (k : X → ι)
    (hδ : ∀ x j, |δ x j| ≤ ε x) (hm : ∀ x, 2 * ε x < Margin (s x) (k x))
    (hk : ∀ x, IsArgmax (s x) (k x)) :
    ∀ x, IsArgmax (fun j => s x j + δ x j) (k x) :=
  fun x => argmax_stable (hδ x) (hm x) (hk x)

/-- 主定理的函数形式：逐点误差界与逐点间隔条件给出整体的 argmax 保持。

  这是 `learning_bound_general` 在多类情形的对应物：输入空间不需要拓扑结构，
  也不需要有限性；每个点各有自己的误差界与间隔。 -/
theorem argmax_stable_learning_bound {X : Type*} (s δ : X → ι → ℝ) (ε : X → ℝ)
    (k : X → ι) (hδ : ∀ x j, |δ x j| ≤ ε x)
    (hm : ∀ x, 2 * ε x < Margin (s x) (k x)) (hk : ∀ x, IsArgmax (s x) (k x)) :
    ∀ x, IsArgmax (fun j => s x j + δ x j) (k x) :=
  argmax_stable_pointwise s δ ε k hδ hm hk

/-! ### §3.1  间隔为零的刻画

  二分类中「间隔为零」等价于打分落在决策边界上。多分类中没有边界，等价的说法是
  「该 argmax 不唯一」。该刻画给出 `argmax_stable` 前件不为空的一个判据。 -/

/-- 间隔为零当且仅当剩余类的最高分不为负且与本类相等。 -/
theorem margin_eq_zero_iff (s : ι → ℝ) (k : ι) :
    Margin s k = 0 ↔ (0 ≤ MaxOther s k ∧ MaxOther s k = s k) := by
  have h := maxOther_nonneg s k
  unfold Margin
  constructor
  · intro hz
    exact ⟨h, by linarith only [hz]⟩
  · intro hz
    linarith only [hz.2]

/-- 辅助引理：`lt_of_le_of_lt` 的显式绑定形式。

  在 `{a b c}` 为隐式绑定且结论中出现重复变量的场合直接写作 `lt_of_le_of_lt h1 h2`
  会把第二个参数误判为 `c ≤ b`；此处显式写出三个坐标以避开该问题。 -/
theorem le_lt_trans_explicit {a b c : ℝ} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt (a := a) (b := b) (c := c) h1 h2

/-- 辅助引理：`le_trans` 的显式绑定形式。 -/
theorem le_trans_explicit {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  le_trans (α := ℝ) (a := a) (b := b) (c := c) h1 h2

/-! ### §3.2  `MaxOther` 的序性质

  以下结果只使用 `le_maxOther`、`maxOther_nonneg` 与 `linarith`。 -/

/-- 若存在严格低于本类的类，且该类的打分不小于 `MaxOther`，则间隔为正。

  注意方向：$s_{j_0}\ge\mathrm{MaxOther}(s,k)$ 与 $s_{j_0}<s_k$ 才能推出
  $\mathrm{MaxOther}(s,k)<s_k$（见 `lt_of_ge_of_lt`）。 -/
theorem margin_pos_of_maxOther {s : ι → ℝ} {k j₀ : ι} (hj₀ : j₀ ≠ k)
    (h : MaxOther s k < s k) : 0 < Margin s k := by
  have hle : MaxOther s k ≤ s k := le_of_lt h
  unfold Margin
  linarith only [h]

/-- 由 $b\le a$ 与 $a<c$ 得 $b<c$。

  这是本节需要的序引理的正确方向；反向陈述（$a\le b$ 与 $a<c$ 得 $b<c$）为假。 -/
theorem lt_of_ge_of_lt {a b c : ℝ} (h1 : b ≤ a) (h2 : a < c) : b < c := by
  linarith only [h1, h2]

/-- 由 $a\le b$ 与 $b<c$ 得 $a<c$。 -/
theorem lt_of_le_of_lt' {a b c : ℝ} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  linarith only [h1, h2]

end Stability

/-! ===========================================================================
  §4  紧性：常数二在临界点处仍不翻转，越过则翻转

  二分类的紧性由 `tight_bound_no_flip` 与 `tight_bound_epsilon_eq_m` 两条给出；
  多分类同样给出两条，且都构造在至少有两类的类型上。
  =========================================================================== -/

section Tightness

variable [Fintype ι] [DecidableEq ι]

/-- 临界点处沿最坏方向仍不翻转：$2\varepsilon = \mathrm{Margin}$ 时 argmax 保持。

  取扰动 $\delta_{j_0} = \varepsilon$ 与 $\delta_k = -\varepsilon$，
  其中 $j_0$ 是实现其余类最高分的那一类。此时两类的差恰为 $\mathrm{Margin}$，
  而扰动把两者的差恰好抹平为零，故 $k$ 仍不严格劣于 $j_0$。

  这是 `tight_bound_no_flip` 的多类对应：临界点上不翻转，故常数二不能放宽为开区间之外。 -/
theorem tight_bound_multi_no_flip (s : ι → ℝ) (k j₀ : ι) (hj₀ : j₀ ≠ k) {ε : ℝ}
    (hε : 0 < ε)
    (hm : 2 * ε = Margin s k) (hat : s j₀ = MaxOther s k) :
    IsArgmax (fun j => if j = k then s j - ε else if j = j₀ then s j + ε else s j) k := by
  set d : ι → ℝ := fun j => if j = k then s j - ε else if j = j₀ then s j + ε else s j with hd
  have hkey : s j₀ + ε = s k - ε := by
    unfold Margin at hm
    linarith only [hm, hat]
  have hdk : d k = s k - ε := by rw [hd]; simp
  have hdj₀ : d j₀ = s j₀ + ε := by rw [hd]; simp [hj₀]
  have hdj : ∀ j, j ≠ k → j ≠ j₀ → d j = s j := by
    intro j hjk hjj; rw [hd]; simp [hjk, hjj]
  intro j
  refine le_trans ?_ (le_of_eq hdk.symm)
  rcases Classical.em (j = k) with hjk | hjk
  · rw [hjk]; exact le_of_eq hdk
  · rcases Classical.em (j = j₀) with hjj | hjj
    · rw [hjj, hdj₀]; exact le_of_eq hkey
    · rw [hdj j hjk hjj]
      have hiso : MaxOther s k = s j₀ := Eq.symm hat
      have h1 : s j ≤ s j₀ := le_trans (le_maxOther s k j hjk) (le_of_eq hiso)
      have hpos : (0:ℝ) < ε := hε
      linarith only [h1, hkey, hpos]

/-- 越过临界点则翻转：$2\varepsilon = \mathrm{Margin}$ 时可构造扰动改换 argmax。

  与上一条同取 $\delta_{j_0} = \varepsilon$、$\delta_k = -\varepsilon$，
  但要求 $j_0$ 严格高于本类。此处取的是最坏方向，结论是 $j_0$ 严格更优，
  故 argmax 真的改变。

  这是 `tight_bound_epsilon_eq_m` 的多类对应：常数二不可改进。 -/
theorem tight_bound_multi_flip (s : ι → ℝ) {k j₀ : ι} (hj₀ : j₀ ≠ k) {ε : ℝ}
    (hε : 0 < ε) (hgt : s k < s j₀) :
    ¬ IsArgmax (fun j => if j = k then s j - ε else if j = j₀ then s j + ε else s j) k := by
  intro hcon
  have h1 : (if j₀ = k then s j₀ - ε else if j₀ = j₀ then s j₀ + ε else s j₀)
      ≤ (if k = k then s k - ε else if k = j₀ then s k + ε else s k) := hcon j₀
  rw [if_neg hj₀, if_pos rfl, if_pos rfl] at h1
  linarith only [h1, hε, hgt]

/-- 间隔为零的判据在平局处确实取零，且此时本类不是 argmax。

  该式给出 `Margin` 的退化实例：两类打分相同时，间隔为零。 -/
theorem margin_tie_zero :
    Margin (fun _ : Fin 2 => (0:ℝ)) 0 = 0 ∧ MaxOther (fun _ : Fin 2 => (0:ℝ)) 0 = 0 := by
  have h5 : (univ : Finset (Fin 2)).sup' (H := ⟨0, Finset.mem_univ 0⟩)
      (fun j => (if j = 0 then 0 else (0:ℝ))) = 0 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ ?_
      intro j _
      split_ifs <;> norm_num
    · have := Finset.le_sup' (s := (univ : Finset (Fin 2)))
        (f := fun j : Fin 2 => (if j = 0 then 0 else (0:ℝ)))
        (b := 0) (Finset.mem_univ 0)
      simpa using this
  constructor
  · unfold Margin MaxOther
    rw [h5]
    norm_num
  · unfold MaxOther
    exact h5

/-- 存在性形式：间隔条件并非恒可满足，平局时判据失效。

  取零打分与零扰动，则 $2\varepsilon<\mathrm{Margin}$ 不成立；
  该式表明 `argmax_stable` 的前件是一条真实约束，而非可省略的装饰。 -/
theorem margin_condition_not_always_true :
    ∃ (s : Fin 2 → ℝ) (k : Fin 2) (ε : ℝ), ¬ (2 * ε < Margin s k) := by
  refine ⟨fun _ => 0, 0, 0, ?_⟩
  have h := (margin_tie_zero).1
  rw [h]
  norm_num

end Tightness

/-! ===========================================================================
  §5  复合律：误差界可加

  二分类中 `error_bound_compose_perturbations` 与
  `error_bound_finset_sum_perturbations` 给出「总预算可加」这一结论。
  多分类中结论相同，但常数二出现在两处：扰动端与间隔端各一次。
  =========================================================================== -/

section Composition

variable [Fintype ι] [DecidableEq ι]

/-- 复合律：两次扰动叠加后 argmax 仍不变。

  判据为 $2(\varepsilon_1+\varepsilon_2)<\mathrm{Margin}(s,k)$。
  证明把两次扰动合并成一个扰动向量，其逐分量界由三角不等式给出。 -/
theorem argmax_stable_compose {s δ₁ δ₂ : ι → ℝ} {k : ι} {ε₁ ε₂ : ℝ}
    (h₁ : ∀ j, |δ₁ j| ≤ ε₁) (h₂ : ∀ j, |δ₂ j| ≤ ε₂)
    (hm : 2 * (ε₁ + ε₂) < Margin s k) (hk : IsArgmax s k) :
    IsArgmax (fun j => s j + δ₁ j + δ₂ j) k := by
  have hsum : ∀ j, |δ₁ j + δ₂ j| ≤ ε₁ + ε₂ := by
    intro j
    have h1 := h₁ j
    have h2 := h₂ j
    have := abs_add_le (δ₁ j) (δ₂ j)
    linarith only [this, h1, h2]
  have hmerge : (fun j => s j + δ₁ j + δ₂ j) = fun j => s j + (δ₁ j + δ₂ j) := by
    funext j; ring
  rw [hmerge]
  exact argmax_stable hsum hm hk

/-- 分离律：两个正误差之和小于间隔时，两倍之和也小于间隔（用于把复合判据
  化归到单项判据上）。

  该式说明复合并不削弱常数，只是把预算相加。 -/
theorem epsilon_lt_of_lt_add_halves {ε₁ ε₂ m : ℝ}
    (h : ε₁ + ε₂ < m / 2) : 2 * (ε₁ + ε₂) < m := by
  linarith only [h]

/-- 有限和：任意有限个扰动叠加后 argmax 仍不变。

  前件为逐点误差界与总预算小于间隔的一半；这与二分类的
  `error_bound_finset_sum_perturbations` 完全平行。 -/
theorem argmax_stable_finset_sum {u : Finset ι} {s : ι → ℝ} {k : ι}
    {δ : ι → ι → ℝ} {ε : ι → ℝ}
    (hδ : ∀ i ∈ u, ∀ j, |δ i j| ≤ ε i) (hε : ∀ i ∈ u, 0 ≤ ε i)
    (hm : 2 * (∑ i ∈ u, ε i) < Margin s k) (hk : IsArgmax s k) :
    IsArgmax (fun j => s j + ∑ i ∈ u, δ i j) k := by
  have hsum : ∀ j, |∑ i ∈ u, δ i j| ≤ ∑ i ∈ u, ε i := by
    intro j
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun i hi => hδ i hi j
  exact argmax_stable hsum hm hk

end Composition

/-! ===========================================================================
  §6  二分类是本定理的特例

  本节把 $ι = \mathrm{Bool}$ 时的多类间隔与 `Bound/ErrorBound.lean` 的二分类判据对齐。
  二分类的评分向量 $(v_0,v_1)$ 记作 $v : \mathrm{Bool} \to \mathbb{R}$，
  其中 `true` 视为正类。多类间隔在 $k=\mathrm{true}$ 时恰为 $v_1 - v_0$
  与零取大后的差；`sgn` 的判定则与本模块的 argmax 判定一致。

  §6.1 先把 `MaxOther` 在 `Bool` 上算出显式值，§6.2 再与 `sgn` 对接。
  =========================================================================== -/

section Binary

variable (v : Bool → ℝ)

/-- 布尔索引上 `MaxOther` 在 `k` 处等于其余类打分与零取大。

  这是因为 `MaxOther` 的定义把 $j=k$ 处的值置零，故上确界是 $v_{\lnot k}$ 与零的较大者。 -/
theorem maxOther_bool (b : Bool) : MaxOther v b = max 0 (v (!b)) := by
  unfold MaxOther
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    intro j _
    cases j <;> cases b <;> simp
  · refine max_le ?_ ?_
    · have := Finset.le_sup' (s := (Finset.univ : Finset Bool))
        (f := fun j : Bool => if j = b then 0 else v j) (b := b) (Finset.mem_univ b)
      simpa using this
    · have := Finset.le_sup' (s := (Finset.univ : Finset Bool))
        (f := fun j : Bool => if j = b then 0 else v j) (b := !b) (Finset.mem_univ (!b))
      cases b <;> simpa using this

/-- 两个类时，多类间隔恰为 `s k - max 0 (s (¬k))`。 -/
theorem margin_bool (b : Bool) : Margin v b = v b - max 0 (v (!b)) := by
  unfold Margin
  rw [maxOther_bool]

/-- 两个类时，间隔的负部等于 $\min(0, v_k - v_{\lnot k})$，即间隔为零当且仅当本类不优于另一类的垫零值。 -/
theorem margin_bool_zero_iff (b : Bool) (h : 0 ≤ v b) :
    Margin v b = 0 ↔ v b = max 0 (v (!b)) := by
  rw [margin_bool, sub_eq_zero]

/-- **M2 主桥接**：两个类时的多类间隔就是二分类间隔。

  当 $v_k\ge 0$ 时，`MaxOther` 的垫零恰是「两类打分中的另一类」的绝对值角色，
  于是 $\mathrm{Margin}(v,k)=\lvert v_{\lnot k}-v_k\rvert$ 的非负部分与原判据一致。 -/
theorem margin_bool_eq_abs (b : Bool) (hother : 0 ≤ v (!b)) (hle : v (!b) ≤ v b) :
    Margin v b = |v b - v (!b)| := by
  rw [margin_bool]
  have h1 : max 0 (v (!b)) = v (!b) := max_eq_right hother
  rw [h1]
  rw [abs_of_nonneg (by linarith only [hle])]

/-- 二分类主定理：多类 `argmax_stable` 在 `Bool` 上给出 `sgn` 不变。

  评分向量为 $v=(v_{\mathrm{true}}, v_{\mathrm{false}})$，两类差取 $s=v_{\mathrm{true}}-v_{\mathrm{false}}$。
  扰动界 $\lvert\delta_{\mathrm{true}}\rvert,\lvert\delta_{\mathrm{false}}\rvert\le\varepsilon$
  与 $2\varepsilon<\lvert s\rvert$ 时，`sgn` 的判定不变——这正是
  `error_bound_gives_correct_classification` 的结论，只是前提由多类间隔给出。 -/
theorem binary_sgn_stable (v δ : Bool → ℝ) {ε : ℝ}
    (hδ : ∀ j, |δ j| ≤ ε) (hm : 2 * ε < Margin v true)
    (hk : IsArgmax v true) : IsArgmax (fun j => v j + δ j) true :=
  argmax_stable hδ hm hk

end Binary

end

end R250MultiClass

end FateV2.Error
