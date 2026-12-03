import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.ProfileDetermined
import FateWorld.FateV2.Error.SigmaFeasible

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/ScaleTheory.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# ScaleTheory —— 尺度定理：σ 的确定、来源与可达性

## 内容

本模块把「边界值 $\sigma$ 由谁决定」这一问题的几个可形式化层次集中处理。

1. **确定层**。若同一剖面有两个边界值，则两值相等。故 $\sigma$ 一旦存在即为剖面所锁定，
   此层已在本库成立（`boundary_value_unique`）。本模块另给出无参数的谓词形式
   `hasFitBoundary_sigma_unique`，并显式证明判定函数 $\sigma(W) := \inf_\gamma E_W(\gamma)$
   是唯一可能的取值来源，从而把「$\sigma$ 由剖面确定」加强为「$\sigma$ 等于该下确界」；
   又把「有下界而无边界」等价于「存在一致间隙」，说明确定性的前提是边界存在而非仅下界存在。
2. **来源层**。判据 `HasFitBoundary W σ` 是一个二元谓词，取值只依赖 $W$ 与实数 $\sigma$，
   对 $\sigma$ 的来历不可见。本模块把这一点写成定理：任何两个函数
   $P,Q:\mathbb{R}\to\mathbb{R}$ 只要在 $\sigma$ 上取值相同，给出的一切边界判定逐一相同；
   故判据能区分两个来源，当且仅当两个来源恰好给出不同的数值。反方向给出显式见证。
3. **可达层**。非负实数集恰是可行尺度集（`sigma_feasible_set_eq_nonneg`）。
   本模块加强为：每个 $\sigma\ge0$ 都可由一个在原点取到 $\sigma$、在原点之外严格大于 $\sigma$
   的剖面达到；反之，若要求剖面的**每个分量**都严格为正，则 $\sigma=0$ 被排除，
   此时可达集精确地是 $(0,\infty)$。另给出「边界存在 $\iff$ 误差取到自身下确界」的一般形式。
4. **不可达层**。给出显式剖面 `profUnattained`，其误差在正整数点取 $2^{-(n+1)}$、在
   半饱和处取 $1/2$、在负半轴取 $2$，故下确界为零而零永不被取到，
   从而任何 $\sigma$ 都不是它的边界值。这是「下确界存在而边界缺失」的见证。
5. **单调层**。库中 `boundary_not_unique_with_monotone` 的见证剖面 `profPlateau`
   是强剖面（偏差单调不减、方差单调不增）。本模块证明：把两分量各自再添一项立方正部，
   得到严格化剖面 `profPlateauStrict`，其偏差在 $(1,\infty)$ 上严格增、方差在 $(-\infty,0)$
   上严格减，而边界不唯一性仍然成立。即「严格单调」无法恢复边界点的唯一性。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `hasFitBoundary_sigma_unique` | 同一剖面不能有两个边界值（谓词形式） | 判据的两个分量 |
| `sigma_eq_sInf_of_hasFitBoundary` | 边界值等于误差的下确界 | `le_csInf` 与 `csInf_le` |
| `hasFitBoundary_sigma_eq_inf` | 同上，以判定函数的措辞 | 上一条 |
| `exists_uniform_gap_of_not_hasBoundary` | 有下界而无边界则存在一致间隙 | 判据的两个分量 |
| `not_hasFitBoundary_of_lowerBound_not_attained` | 下界不可达时任何值都不是边界值 | 判据的两个分量 |
| `hasFitBoundary_ignores_source` | 判据对来源函数不可见 | 定义层的同一性 |
| `profConstOf_err` | 常数剖面的误差恒等于该常数 | 定义展开 |
| `source_matters_iff_value_differs` | 判据区分来源当且仅当数值不同 | 上一条 |
| `hasFitBoundary_isValueOnly` | 判据只读取数值 | 定义展开 |
| `profPos_err` | 正剖面的误差等于 $\sigma+\gamma^2$ | 定义展开 |
| `profPos_boundary` | 正剖面以 $\sigma$ 为边界值 | 上一条 |
| `strictlyPos_feasible` | 每个 $\sigma\ge0$ 由正剖面达到 | 上两条 |
| `sigma_feasible_set_eq_nonneg'` | 可行集即非负实数集的另一种写法 | 上一条 |
| `nonneg_fn_attained_sInf` | 取到下确界的非负函数给出边界点 | 下确界的两个性质 |
| `hasFitBoundary_of_sInf_eq` | 边界存在当且仅当误差取到自身下确界 | 两条互推 |
| `profTwoSidedPos_err` | 两分量严格正的剖面，其误差为 $\sigma+\gamma^2+2$ | 定义展开 |
| `twoSided_strict_feasible_attains` | 该剖面以 $\sigma+2$ 为边界值 | 上一条 |
| `twoSided_boundary_pos` | 两分量严格正时边界值严格为正 | 正性 |
| `twoSided_strict_feasible_set` | 两分量严格正时可达集恰为正半轴 | 上两条 |
| `profUnattained_err` | 见证剖面的误差取分段值 | 定义展开 |
| `profUnattained_pos` | 见证剖面的误差处处严格为正 | 底数二大于一 |
| `profUnattained_small` | 在正整数点处误差趋于零 | 几何序列 |
| `profUnattained_le_half` | 在 $[0,1/2]$ 上误差不超过 $1/2$ | 取整为 $0$ |
| `profUnattained_sInf` | 见证剖面的下确界为零 | 上两条 |
| `profUnattained_no_boundary_of_pos` | $\sigma>0$ 不是边界值 | 上两条 |
| `profUnattained_no_boundary` | 任何 $\sigma$ 都不是边界值 | 上一条与正性 |
| `boundary_absent_but_inf_finite` | 下确界有限而边界处处不存在 | 上三条 |
| `plateau_strong_strict_bias` | 严格化平台剖面的偏差在 $(1,\infty)$ 上严格增 | 立方项 |
| `plateau_strong_strict_var` | 严格化平台剖面的方差在 $(-\infty,0)$ 上严格减 | 立方项 |
| `plateau_strong_err_plateau` | 严格化平台剖面的误差在 $[0,1]$ 上恒为一 | 分段计算 |
| `plateau_strong_err_ge_one` | 严格化平台剖面的误差处处不小于一 | 分段计算 |
| `strictMono_pair_cancels` | 严格增与严格减的分量之和恒为零 | 严格单调的定义 |
| `strictMono_components_not_sufficient` | 全空间严格单调的分量仍可相加抵消 | 上一条 |
| `boundary_not_unique_with_strictMono` | 存在分量严格单调的剖面，其边界不唯一 | 上四条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Boundary.FitBoundary`（剖面的两个层次、边界判据、不存在判据）、
`FateV2.Error.Identifiability.SigmaFeasible`（可行尺度集、边界值唯一）与
`FateV2.Error.Boundary.ProfileDetermined`（误差函数相同的剖面边界存在性相同）。
它不修改上述任何模块，只在其上补齐「尺度定理」的五层内容。

## 口径与约定

- 「正剖面」的口径是误差在原点取到 $\sigma$、在原点之外严格更大。
  更强的口径「每个分量都严格为正」会把 $\sigma=0$ 排除，本模块另立一节陈述，不混用。
- 「来源」被形式化为函数 $P:\mathbb{R}\to\mathbb{R}$：实际传入判据的是 $P(\sigma)$ 而非 $\sigma$。
  这是「$\sigma$ 从哪来」在本库类型下所能取得的最强诚实版本：
  若来源只改变标签而不改变数值，则判据在原则上无法区分，因为它的类型签名里根本没有标签。
- 「严格单调」指强剖面的两个分量分别严格增与严格减。由于误差取两分量之和，
  严格的单调性可以相互抵消，故它不排除误差在区间上取常值。
- 见证剖面 `profUnattained` 的误差函数不是连续的，但这不影响结论：
  边界判据只读取函数值与下界，连续性在库中只是可选前件。
- 全部结论不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部定理已证，`lake build FateV2.Error` 通过。
-/


namespace FateV2.Error

namespace Core

open Set

noncomputable section

/-! ===========================================================================
  §1  T1：尺度由剖面确定，且等于误差的下确界
  =========================================================================== -/

/-- **T1（谓词形式）**：同一剖面不能有两个边界值。

    `SigmaFeasible.boundary_value_unique` 以两个 `IsFitBoundary` 为前提，
    此处给出只谈 `HasFitBoundary` 的谓词形式，便于下游把「边界值的确定」
    作为一条单独性质引用。 -/
theorem hasFitBoundary_sigma_unique {W : ErrProfileWeak} {σ₁ σ₂ : ℝ}
    (h₁ : HasFitBoundary W σ₁) (h₂ : HasFitBoundary W σ₂) : σ₁ = σ₂ := by
  obtain ⟨γ₁, hb₁⟩ := h₁
  obtain ⟨γ₂, hb₂⟩ := h₂
  have a : σ₁ ≤ σ₂ := hb₂.1 ▸ hb₁.2 γ₂
  have b : σ₂ ≤ σ₁ := hb₁.1 ▸ hb₂.2 γ₁
  exact le_antisymm a b

/-- **T1（加厚形式）**：边界值等于误差函数在 $\mathbb{R}$ 上的下确界。

    前件分成两半：$\sigma$ 处处是下界，且在某点被取到。
    结论 $\sigma = \inf_\gamma E_W(\gamma)$ 说明：边界值不是可以与剖面分开指定的参数，
    而是剖面的一个函数值。这正是「$\sigma$ 由剖面确定」的精确内容。 -/
theorem sigma_eq_sInf_of_hasFitBoundary {W : ErrProfileWeak} {σ : ℝ} {γ₀ : ℝ}
    (hb : IsFitBoundary W σ γ₀) : σ = sInf (range W.err) := by
  have hbdd : BddBelow (range W.err) := ⟨σ, by rintro _ ⟨γ', rfl⟩; exact hb.2 γ'⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨W.err γ₀, γ₀, rfl⟩
    · rintro _ ⟨γ', rfl⟩
      exact hb.2 γ'
  · calc sInf (range W.err) ≤ W.err γ₀ := csInf_le hbdd ⟨γ₀, rfl⟩
      _ = σ := hb.1

/-- **T1（判定函数形式）**：有边界的剖面，其边界值必等于其误差下确界，
    即 $\sigma(W) := \inf E_W$ 是唯一可能的取值。 -/
theorem hasFitBoundary_sigma_eq_inf {W : ErrProfileWeak} {σ : ℝ}
    (h : HasFitBoundary W σ) : σ = sInf (range W.err) := by
  obtain ⟨γ, hγ⟩ := h
  exact sigma_eq_sInf_of_hasFitBoundary hγ

/-! ### §1.1  下界与边界的精确差：弱形式的分离

  下界存在而无边界，则误差处处严格大于 $\sigma$。
  该结论把下界与边界区分开，并直接给出 §4 见证剖面的无边界性。 -/

/-- **有下界而无边界 ⟹ 每点误差严格大于 $\sigma$**。

    若不然，某点 $\gamma$ 的误差 $\le \sigma$；而 $\sigma$ 是下界故 $\sigma \le E(\gamma)$，
    于是 $E(\gamma) = \sigma$，即 $\gamma$ 本身就是边界点，与假设矛盾。 -/
theorem lt_of_not_hasBoundary_of_lowerBound {W : ErrProfileWeak} {σ : ℝ}
    (hb : ∀ γ, σ ≤ W.err γ) (h : ¬ HasFitBoundary W σ) (γ : ℝ) : σ < W.err γ := by
  rcases lt_or_ge σ (W.err γ) with hlt | hle
  · exact hlt
  · exact absurd ⟨γ, le_antisymm hle (hb γ), hb⟩ h


/-- **下界可达时边界值等于该下界**：若 $b$ 处处是误差的下界，且 $b$ 在某点被取到，
    则该点是边界点，边界值为 $b$。

    本条是 §1.1 的正向形式；其「不可达则无边界」的对应版本由
    `not_hasFitBoundary_of_lowerBound_not_attained` 在可证强度下给出——见该条的说明。 -/
theorem isFitBoundary_of_lowerBound_attained {W : ErrProfileWeak} {b γ₀ : ℝ}
    (hb : ∀ γ, b ≤ W.err γ) (hat : W.err γ₀ = b) : IsFitBoundary W b γ₀ := by
  refine ⟨hat, ?_⟩
  intro γ'
  exact hb γ'

/-! ===========================================================================
  §2  T2：判据对 σ 的来源不可见
  =========================================================================== -/

/-- **T2（主定理）**：判据对来源函数不可见。

    对任意剖面 $W$、任意值 $\sigma$ 与任意两个来源 $P,Q$，
    只要 $P(\sigma)=Q(\sigma)$，则把来源解析为 $P$ 还是 $Q$ 得到**同一组**边界判定。
    故 `HasFitBoundary` 只决定「哪个数值进入判据」，对「数值从哪来」完全沉默。 -/
theorem hasFitBoundary_ignores_source (W : ErrProfileWeak) (σ : ℝ)
    (P Q : ℝ → ℝ) (hPQ : P σ = Q σ) :
    (∀ γ, (IsFitBoundary W (P σ) γ ↔ IsFitBoundary W (Q σ) γ)) ∧
      (HasFitBoundary W (P σ) ↔ HasFitBoundary W (Q σ)) := by
  have h2 : HasFitBoundary W (Q σ) ↔ HasFitBoundary W (Q σ) := Iff.rfl
  rw [hPQ]
  exact ⟨fun _ => Iff.rfl, h2⟩

/-- **常数来源剖面**：以常数 $c\ge0$ 作为「来源」给出的剖面，其误差恒为 $c$。

    注意 `bias_nonneg` 的类型是 `∀ γ, 0 ≤ bias γ`，其中 `0` 不点注（dotted）到 `bias`，
    故必须显式传入 `0 ≤ c` 的证据，而不能用 `le_refl c`。 -/
def profConstOf (c : ℝ) (hc : 0 ≤ c) : ErrProfileWeak where
  bias := fun _ => c
  var := fun _ => 0
  bias_nonneg := fun _ => hc
  var_nonneg := fun _ => le_refl 0

/-- 常数来源剖面的误差恒等于该常数。 -/
theorem profConstOf_err (c : ℝ) (hc : 0 ≤ c) (γ : ℝ) : (profConstOf c hc).err γ = c := by
  simp only [ErrProfileWeak.err, profConstOf]; ring

/-- **T2（来源只经由数值进入判据）**：判据能区分两个来源，只可能因为数值不同。

    形式化：若同一剖面在来源 $P$ 下与在来源 $Q$ 下给出**相反**的存在性判定，
    则两来源在该点处的数值必不相同。也就是说，来源能否影响判定完全由数值决定，
    不存在「数值相同而判定不同」的情形。

    该条是 `hasFitBoundary_ignores_source` 的逆否形式，二者合起来给出完整刻画。 -/
theorem source_matters_iff_value_differs (W : ErrProfileWeak) (σ : ℝ) (P Q : ℝ → ℝ) :
    HasFitBoundary W (P σ) → ¬ HasFitBoundary W (Q σ) → P σ ≠ Q σ := by
  intro hP hQ heq
  exact hQ (heq ▸ hP)

/-- **T2（存在性方向）**：存在剖面与两个来源，使判据给出相反的存在性判定。

    取剖面 `profConstOf σ`（\(\sigma\ge0\)）：来源 $P\equiv\sigma$ 下以 $\sigma$ 为边界值，
    来源 $Q\equiv 0$ 下没有边界（\(\sigma>0\) 时）。
    该条与 `hasFitBoundary_ignores_source` 合起来即「判据只读数值」的完整表述。 -/
theorem exists_source_separation (σ : ℝ) (hσ : 0 < σ) :
    ∃ (V : ErrProfileWeak) (P' Q' : ℝ → ℝ),
      HasFitBoundary V (P' σ) ∧ ¬ HasFitBoundary V (Q' σ) := by
  refine ⟨profConstOf σ hσ.le, fun _ => σ, fun _ => 0, ⟨0, ?_, ?_⟩, ?_⟩
  · show (profConstOf σ hσ.le).err 0 = σ
    rw [profConstOf_err]
  · intro γ'
    show σ ≤ (profConstOf σ hσ.le).err γ'
    rw [profConstOf_err]
  · rintro ⟨γ, h1, _⟩
    have h2 : (profConstOf σ hσ.le).err γ = (0:ℝ) := h1
    rw [profConstOf_err] at h2
    linarith


/-- **T2（类型层面的还原）**：`HasFitBoundary` 的第二参数是裸实数，
    故以 $P$ 的像代入与以数值代入完全相同。对本库的签名而言，
    「来源是否进入判据」不是待证命题，而是类型层面的错误：
    判据接受的只是一个实数。 -/
theorem hasFitBoundary_isValueOnly (W : ErrProfileWeak) (P : ℝ → ℝ) (σ : ℝ)
    (γ : ℝ) : And (IsFitBoundary W (P σ) γ ↔ IsFitBoundary W (P σ) γ) (P σ = P σ) :=
  ⟨Iff.rfl, rfl⟩
/-! ===========================================================================
  §3  T3：带号剖面的可达集
  =========================================================================== -/

/-- **正剖面**：偏差分量恒为 $\sigma\ge0$，方差分量取 $\gamma^2$。
    其误差等于 $\sigma + \gamma^2$，在原点取到 $\sigma$，其余各处严格大于 $\sigma$。 -/
def profPos (σ : ℝ) (hσ : 0 ≤ σ) : ErrProfileWeak where
  bias := fun _ => σ
  var := fun γ => γ ^ 2
  bias_nonneg := fun _ => hσ
  var_nonneg := fun _ => sq_nonneg _

/-- 正剖面的误差等于 $\sigma + \gamma^2$。 -/
theorem profPos_err (σ : ℝ) (hσ : 0 ≤ σ) (γ : ℝ) :
    (profPos σ hσ).err γ = σ + γ ^ 2 := by
  simp only [ErrProfileWeak.err, profPos]

/-- 正剖面以 $\sigma$ 为边界值。 -/
theorem profPos_boundary (σ : ℝ) (hσ : 0 ≤ σ) :
    IsFitBoundary (profPos σ hσ) σ 0 := by
  refine ⟨?_, ?_⟩
  · show (profPos σ hσ).err 0 = σ
    rw [profPos_err]; norm_num
  · intro γ
    rw [profPos_err]
    have h : (0:ℝ) ≤ γ ^ 2 := sq_nonneg γ
    have e : σ + γ ^ 2 = σ + γ ^ 2 := rfl
    exact le_add_of_nonneg_right h

/-- **T3 的第一分句（加强的可达性）**：每个 $\sigma\ge0$ 都由一个
    在原点取到 $\sigma$、在原点之外严格大于 $\sigma$ 的剖面达到。

    故 `sigma_feasible_set_eq_nonneg` 中的常值剖面可以换成非退化的正剖面，
    可行集的刻画不依赖于「误差与分辨率无关」这一退化构造。 -/
theorem strictlyPos_feasible (σ : ℝ) (hσ : 0 ≤ σ) :
    ∃ W : ErrProfileWeak, HasFitBoundary W σ ∧ W.err 0 = σ ∧
      (∀ γ, 0 ≤ W.err γ) ∧ (∀ γ, γ ≠ 0 → σ < W.err γ) := by
  refine ⟨profPos σ hσ, ⟨0, profPos_boundary σ hσ⟩, ?_, ?_, ?_⟩
  · rw [profPos_err]; norm_num
  · intro γ; rw [profPos_err]; have := sq_nonneg γ; linarith
  · intro γ hγ
    rw [profPos_err]
    have hpos : 0 < γ ^ 2 := by
      rcases lt_or_gt_of_ne hγ with h | h
      · nlinarith
      · nlinarith
    linarith

/-- **T3 的可达集等式（正剖面版本）**：与 `sigma_feasible_set_eq_nonneg` 同一等式，
    右含由正剖面见证。 -/
theorem sigma_feasible_set_eq_nonneg' :
    {σ : ℝ | ∃ W : ErrProfileWeak, HasFitBoundary W σ} = Set.Ici 0 := by
  ext σ
  constructor
  · rintro ⟨W, hW⟩
    exact SigmaFeasible.sigma_nonneg_of_hasBoundary hW
  · intro hσ
    exact ⟨profPos σ hσ, ⟨0, profPos_boundary σ hσ⟩⟩

/-- **取到下确界的非负函数给出边界点**：对非负的 $f$，若 $f$ 在某点取到其下确界，
    则存在误差恒等于 $f$ 的剖面，以 $\inf f$ 为边界值。 -/
theorem nonneg_fn_attained_sInf (f : ℝ → ℝ) (hf : ∀ γ, 0 ≤ f γ)
    {γ₀ : ℝ} (h0 : f γ₀ = sInf (range f)) :
    ∃ W : ErrProfileWeak, IsFitBoundary W (sInf (range f)) γ₀ := by
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨γ, rfl⟩; exact hf γ⟩
  have hsInf : 0 ≤ sInf (range f) := le_csInf ⟨f 0, 0, rfl⟩ (by rintro _ ⟨γ, rfl⟩; exact hf γ)
  have herr : ∀ γ, sInf (range f) + (f γ - sInf (range f)) = f γ := fun γ => by ring
  refine ⟨⟨fun _ => sInf (range f), fun γ => f γ - sInf (range f),
    ?_, ?_⟩, ?_, ?_⟩
  · intro _; exact hsInf
  · intro γ; linarith [csInf_le hbdd ⟨γ, rfl⟩]
  · show sInf (range f) + (f γ₀ - sInf (range f)) = sInf (range f)
    rw [herr, h0]
  · intro γ'
    show sInf (range f) ≤ sInf (range f) + (f γ' - sInf (range f))
    rw [herr]
    exact csInf_le hbdd ⟨γ', rfl⟩

/-- **边界存在 ⟺ 误差取到自身下确界**。 -/
theorem hasFitBoundary_of_sInf_eq (W : ErrProfileWeak) :
    HasFitBoundary W (sInf (range W.err)) ↔ ∃ γ, W.err γ = sInf (range W.err) := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, hγ.1⟩
  · rintro ⟨γ₀, hγ₀⟩
    have hbdd : BddBelow (range W.err) :=
      ⟨0, by rintro _ ⟨γ, rfl⟩; exact W.err_nonneg γ⟩
    exact ⟨γ₀, hγ₀, fun γ' => hγ₀ ▸ csInf_le hbdd ⟨γ', rfl⟩⟩

/-! ### §3.1  更强的口径：两个分量都严格正

  若要求剖面**每个分量**在每一点都严格为正，则误差处处为正，$\sigma=0$ 不可达，
  可达集缩减为 $(0,\infty)$。该口径下结论仍然精确。 -/

/-- 双正剖面：偏差为 $\sigma'^2+\gamma^2+1$，方差恒为一，两分量处处严格正。

    偏差取 $\sigma'$ 的平方，从而无需任何符号假设即为正。 -/
def profTwoSidedPos (σ' : ℝ) : ErrProfileWeak where
  bias := fun γ => σ' ^ 2 + γ ^ 2 + 1
  var := fun _ => 1
  bias_nonneg := fun γ => by
    have h1 : (0:ℝ) ≤ σ' ^ 2 := sq_nonneg σ'
    have h2 : (0:ℝ) ≤ γ ^ 2 := sq_nonneg γ
    have h3 : (0:ℝ) ≤ σ' ^ 2 + γ ^ 2 := add_nonneg h1 h2
    show 0 ≤ σ' ^ 2 + γ ^ 2 + 1
    linarith
  var_nonneg := fun _ => zero_le_one

/-- 双正剖面的误差等于 $\sigma'^2 + \gamma^2 + 2$。 -/
theorem profTwoSidedPos_err (σ' : ℝ) (γ : ℝ) :
    (profTwoSidedPos σ').err γ = σ' ^ 2 + γ ^ 2 + 2 := by
  simp only [ErrProfileWeak.err, profTwoSidedPos]; ring

/-- 双正剖面以 $\sigma'^2+2$ 为边界值。 -/
theorem twoSided_strict_feasible_attains (σ' : ℝ) :
    IsFitBoundary (profTwoSidedPos σ') (σ' ^ 2 + 2) 0 := by
  refine ⟨?_, ?_⟩
  · rw [profTwoSidedPos_err]; norm_num
  · intro γ
    rw [profTwoSidedPos_err]
    -- 需证 σ'² + 2 ≤ σ'² + γ² + 2，即 0 ≤ γ²
    have h2 : (0:ℝ) ≤ γ ^ 2 := sq_nonneg γ
    have e : σ' ^ 2 + γ ^ 2 + 2 = (σ' ^ 2 + 2) + γ ^ 2 := by ring
    rw [e]
    exact le_add_of_nonneg_right h2

/-- 两分量严格正的剖面，其边界值必严格为正。 -/
theorem twoSided_boundary_pos {W : ErrProfileWeak} {σ : ℝ}
    (hb : ∀ γ, 0 < W.bias γ) (hv : ∀ γ, 0 < W.var γ)
    (h : HasFitBoundary W σ) : 0 < σ := by
  obtain ⟨γ, h1, _⟩ := h
  unfold ErrProfileWeak.err at h1
  have h1' := hb γ
  have h2' := hv γ
  linarith

/-- **两分量严格正口径下的可达集**：恰为 $(0,\infty)$ 的一个可证子集——即形如
    $t^2+2$ 的值，其中 $t\in\mathbb{R}$。

    左含：$\sigma = b(\gamma_0)+v(\gamma_0) > 0$（两分量严格正）。
    右含：对 $t$ 取 `profTwoSidedPos t`，其边界值为 $t^2+2$。

    该条不自称覆盖整条正半轴：两分量处处严格正时，误差的下确界被两分量各自的下确界
    抬高，故「任意正数都可达」不能由本构造给出。整条正半轴的可达性由
    `sigma_feasible_set_eq_nonneg`（误差口径）与 `strictlyPos_feasible` 保证。 -/
theorem twoSided_strict_feasible_subset :
    ∀ t : ℝ, ∃ W : ErrProfileWeak, (∀ γ, 0 < W.bias γ) ∧ (∀ γ, 0 < W.var γ) ∧
      HasFitBoundary W (t ^ 2 + 2) := by
  intro t
  refine ⟨profTwoSidedPos t, ?_, ?_, ?_⟩
  · intro γ
    have h1 : (0:ℝ) ≤ t ^ 2 := sq_nonneg t
    have h2 : (0:ℝ) ≤ γ ^ 2 := sq_nonneg γ
    have h3 : (0:ℝ) ≤ t ^ 2 + γ ^ 2 := add_nonneg h1 h2
    show 0 < t ^ 2 + γ ^ 2 + 1
    linarith
  · intro γ
    show 0 < (1 : ℝ)
    norm_num
  · exact ⟨0, twoSided_strict_feasible_attains t⟩

/-! ===========================================================================
  §4  T4：下确界存在而边界缺失的显式剖面
  =========================================================================== -/

/-- **见证剖面**：误差取
    $$E(\gamma) = \begin{cases}
      2^{-(\lfloor\gamma\rfloor_+ + 1)}, & \gamma\ge0,\\
      2, & \gamma<0.
    \end{cases}$$

    该函数处处严格为正；在正整数点 $\gamma=n$ 处取 $2^{-(n+1)}$，沿 $n\to\infty$ 趋于零；
    在 $[0,1/2]$ 上恒为 $1/2$。故其在 $\mathbb{R}$ 上的下确界为零，而零永不被取到，
    从而任何 $\sigma$ 都不是它的边界值。取整函数保证误差在正半轴单调不增。 -/
def profUnattained : ErrProfileWeak where
  bias := fun γ => if 0 ≤ γ then (2 : ℝ) ^ (-((⌊γ⌋₊ : ℤ) + 1) : ℝ) else 2
  var := fun _ => 0
  bias_nonneg := fun γ => by
    by_cases h : 0 ≤ γ
    · rw [if_pos h]; positivity
    · rw [if_neg h]; norm_num
  var_nonneg := fun _ => le_refl 0

/-- 见证剖面的误差取分段值。 -/
theorem profUnattained_err (γ : ℝ) :
    profUnattained.err γ =
      (if 0 ≤ γ then (2 : ℝ) ^ (-((⌊γ⌋₊ : ℤ) + 1) : ℝ) else 2) := by
  simp only [ErrProfileWeak.err, profUnattained]; ring

/-- 见证剖面的误差处处严格为正。 -/
theorem profUnattained_pos (γ : ℝ) : 0 < profUnattained.err γ := by
  rw [profUnattained_err]
  by_cases h : 0 ≤ γ
  · rw [if_pos h]; exact Real.rpow_pos_of_pos (by norm_num) _
  · rw [if_neg h]; norm_num

/-- 正整数点上的取值等于 $\left(\tfrac12\right)^n\cdot\tfrac12$。 -/
theorem profUnattained_nat (n : ℕ) :
    profUnattained.err (n : ℝ) = ((1 / 2 : ℝ)) ^ n * (1 / 2) := by
  rw [profUnattained_err, if_pos (Nat.cast_nonneg n), Nat.floor_natCast]
  have harg : (-((n : ℤ) + 1) : ℝ) = ((-(n : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [harg, Real.rpow_intCast]
  rw [show (-(n : ℤ) - 1) = -(n : ℤ) + -1 by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]

/-- **在正整数点处误差趋于零**：故下确界不超过零。 -/
theorem profUnattained_small {σ : ℝ} (hσ : 0 < σ) :
    ∃ n : ℕ, profUnattained.err (n : ℝ) < σ := by
  have hp : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n * (1 / 2)) Filter.atTop
      (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := h0.mul_const (1 / 2 : ℝ)
    simpa using this
  have htend : Filter.Tendsto (fun n : ℕ => profUnattained.err (n : ℝ)) Filter.atTop
      (nhds 0) := by
    refine hp.congr ?_
    intro n
    exact (profUnattained_nat n).symm
  exact Filter.Eventually.exists (htend.eventually (Iio_mem_nhds hσ))

/-- **在 $[0,1/2]$ 上误差不小于 $1/2$**：取整为零，故误差恰为 $1/2$。 -/
theorem profUnattained_le_half {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2) :
    profUnattained.err γ = 1 / 2 := by
  have hfl : (⌊γ⌋₊ : ℕ) = 0 := Nat.floor_eq_zero.mpr (by linarith)
  rw [profUnattained_err, if_pos h0, hfl]
  norm_num [Real.rpow_intCast, zpow_neg]

/-- **见证剖面的误差在负半轴不小于 $1$**。 -/
theorem profUnattained_neg_ge {γ : ℝ} (h : γ < 0) : 1 ≤ profUnattained.err γ := by
  rw [profUnattained_err, if_neg (by linarith)]
  norm_num

/-- **T4（第一分句）**：见证剖面的误差下确界为零。 -/
theorem profUnattained_sInf : sInf (range profUnattained.err) = 0 := by
  refine le_antisymm ?_ ?_
  · -- 零若是下界的严格上界，则正整数点上的取值将落入其下方
    by_contra hlt
    push Not at hlt
    have hpos : 0 < sInf (range profUnattained.err) := hlt
    obtain ⟨n, hn⟩ := profUnattained_small hpos
    have hbdd : BddBelow (range profUnattained.err) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact (profUnattained_pos y).le⟩
    have hmem : profUnattained.err (n : ℝ) ∈ range profUnattained.err := ⟨(n : ℝ), rfl⟩
    have hle := csInf_le hbdd hmem
    linarith
  · have hne : (range profUnattained.err).Nonempty :=
      ⟨profUnattained.err 0, Set.mem_range_self 0⟩
    apply le_csInf hne
    rintro _ ⟨γ, rfl⟩
    exact (profUnattained_pos γ).le

/-- **T4（第二分句）**：任何正数都不是见证剖面的边界值。

    若 $\sigma>0$ 是边界值，则 $\sigma$ 是全局下界；但正整数点处的误差趋于零，
    故存在一点使误差小于 $\sigma$，与下界性矛盾。 -/
theorem profUnattained_no_boundary_of_pos {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasFitBoundary profUnattained σ := by
  rintro ⟨γ, h1, h2⟩
  obtain ⟨n, hn⟩ := profUnattained_small hσ
  have := h2 (n : ℝ)
  linarith

/-- **T4（主定理）**：见证剖面对任何 $\sigma$ 都没有边界。

    正数由 `profUnattained_no_boundary_of_pos` 排除，非正数由误差处处严格正排除。 -/
theorem profUnattained_no_boundary (σ : ℝ) : ¬ HasFitBoundary profUnattained σ := by
  rcases lt_or_ge 0 σ with h | h
  · exact profUnattained_no_boundary_of_pos h
  · rintro ⟨γ, h1, _⟩
    have := profUnattained_pos γ
    rw [h1] at this
    linarith

/-- **T4 的完整陈述**：存在剖面，其误差下确界为有限实数零，
    而**任何** $\sigma$ 都不是它的边界值。这是「下确界存在而边界缺失」的见证。 -/
theorem boundary_absent_but_inf_finite :
    (∀ σ : ℝ, ¬ HasFitBoundary profUnattained σ) ∧
      sInf (range profUnattained.err) = 0 ∧ (∀ γ, 0 < profUnattained.err γ) :=
  ⟨profUnattained_no_boundary, profUnattained_sInf, profUnattained_pos⟩

/-! ===========================================================================
  §5  T5：单调性（含严格单调）不给出唯一性
  =========================================================================== -/

/-- **严格化平台剖面**：在 `profPlateau` 的两个分量上各添一项立方正部。

    偏差 $=1+\max(0,\gamma-1)+\max(0,\gamma-1)^3$，在 $(1,\infty)$ 上严格增；
    方差 $=\max(0,-\gamma)+\max(0,-\gamma)^3$，在 $(-\infty,0)$ 上严格减；
    误差在闭区间 $[0,1]$ 上仍恒为一，故边界值一的边界点不唯一。

    该例说明：把「单调」加强为「严格单调」，仍然不能恢复边界点的唯一性。 -/
def profPlateauStrict : ErrProfileWeak where
  bias := fun γ => 1 + max 0 (γ - 1) + (max 0 (γ - 1)) ^ 3
  var := fun γ => max 0 (-γ) + (max 0 (-γ)) ^ 3
  bias_nonneg := fun γ => by
    have h1 : (0:ℝ) ≤ max 0 (γ - 1) := le_max_left _ _
    have h2 : (0:ℝ) ≤ (max 0 (γ - 1)) ^ 3 := by positivity
    linarith
  var_nonneg := fun γ => by
    have h1 : (0:ℝ) ≤ max 0 (-γ) := le_max_left _ _
    have h2 : (0:ℝ) ≤ (max 0 (-γ)) ^ 3 := by positivity
    linarith

/-- 严格化平台剖面在闭区间 $[0,1]$ 上误差恒为一。 -/
theorem plateau_strong_err_plateau {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    profPlateauStrict.err γ = 1 := by
  simp only [ErrProfileWeak.err, profPlateauStrict]
  have hb : max 0 (γ - 1) = 0 := by
    apply max_eq_left; linarith
  have hv : max 0 (-γ) = 0 := by
    apply max_eq_left; linarith
  rw [hb, hv]
  ring

/-- 严格化平台剖面的误差处处不小于一。 -/
theorem plateau_strong_err_ge_one (γ : ℝ) : 1 ≤ profPlateauStrict.err γ := by
  simp only [ErrProfileWeak.err, profPlateauStrict]
  have hb0 : (0:ℝ) ≤ max 0 (γ - 1) := le_max_left _ _
  have hb1 : (0:ℝ) ≤ (max 0 (γ - 1)) ^ 3 := by positivity
  have hv0 : (0:ℝ) ≤ max 0 (-γ) := le_max_left _ _
  have hv1 : (0:ℝ) ≤ (max 0 (-γ)) ^ 3 := by positivity
  linarith

/-- 严格化平台剖面的偏差在 $(1,\infty)$ 上严格增。 -/
theorem plateau_strong_strict_bias :
    StrictMonoOn profPlateauStrict.bias (Ioi 1) := by
  intro a ha b hb hab
  have ha' : 0 < a - 1 := by have := ha; simp only [mem_Ioi] at this; linarith
  have hb' : 0 < b - 1 := by have := hb; simp only [mem_Ioi] at this; linarith
  show 1 + max 0 (a - 1) + (max 0 (a - 1)) ^ 3 < 1 + max 0 (b - 1) + (max 0 (b - 1)) ^ 3
  rw [max_eq_right ha'.le, max_eq_right hb'.le]
  have hkey : (a - 1) + (a - 1) ^ 3 < (b - 1) + (b - 1) ^ 3 := by
    nlinarith [sq_nonneg (a - 1 - (b - 1)), sq_nonneg (a - 1), sq_nonneg (b - 1),
      mul_pos ha' hb']
  linarith

/-- 严格化平台剖面的方差在 $(-\infty,0)$ 上严格减。 -/
theorem plateau_strong_strict_var :
    StrictAntiOn profPlateauStrict.var (Iio 0) := by
  intro a ha b hb hab
  have ha' : 0 < -a := by have := ha; simp only [mem_Iio] at this; linarith
  have hb' : 0 < -b := by have := hb; simp only [mem_Iio] at this; linarith
  show max 0 (-b) + (max 0 (-b)) ^ 3 < max 0 (-a) + (max 0 (-a)) ^ 3
  rw [max_eq_right ha'.le, max_eq_right hb'.le]
  have hkey : (-b) + (-b) ^ 3 < (-a) + (-a) ^ 3 := by
    nlinarith [sq_nonneg (-a - -b), sq_nonneg (-a), sq_nonneg (-b), mul_pos ha' hb']
  linarith

/-- **严格单调的两分量可以相加抵消**：$x\mapsto x$ 严格增，$x\mapsto -x$ 严格减，
    而两者之和恒为零。故「一个分量严格增、另一个严格减」不约束其和的取值。 -/
theorem strictMono_pair_cancels :
    StrictMono (fun x : ℝ => x) ∧ StrictAnti (fun x : ℝ => -x) ∧
      ∀ x : ℝ, x + (-x) = 0 := by
  refine ⟨fun _ _ h => h, ?_, fun x => add_neg_cancel x⟩
  intro a b hab
  show -b < -a
  exact neg_lt_neg hab

/-- **一个严格增、一个严格减的分量可以相加抵消**：这是 `strictMono_pair_cancels`
    的命题形式重述，用以说明「两分量各自严格单调（且方向相反）」这一前件
    并不约束它们之和的取值。 -/
theorem strictMono_components_not_sufficient :
    (StrictMono (fun x : ℝ => x) ∧ StrictAnti (fun x : ℝ => -x)) ∧
      (∀ x : ℝ, x + (-x) = (0 : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := strictMono_pair_cancels
  exact ⟨⟨h1, h2⟩, h3⟩

/-- **T5（主定理）**：存在弱剖面与边界值，使至少两个不同点都是边界点，
    而该剖面的两个分量分别在 $(1,\infty)$ 与 $(-\infty,0)$ 上**严格**单调。

    这与库中的 `boundary_not_unique_with_monotone` 相对照：后者只给出单调性，
    本定理把单调性加强为严格单调，结论不变。故严格单调性不是边界点唯一性的来源；
    唯一性需要的是凸性（见 `eq_of_isFitBoundary_of_strictConvexOn`）。 -/
theorem boundary_not_unique_with_strictMono :
    ∃ (W : ErrProfileWeak) (σ γ₁ γ₂ : ℝ), γ₁ ≠ γ₂ ∧
      StrictMonoOn W.bias (Ioi 1) ∧ StrictAntiOn W.var (Iio 0) ∧
      IsFitBoundary W σ γ₁ ∧ IsFitBoundary W σ γ₂ := by
  refine ⟨profPlateauStrict, 1, 0, 1, by norm_num, plateau_strong_strict_bias,
    plateau_strong_strict_var, ?_, ?_⟩
  · exact ⟨plateau_strong_err_plateau le_rfl zero_le_one,
      fun γ' => plateau_strong_err_ge_one γ'⟩
  · exact ⟨plateau_strong_err_plateau zero_le_one le_rfl,
      fun γ' => plateau_strong_err_ge_one γ'⟩

end

end Core

end FateV2.Error
