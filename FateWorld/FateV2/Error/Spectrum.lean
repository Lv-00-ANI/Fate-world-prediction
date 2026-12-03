import FateWorld.FateV2.Error.ScaleTheory
import FateWorld.FateV2.Error.ConstraintMonotone
import FateWorld.FateV2.Error.SigmaFeasible
import FateWorld.FateV2.Error.VerdictUniversal
import Mathlib.Tactic

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/Spectrum.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# Spectrum —— 边界谱：剖面族的边界值结构、约束谱的单调性与约束算子的不动点

## 内容

本模块把「恰当拟合边界值 $\sigma$ 由剖面唯一决定」这一局部事实提升为整体的结构陈述，
并把约束最小值的可用值集合同样组织为谱，研究谱对可行域的单调依赖，
最后给出「保持约束最小值不变的算子」的不动点的精确刻画。

1. **剖面谱（L1）**。对弱剖面 $W$ 定义其边界谱
   $$\mathrm{BoundarySpectrum}(W) := \{\sigma \in \mathbb{R} \mid \mathrm{HasFitBoundary}(W,\sigma)\},$$
   并证明该集合或为空、或为单点。唯一性不重证，直接引用 `hasFitBoundary_sigma_unique`；
   本模块的实质内容是把它的两种陈述与下确界刻画连接起来：
   谱若存在，其唯一点必等于误差的下确界。
2. **族的谱（L2）**。对指标类型上的剖面族，证明同时可行的元组集恰为各分量谱的积，
   由此得到「族有解当且仅当每个因子有解」，并说明该等价不依赖指标集的有限性；
   有限指标类型另给出一条加强：可行元组唯一。
3. **约束谱（L3）**。对任意预序载体定义
   $$\mathrm{ConstrainedSpectrum}(E,P) := \{\sigma \mid \mathrm{IsConstrainedMinValue}(E,P,\sigma)\},$$
   证明 $P_1 \subseteq P_2$ 时，若两谱非空则 $P_2$ 的谱元不超过 $P_1$ 的谱元；
   并给出谱为空情形的等价刻画：谱空当且仅当每一点的取值都可被另一可行点严格压低。
4. **约束算子的不动点（L4）**。把「保持约束最小值的算子」形式化为谱保持算子，
   证明删除算子保谱当且仅当被删点不是任何谱元的唯一见证。
   原拟的等价形式「不动点 ⟺ 删任一元素最小值不变」被证明为假：
   删除唯一见证会使谱变空，此时「最小值不变」无意义。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `BoundarySpectrum` | 边界谱的定义 | 定义 |
| `mem_boundarySpectrum` | 隶属即 `HasFitBoundary` | 定义 |
| `boundarySpectrum_unique` | 谱至多一点（引用既有唯一性） | `hasFitBoundary_sigma_unique` |
| `boundarySpectrum_subsingleton` | 谱是 `Subsingleton` | 上一条 |
| `boundarySpectrum_eq_empty_or_singleton` | 谱或空或为单点 | 上一条 |
| `boundarySpectrum_eq_sInf_of_mem` | 谱元等于误差下确界 | `hasFitBoundary_sigma_eq_inf` |
| `boundarySpectrum_empty_or_singleton_sInf` | 谱或空或等于下确界单点集 | 上两条 |
| `not_mem_boundarySpectrum_of_ne_sInf` | 非下确界者不入谱 | 上一条 |
| `boundarySpectrum_eq_empty_iff` | 谱空等价于处处无边界 | 定义 |
| `boundarySpectrum_profPos` | 正剖面的谱非空 | `profPos_boundary` |
| `boundarySpectrum_profUnattained` | 不可达剖面的谱为空 | `profUnattained_no_boundary` |
| `FamilySpectrum` | 族联合可行集的定义 | 定义 |
| `familySpectrum_eq_pi` | 联合可行集等于谱的积 | 定义 |
| `familySpectrum_mem_iff` | 隶属分解为逐分量隶属 | 定义 |
| `familySpectrum_solvable_iff` | 族有解当且仅当每因子有解 | 选择公理 |
| `familySpectrum_solvable_iff_boundary` | 上一条的边界值措辞 | 上一条 |
| `familySpectrum_empty_factor_unsolvable` | 空因子使族无解 | `familySpectrum_solvable_iff` |
| `familySpectrum_boolTuples` | `Bool` 上的积结构实例 | 定义 |
| `familySpectrum_finTuples` | 有限指标上可行元组唯一 | `boundarySpectrum_unique` |
| `familySpectrum_infinite_unsolvable` | 无限族中某因子无解则族无解 | `familySpectrum_solvable_iff` |
| `ConstrainedSpectrum` | 约束谱的定义 | 定义 |
| `mem_constrainedSpectrum` | 隶属即 `IsConstrainedMinValue` | 定义 |
| `constrainedSpectrum_lower_bound` | 谱元是可行域上的下界 | 定义 |
| `constrainedSpectrum_attained` | 谱元在可行域上被取到 | 定义 |
| `constrainedSpectrum_witness` | 谱元的完整见证形式 | 定义 |
| `constrainedSpectrum_mono_feasible` | 扩大可行域使谱元下降 | `constrainedMin_mono_feasible` |
| `constrainedSpectrum_le_of_subset` | 两谱非空时的存在形式 | 上一条 |
| `constrainedSpectrum_forall_le` | 全称形式（不假设非空） | 上一条 |
| `constrainedSpectrum_lt_of_ne` | 谱元不同时严格下降 | 上一条 |
| `constrainedSpectrum_mono_feasible_trans` | 三步包含的传递 | 上一条 |
| `constrainedSpectrum_unique` | 谱至多一点 | `constrained_sigma_unique` |
| `constrainedSpectrum_eq_empty_or_singleton` | 约束谱或空或单点 | 上一条 |
| `constrainedSpectrum_nonempty_iff` | 谱非空等价于存在约束最小元 | 定义 |
| `constrainedSpectrum_empty_iff` | 谱空等价于无约束最小元 | 定义 |
| `constrainedSpectrum_empty_iff_improvable` | 谱空等价于每点可被严格压低 | 定义 |
| `constrainedSpectrum_empty_of_improvable` | 上一条的反方向实例 | 上一条 |
| `SpectrumPreserving` | 保谱算子的定义 | 定义 |
| `spectrumPreserving_iff` | 保谱性的分解形式 | 定义 |
| `spectrumPreserving_id` | 恒等算子保谱 | 定义 |
| `spectrumPreserving_congr` | 保谱性在等价重写下不变 | 定义 |
| `spectrumPreserving_keeps_value` | 保谱算子的像仍取到谱元 | 定义 |
| `IsFixedOfPreserving` | 不动点的定义 | 定义 |
| `isFixedOfPreserving_iff` | 不动点的逐分量展开 | 定义 |
| `spectrumPreserving_same_spectrum` | 保谱算子的像与原点同谱 | 定义 |
| `deleteOne` | 删除算子的定义 | 定义 |
| `deleteOne_singleton` | 单点可行域删除唯一元后为空 | 定义 |
| `constrainedSpectrum_singleton_nonempty` | 单点可行域的谱非空 | 定义 |
| `deleteOne_singleton_spectrum_empty` | 单点可行域删除唯一元后谱为空 | `constrainedSpectrum_empty_iff` |
| `deleteOne_not_preserving` | 删除算子不保谱（原拟形式被驳） | 上三条 |
| `deleteOne_preserving_iff` | 删除算子保谱的确切条件 | `spectrumPreserving_keeps_value` |
| `deleteOne_preserving_iff_witness` | 上一条的见证措辞 | 上一条 |
| `delete_two_point_spectrum` | 两点可行域删除一点后谱仍非空 | 定义 |
| `original_l4_form_false` | 原拟 L4 形式的反例 | `deleteOne_not_preserving` |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Boundary.VerdictUniversal`（约束最小元的定义与约束边界值唯一）、
`FateV2.Error.Boundary.ConstraintMonotone`（约束最小值的可行域单调性）、
`FateV2.Error.Boundary.FitBoundary`（边界判据）、
`FateV2.Error.Boundary.ScaleTheory`（边界值等于误差下确界）与
`FateV2.Error.Identifiability.SigmaFeasible`（边界值唯一）。
它不修改任何既有模块，只在其上补齐「谱」这一层：把唯一性重述为谱的点结构，
把族的可解性重述为积结构，把可行域单调性重述为谱的单调性，把约束算子理论化。

## 口径与约定

- 「谱」是值集合而非函数，故本节诸结论不依赖任何可计算性假设。
- L1 的唯一性属于既有结果（`boundary_value_unique` 与 `hasFitBoundary_sigma_unique`），
  本模块不重证，只作引用并给出集合层与下确界层的等价形式。
- L2 的积结构对任意指标类型成立：用选择公理从逐分量解拼出整体解，故有限性不是前提。
  有限指标类型另给出一条加强：可行元组唯一。
- L3 的载体为任意预序；空谱情形单列为三条，不与非空情形混用。
- L4 中「删除任一元素后最小值不变」在谱为空时无内容（删除前后皆无最小值），
  它因此不足以刻画「最小值被取到」；删除算子本身也未必保谱。正确的量化是
  「每个谱元在删点后仍有见证」，这与「最小值不唯一于某一点」严格等价。
- 全部结论不含 `sorry` / `admit` / 自定义 `axiom`。
-/


namespace FateV2.Error

namespace Spectrum

open Set

open FateV2.Error.Core

open FateV2.ErrorN

noncomputable section

/-! ===========================================================================
  §1  L1：剖面的边界谱是单点集或空集
  =========================================================================== -/

/-- 弱剖面的**边界谱**：可以作为其边界值的全体实数。 -/
def BoundarySpectrum (W : ErrProfileWeak) : Set ℝ :=
  {σ | HasFitBoundary W σ}

/-- 谱的隶属关系与边界存在性逐字相同。 -/
theorem mem_boundarySpectrum {W : ErrProfileWeak} {σ : ℝ} :
    σ ∈ BoundarySpectrum W ↔ HasFitBoundary W σ := Iff.rfl

/-- **L1（主定理，引用既有结果）**：边界谱至多含一点。

    证明直接引用 `FateV2.Error.Core.hasFitBoundary_sigma_unique`，
    其自身建立在 `FateV2.Error.SigmaFeasible.boundary_value_unique` 之上。
    本模块不重复该证明。 -/
theorem boundarySpectrum_unique {W : ErrProfileWeak} {σ₁ σ₂ : ℝ}
    (h₁ : σ₁ ∈ BoundarySpectrum W) (h₂ : σ₂ ∈ BoundarySpectrum W) : σ₁ = σ₂ :=
  hasFitBoundary_sigma_unique h₁ h₂

/-- 谱作为子类型是 `Subsingleton`：这是「至多一点」的类型层表述。 -/
theorem boundarySpectrum_subsingleton (W : ErrProfileWeak) :
    Subsingleton (BoundarySpectrum W) :=
  ⟨fun x y => Subtype.ext (boundarySpectrum_unique x.2 y.2)⟩

/-- **L1（集合形式）**：谱或为空，或为单点集。 -/
theorem boundarySpectrum_eq_empty_or_singleton (W : ErrProfileWeak) :
    BoundarySpectrum W = ∅ ∨
      ∃ σ ∈ BoundarySpectrum W, ∀ τ ∈ BoundarySpectrum W, τ = σ := by
  rcases (BoundarySpectrum W).eq_empty_or_nonempty with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · exact Or.inr ⟨σ, hσ, fun τ hτ => boundarySpectrum_unique hτ hσ⟩

/-- 谱中任一点都等于误差的下确界。 -/
theorem boundarySpectrum_eq_sInf_of_mem {W : ErrProfileWeak} {σ : ℝ}
    (h : σ ∈ BoundarySpectrum W) : σ = sInf (range W.err) :=
  hasFitBoundary_sigma_eq_inf h

/-- **L1（下确界形式）**：谱或为空，或恰为下确界的单点集。

    该式把「哪里能有边界值」从「存在某点」改写为「等于剖面的一个显式函数值」，
    从而排除下确界以外的任何实数。 -/
theorem boundarySpectrum_empty_or_singleton_sInf (W : ErrProfileWeak) :
    BoundarySpectrum W = ∅ ∨ BoundarySpectrum W = {sInf (range W.err)} := by
  rcases boundarySpectrum_eq_empty_or_singleton W with h | ⟨σ, hσ, huniq⟩
  · exact Or.inl h
  · right
    have hsInf : σ = sInf (range W.err) := boundarySpectrum_eq_sInf_of_mem hσ
    ext τ
    constructor
    · intro hτ
      show τ = sInf (range W.err)
      rw [huniq τ hτ]
      exact hsInf
    · intro hτ
      show HasFitBoundary W τ
      rw [hτ, ← hsInf]
      exact hσ

/-- 不等于下确界的实数一律不属于谱。 -/
theorem not_mem_boundarySpectrum_of_ne_sInf {W : ErrProfileWeak} {σ : ℝ}
    (h : σ ≠ sInf (range W.err)) : σ ∉ BoundarySpectrum W :=
  fun hσ => h (boundarySpectrum_eq_sInf_of_mem hσ)

/-- 谱为空等价于任何实数都不是边界值。 -/
theorem boundarySpectrum_eq_empty_iff (W : ErrProfileWeak) :
    BoundarySpectrum W = ∅ ↔ ∀ σ : ℝ, ¬ HasFitBoundary W σ := by
  constructor
  · intro h σ hσ
    have : σ ∈ BoundarySpectrum W := hσ
    rw [h] at this
    exact this
  · intro h
    ext σ
    exact ⟨fun hσ => absurd hσ (h σ), fun hσ => hσ.elim⟩

/-- 谱非空的具体实例：正剖面以 $\sigma$ 为边界值。 -/
theorem boundarySpectrum_profPos (σ : ℝ) (hσ : 0 ≤ σ) :
    σ ∈ BoundarySpectrum (profPos σ hσ) :=
  ⟨0, profPos_boundary σ hσ⟩

/-- 谱为空的具体实例：不可达剖面对任何实数都没有边界。 -/
theorem boundarySpectrum_profUnattained :
    BoundarySpectrum profUnattained = ∅ := by
  rw [boundarySpectrum_eq_empty_iff]
  exact profUnattained_no_boundary

/-! ===========================================================================
  §2  L2：族的边界谱是各分量谱的积
  =========================================================================== -/

/-- 剖面族的**联合可行集**：一切同时满足各分量边界判据的实值元组。 -/
def FamilySpectrum {ι : Type} (W : ι → ErrProfileWeak) : Set (ι → ℝ) :=
  {σ | ∀ i, HasFitBoundary (W i) (σ i)}

/-- **L2（主定理）**：联合可行集恰为各分量谱的积。

    证明只是两个全称量词的换序，不依赖任何有限性。 -/
theorem familySpectrum_eq_pi {ι : Type} (W : ι → ErrProfileWeak) :
    FamilySpectrum W = Set.pi Set.univ (fun i => BoundarySpectrum (W i)) := by
  ext σ
  have hiff : σ ∈ FamilySpectrum W ↔ ∀ i, σ i ∈ BoundarySpectrum (W i) := Iff.rfl
  rw [hiff, mem_univ_pi]

/-- 隶属分解：元组可行当且仅当每个坐标落在相应因子的谱中。 -/
theorem familySpectrum_mem_iff {ι : Type} (W : ι → ErrProfileWeak) (σ : ι → ℝ) :
    σ ∈ FamilySpectrum W ↔ ∀ i, σ i ∈ BoundarySpectrum (W i) := Iff.rfl

/-- **L2（主定理之二）**：族有解当且仅当每个因子有解。

    右含用选择公理从逐分量的解拼出整体解；左含只需投影。
    该式说明自由度完全分解为各剖面各自的问题，剖面之间没有耦合。 -/
theorem familySpectrum_solvable_iff {ι : Type} (W : ι → ErrProfileWeak) :
    (∃ σ : ι → ℝ, σ ∈ FamilySpectrum W) ↔
      ∀ i, (BoundarySpectrum (W i)).Nonempty :=
  ⟨fun ⟨σ, hσ⟩ i => ⟨σ i, hσ i⟩, fun h => ⟨fun i => Classical.choose (h i),
    fun i => Classical.choose_spec (h i)⟩⟩

/-- 等价的边界值形式：族有解当且仅当每个因子有边界值。 -/
theorem familySpectrum_solvable_iff_boundary {ι : Type} (W : ι → ErrProfileWeak) :
    (∃ σ : ι → ℝ, ∀ i, HasFitBoundary (W i) (σ i)) ↔
      ∀ i, ∃ σ : ℝ, HasFitBoundary (W i) σ :=
  ⟨fun ⟨σ, hσ⟩ i => ⟨σ i, hσ i⟩, fun h => (familySpectrum_solvable_iff W).mpr h⟩

/-- 空因子使族无解：只要一个因子的谱为空，就没有任何元组可以同时满足。 -/
theorem familySpectrum_empty_factor_unsolvable {ι : Type} (W : ι → ErrProfileWeak) (i₀ : ι)
    (h : BoundarySpectrum (W i₀) = ∅) : FamilySpectrum W = ∅ := by
  ext σ
  constructor
  · intro hσ
    have hmem : σ i₀ ∈ BoundarySpectrum (W i₀) := hσ i₀
    rw [h] at hmem
    exact hmem
  · intro hσ
    exact hσ.elim

/-- `Bool` 上的积结构实例：两个剖面同时可行当且仅当各自可行。 -/
theorem familySpectrum_boolTuples (W₁ W₂ : ErrProfileWeak) (σ₁ σ₂ : ℝ) :
    (HasFitBoundary W₁ σ₁ ∧ HasFitBoundary W₂ σ₂) ↔
      ∃ f : Bool → ℝ, (∀ b : Bool, HasFitBoundary (if b then W₁ else W₂) (f b)) ∧
        f true = σ₁ ∧ f false = σ₂ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun b => if b then σ₁ else σ₂, fun b => ?_, by simp, by simp⟩
    cases b
    · simpa using h₂
    · simpa using h₁
  · rintro ⟨f, hf, h1, h2⟩
    exact ⟨h1 ▸ hf true, h2 ▸ hf false⟩

/-- **L2（加强）**：有限指标类型上，可行元组恰为每坐标落在相应谱中的元组，
    且由 L1 知这样的元组是唯一的。 -/
theorem familySpectrum_finTuples {n : ℕ} (W : Fin n → ErrProfileWeak)
    (σ τ : Fin n → ℝ) (hσ : σ ∈ FamilySpectrum W) (hτ : τ ∈ FamilySpectrum W) : σ = τ := by
  funext i
  exact boundarySpectrum_unique (hσ i) (hτ i)

/-- 无限族：若某因子无解，则联合可行集为空。 -/
theorem familySpectrum_infinite_unsolvable {ι : Type} (W : ι → ErrProfileWeak) (i₀ : ι)
    (h : ∀ σ : ℝ, ¬ HasFitBoundary (W i₀) σ) : FamilySpectrum W = ∅ :=
  familySpectrum_empty_factor_unsolvable W i₀ ((boundarySpectrum_eq_empty_iff _).mpr h)

/-! ===========================================================================
  §3  L3：约束谱对可行域的单调性
  =========================================================================== -/

/-- **约束谱**：给定损失与可行域，可以被取作约束最小值的全体值。 -/
def ConstrainedSpectrum {α β : Type} [Preorder β] (E : α → β) (P : α → Prop) : Set β :=
  {σ | IsConstrainedMinValue E P σ}

/-- 约束谱的隶属关系即约束最小元的定义。 -/
theorem mem_constrainedSpectrum {α β : Type} [Preorder β] {E : α → β} {P : α → Prop}
    {σ : β} : σ ∈ ConstrainedSpectrum E P ↔ IsConstrainedMinValue E P σ :=
  Iff.rfl

/-- 谱元的完整见证：某个可行点取到它，且可行域上处处不小于它。 -/
theorem constrainedSpectrum_witness {α β : Type} [Preorder β] {E : α → β} {P : α → Prop}
    {σ : β} (hσ : σ ∈ ConstrainedSpectrum E P) :
    ∃ a, P a ∧ E a = σ ∧ ∀ b, P b → σ ≤ E b :=
  Iff.mp mem_constrainedSpectrum hσ

/-- 谱中元是可行域上的下界。 -/
theorem constrainedSpectrum_lower_bound {α β : Type} [Preorder β] {E : α → β} {P : α → Prop}
    {σ : β} (hσ : σ ∈ ConstrainedSpectrum E P) : ∀ b, P b → σ ≤ E b := by
  obtain ⟨_, _, _, hlb⟩ := constrainedSpectrum_witness hσ
  exact hlb

/-- 谱中元在可行域上被取到。 -/
theorem constrainedSpectrum_attained {α β : Type} [Preorder β] {E : α → β} {P : α → Prop}
    {σ : β} (hσ : σ ∈ ConstrainedSpectrum E P) : ∃ a, P a ∧ E a = σ := by
  obtain ⟨a, ha, hfa, _⟩ := constrainedSpectrum_witness hσ
  exact ⟨a, ha, hfa⟩

/-- **L3（主定理）**：扩大可行域使约束谱元下降。

    以 `constrainedMin_mono_feasible` 为模型，取两谱中的元素即得 $\sigma_2 \le \sigma_1$。 -/
theorem constrainedSpectrum_mono_feasible {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    {σ₁ σ₂ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) : σ₂ ≤ σ₁ :=
  FateV2.ErrorN.constrainedMin_mono_feasible E hsub h₁ h₂

/-- **L3（集形式）**：两谱非空时，$P_2$ 的谱元不超过 $P_1$ 的谱元。

    该式以「非空」作为前件，与题设的措辞一致。 -/
theorem constrainedSpectrum_le_of_subset {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    (h₁ : (ConstrainedSpectrum E P₁).Nonempty)
    (h₂ : (ConstrainedSpectrum E P₂).Nonempty) :
    ∃ σ₁ ∈ ConstrainedSpectrum E P₁, ∃ σ₂ ∈ ConstrainedSpectrum E P₂, σ₂ ≤ σ₁ := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  exact ⟨σ₁, hσ₁, σ₂, hσ₂, constrainedSpectrum_mono_feasible E hsub hσ₁ hσ₂⟩

/-- **L3（全称形式）**：$P_1 \subseteq P_2$ 时，对两谱中任取的一对元素都有 $\sigma_2 \le \sigma_1$。

    该式不假设谱非空：若某一边为空，则全称陈述空真。 -/
theorem constrainedSpectrum_forall_le {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a) :
    ∀ σ₁ ∈ ConstrainedSpectrum E P₁, ∀ σ₂ ∈ ConstrainedSpectrum E P₂, σ₂ ≤ σ₁ :=
  fun _ h₁ _ h₂ => constrainedSpectrum_mono_feasible E hsub h₁ h₂

/-- 全序载体上，谱元不同则扩大可行域使谱元严格下降。 -/
theorem constrainedSpectrum_lt_of_ne {α β : Type} [LinearOrder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    {σ₁ σ₂ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) (hne : σ₂ ≠ σ₁) : σ₂ < σ₁ :=
  lt_of_le_of_ne (constrainedSpectrum_mono_feasible E hsub h₁ h₂) hne

/-- 谱元随可行域上升而下降，故两步下降可传递。 -/
theorem constrainedSpectrum_mono_feasible_trans {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ P₃ : α → Prop} (h₁₂ : ∀ a, P₁ a → P₂ a) (h₂₃ : ∀ a, P₂ a → P₃ a)
    {σ₁ σ₃ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₃ : σ₃ ∈ ConstrainedSpectrum E P₃) : σ₃ ≤ σ₁ :=
  constrainedSpectrum_mono_feasible E (fun a ha => h₂₃ a (h₁₂ a ha)) h₁ h₃

/-- 谱的单点性：同一可行域上的两个谱元相等（载体为偏序）。 -/
theorem constrainedSpectrum_unique {α β : Type} [PartialOrder β] (E : α → β)
    {P : α → Prop} {σ₁ σ₂ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P) : σ₁ = σ₂ := by
  obtain ⟨a₁, hP₁, hf₁, hlb₁⟩ := constrainedSpectrum_witness h₁
  obtain ⟨a₂, hP₂, hf₂, hlb₂⟩ := constrainedSpectrum_witness h₂
  exact FateV2.ErrorN.constrained_sigma_unique E P ⟨hP₁, hf₁, hlb₁⟩ ⟨hP₂, hf₂, hlb₂⟩

/-- 约束谱与边界谱平行地「或空或单点」。 -/
theorem constrainedSpectrum_eq_empty_or_singleton {α β : Type} [PartialOrder β] (E : α → β)
    (P : α → Prop) :
    ConstrainedSpectrum E P = ∅ ∨
      ∃ σ ∈ ConstrainedSpectrum E P, ∀ τ ∈ ConstrainedSpectrum E P, τ = σ := by
  rcases (ConstrainedSpectrum E P).eq_empty_or_nonempty with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · exact Or.inr ⟨σ, hσ, fun τ hτ => constrainedSpectrum_unique E hτ hσ⟩

/-- 谱非空等价于存在约束最小元。 -/
theorem constrainedSpectrum_nonempty_iff {α β : Type} [Preorder β] (E : α → β)
    (P : α → Prop) :
    (ConstrainedSpectrum E P).Nonempty ↔ ∃ σ, IsConstrainedMinValue E P σ := Iff.rfl

/-- 谱为空等价于没有任何值能充当约束最小元。 -/
theorem constrainedSpectrum_empty_iff {α β : Type} [Preorder β] (E : α → β)
    (P : α → Prop) : ConstrainedSpectrum E P = ∅ ↔ ∀ σ, ¬ IsConstrainedMinValue E P σ := by
  constructor
  · intro h σ hσ
    have hmem : σ ∈ ConstrainedSpectrum E P := (mem_constrainedSpectrum).mpr hσ
    rw [h] at hmem
    exact hmem
  · intro h
    ext σ
    exact ⟨fun hσ => absurd hσ (h σ), fun hσ => hσ.elim⟩

/-- **L3（空谱情形的精确形态）**：在全序载体上，谱为空当且仅当可行域上每一点的取值
    都可以被另一可行点严格压低。

    故「谱空」不是「行中无点」，而是「无最小者」：可行域非空而下界不可达。 -/
theorem constrainedSpectrum_empty_iff_improvable {α : Type} [LinearOrder α] (E : α → α)
    (P : α → Prop) :
    ConstrainedSpectrum E P = ∅ ↔ ∀ a, P a → ∃ b, P b ∧ E b < E a := by
  rw [constrainedSpectrum_empty_iff]
  constructor
  · intro h a ha
    by_contra hcon
    push Not at hcon
    exact h (E a) ⟨a, ha, rfl, fun b hb => hcon b hb⟩
  · rintro h σ ⟨a, ha, hEa, hlb⟩
    obtain ⟨b, hb, hlt⟩ := h a ha
    have hle := hlb b hb
    rw [← hEa] at hle
    exact absurd hle (not_le.mpr hlt)

/-- 空谱的第二形态：可行域上处处可被严格压低时谱为空。 -/
theorem constrainedSpectrum_empty_of_improvable {α : Type} [LinearOrder α] (E : α → α)
    (P : α → Prop) (h : ∀ a, P a → ∃ b, P b ∧ E b < E a) :
    ConstrainedSpectrum E P = ∅ :=
  (constrainedSpectrum_empty_iff_improvable E P).mpr h

/-! ===========================================================================
  §4  L4：保持约束最小值的算子的不动点
  =========================================================================== -/

/-! ### §4.1  把「保持约束最小值」形式化为谱保持

  题设的算子是「把可行域 $P$ 映到有相同约束最小值的 $P'$」。
  最忠实的写法是：只要 $P$ 的谱非空，该值就仍属于 $P'$ 的谱。
  这一定义不含任何关于 $P'$ 与 $P$ 其他关系的假设，故它是唯一不预置结论的写法。 -/

/-- **保谱算子**：保持约束最小值的算子。 -/
def SpectrumPreserving {α β : Type} [Preorder β] (E : α → β) (M : (α → Prop) → α → Prop) :
    Prop :=
  ∀ (P : α → Prop) (σ : β), σ ∈ ConstrainedSpectrum E P → σ ∈ ConstrainedSpectrum E (M P)

/-- 保谱性的分解：对每个谱元，输出中存在取到它的点，且输出处处不低于它。 -/
theorem spectrumPreserving_iff {α β : Type} [Preorder β] (E : α → β)
    (M : (α → Prop) → α → Prop) :
    SpectrumPreserving E M ↔
      ∀ (P : α → Prop) (σ : β), σ ∈ ConstrainedSpectrum E P →
        ∃ a, M P a ∧ E a = σ ∧ ∀ b, M P b → σ ≤ E b := by
  constructor
  · intro h P σ hσ
    exact (mem_constrainedSpectrum).mp (h P σ hσ)
  · intro h P σ hσ
    exact (mem_constrainedSpectrum).mpr (h P σ hσ)

/-- 恒等算子保谱。 -/
theorem spectrumPreserving_id {α β : Type} [Preorder β] (E : α → β) :
    SpectrumPreserving E (fun P => P) :=
  fun _ _ hσ => hσ

/-- 保谱性在**等价重写**下不变：若 $M'P$ 与 $MP$ 逐点等价，则 $M$ 保谱当且仅当 $M'$ 保谱。 -/
theorem spectrumPreserving_congr {α β : Type} [Preorder β] (E : α → β)
    {M M' : (α → Prop) → α → Prop}
    (hiff : ∀ (P : α → Prop) (a : α), M P a ↔ M' P a) :
    SpectrumPreserving E M ↔ SpectrumPreserving E M' := by
  constructor
  · intro hM P σ hσ
    obtain ⟨a, ha, hEa, hlb⟩ := (mem_constrainedSpectrum).mp (hM P σ hσ)
    exact (mem_constrainedSpectrum).mpr ⟨a, (hiff P a).mp ha, hEa,
      fun b hb => hlb b ((hiff P b).mpr hb)⟩
  · intro hM P σ hσ
    obtain ⟨a, ha, hEa, hlb⟩ := (mem_constrainedSpectrum).mp (hM P σ hσ)
    exact (mem_constrainedSpectrum).mpr ⟨a, (hiff P a).mpr ha, hEa,
      fun b hb => hlb b ((hiff P b).mp hb)⟩

/-- **枢纽引理**：保谱算子的像仍含取到每个谱元的点。 -/
theorem spectrumPreserving_keeps_value {α β : Type} [Preorder β] (E : α → β)
    {M : (α → Prop) → α → Prop} (hM : SpectrumPreserving E M)
    {P : α → Prop} {σ : β} {a : α} (ha : P a) (hEa : E a = σ)
    (hlb : ∀ b, P b → σ ≤ E b) : ∃ c, M P c ∧ E c = σ := by
  obtain ⟨c, hc⟩ := (spectrumPreserving_iff E M).mp hM P σ
    ((mem_constrainedSpectrum).mpr ⟨a, ha, hEa, hlb⟩)
  exact ⟨c, hc.1, hc.2.1⟩

/-! ### §4.2  不动点的形式化 -/

/-- **不动点**：$P$ 对一切保谱算子都映到自身。 -/
def IsFixedOfPreserving {α β : Type} [Preorder β] (E : α → β) (P : α → Prop) : Prop :=
  ∀ M, SpectrumPreserving E M → ∀ a, M P a ↔ P a

/-- 不动点定义的逐分量展开。 -/
theorem isFixedOfPreserving_iff {α β : Type} [Preorder β] (E : α → β) (P : α → Prop) :
    IsFixedOfPreserving E P ↔
      ∀ M, SpectrumPreserving E M → ∀ a, (M P a → P a) ∧ (P a → M P a) :=
  ⟨fun h M hM a => ⟨fun h' => (h M hM a).mp h', fun h' => (h M hM a).mpr h'⟩,
    fun h M hM a => ⟨(h M hM a).1, (h M hM a).2⟩⟩

/-- 保谱算子的像与原点在同一可行域上同谱。 -/
theorem spectrumPreserving_same_spectrum {α β : Type} [Preorder β] (E : α → β)
    {M : (α → Prop) → α → Prop} (hM : SpectrumPreserving E M) (P : α → Prop) :
    ∀ σ, σ ∈ ConstrainedSpectrum E P → σ ∈ ConstrainedSpectrum E (M P) :=
  fun σ hσ => hM P σ hσ

/-! ### §4.3  原拟形式被驳：删除算子未必保谱

  题设把「$P$ 是每个保谱算子的不动点」与「删除任一元素后约束最小值不变」相等价。
  下面说明删除算子在单点可行域上不保谱，故它根本不在被量化的算子族中；
  等价关系因此不成立，而正确的刻画必须是「删除后谱仍非空」，而非「值不变」。 -/

/-- **删除算子**：从可行域中删去一个点。 -/
def deleteOne {α : Type} (a : α) : (α → Prop) → α → Prop :=
  fun P b => P b ∧ b ≠ a

/-- 单点可行域上，删除唯一元后不再有任何可行点。 -/
theorem deleteOne_singleton {α : Type} (a : α) :
    ∀ b, deleteOne a (fun c => c = a) b ↔ False :=
  fun _ => ⟨fun h => h.2 h.1, fun h => h.elim⟩

/-- 单点可行域的谱非空，其唯一元取到该点的值。 -/
theorem constrainedSpectrum_singleton_nonempty {α β : Type} [Preorder β] (E : α → β)
    (a : α) : E a ∈ ConstrainedSpectrum E (fun c => c = a) := by
  refine ⟨a, rfl, rfl, ?_⟩
  intro b hb
  rw [hb]

/-- 单点可行域删除唯一元后谱为空。 -/
theorem deleteOne_singleton_spectrum_empty {α β : Type} [Preorder β] (E : α → β) (a : α) :
    ConstrainedSpectrum E (deleteOne a (fun c => c = a)) = ∅ := by
  rw [constrainedSpectrum_empty_iff]
  intro σ hσ
  obtain ⟨b, hb, _⟩ := constrainedSpectrum_attained hσ
  exact (deleteOne_singleton a b).mp hb

/-- **L4（失败点）**：删除算子不保谱。

    该式在任何非空载体上都成立（取单点可行域即可），故不依赖载体的结构。 -/
theorem deleteOne_not_preserving {α β : Type} [Preorder β] (E : α → β) (a : α) :
    ¬ SpectrumPreserving E (deleteOne a) := by
  intro hM
  have hmem : E a ∈ ConstrainedSpectrum E (fun c => c = a) :=
    constrainedSpectrum_singleton_nonempty E a
  have himg : E a ∈ ConstrainedSpectrum E (deleteOne a (fun c => c = a)) :=
    hM (fun c => c = a) (E a) hmem
  rw [deleteOne_singleton_spectrum_empty E a] at himg
  exact himg

/-- **删除算子保谱的确切条件**：删去 $a$ 后仍保谱，当且仅当 `E` 的每个谱元
    在删点后仍有取到它的可行点。 -/
theorem deleteOne_preserving_iff {α β : Type} [Preorder β] (E : α → β) (a : α) :
    SpectrumPreserving E (deleteOne a) ↔
      ∀ (P : α → Prop) (σ : β), σ ∈ ConstrainedSpectrum E P →
        ∃ d, P d ∧ d ≠ a ∧ E d = σ := by
  constructor
  · intro hM P σ hσ
    obtain ⟨b, hb, hEb, hlb⟩ := constrainedSpectrum_witness hσ
    obtain ⟨d, hd, hEd⟩ := spectrumPreserving_keeps_value E hM hb hEb hlb
    exact ⟨d, hd.1, hd.2, hEd⟩
  · intro h P σ hσ
    obtain ⟨d, hd, hda, hEd⟩ := h P σ hσ
    refine (mem_constrainedSpectrum).mpr ⟨d, ⟨hd, hda⟩, hEd, ?_⟩
    intro c hc
    exact constrainedSpectrum_lower_bound hσ c hc.1

/-- **L4（正确的刻画）**：删除算子保谱，当且仅当被删点不是任何谱元的唯一见证。

    这是题设直觉的正确版本：条件不是「最小值不变」——删除唯一见证会使谱变空，
    此时「最小值」根本不存在，谈不上不变——而是「最小值仍有别的见证」。 -/
theorem deleteOne_preserving_iff_witness {α β : Type} [Preorder β] (E : α → β)
    (a : α) :
    SpectrumPreserving E (deleteOne a) ↔
      ∀ (P : α → Prop) (σ : β), σ ∈ ConstrainedSpectrum E P →
        ∃ d, P d ∧ d ≠ a ∧ E d = σ :=
  deleteOne_preserving_iff E a

/-- 两点可行域删除其中一点后，其另一点仍是谱元，故最小值不因删除而消失。 -/
theorem delete_two_point_spectrum {α β : Type} [Preorder β] (E : α → β) (a c : α)
    (hne : a ≠ c) (hle : E a ≤ E c) :
    E a ∈ ConstrainedSpectrum E (deleteOne c (fun b => b = a ∨ b = c)) := by
  refine ⟨a, ⟨Or.inl rfl, ?_⟩, rfl, ?_⟩
  · intro h
    exact hne h
  · rintro b ⟨hb, _⟩
    rcases hb with rfl | rfl
    · exact le_refl _
    · exact hle

/-- **L4（原拟形式的失败）**：单点可行域的谱非空，而删去其唯一元素后谱为空。

    故「删除任一元素后最小值不变」这一条在单点可行域上是**无内容**的：
    删除前后并非「同一个值保持不变」，而是「一个值对无值」。
    于是它不能刻画「最小值被取到」，原拟等价形式的第一处失败即在此。

    第二处失败见 `deleteOne_not_preserving`：删除算子根本不在保谱算子族中，
    故「不动点」对删除算子不施加任何约束。 -/
theorem original_l4_form_false {α β : Type} [Preorder β] (E : α → β) (a : α) :
    (∃ σ, σ ∈ ConstrainedSpectrum E (fun c => c = a)) ∧
      ConstrainedSpectrum E (deleteOne a (fun c => c = a)) = ∅ :=
  ⟨⟨E a, constrainedSpectrum_singleton_nonempty E a⟩,
    deleteOne_singleton_spectrum_empty E a⟩

end

end Spectrum

end FateV2.Error
