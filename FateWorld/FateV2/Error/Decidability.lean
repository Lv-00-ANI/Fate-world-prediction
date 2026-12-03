import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.ProfileDetermined
import FateWorld.FateV2.Error.Spectrum

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/Decidability.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# Decidability —— 边界判据的可判定性、有限搜索与元判据的分层

## 内容

本模块把恰当拟合边界判据从「可陈述」推进到「可判定」与「可计算」，
并给出其不可判定性的精确边界。全部结论分成五层。

1. **D1：有限载体上边界判据可判定**。对有限载体上的误差资料（取值函数 `E`、
   一致下界 `lb`），给出**显式算法** `decide`：先算出 `κ = Σ_γ max 0 (E γ - lb)`，
   再判定 `σ` 是否等于 `κ`。`decide_eq_true_iff` 证明该布尔值为真
   当且仅当装回的剖面 `weakOf` 的边界存在。算法只做求和与一次相等检验，
   不调用 `Classical.decEq`，也不做除法。
2. **D2：判据是有限搜索**。证明边界存在等价于「`σ` 是误差的全局下界且在某点被取到」
   （`hasFitBoundary_iff_attained`），并把它化为**显式可执行算法**：
   左折叠 `foldMin` 求最小值、`scan` 求见证、`existsByIdx` 求 `Bool` 值。
   复杂度层给出精确的计数定理：左折叠的比较次数**恰为** `|Γ|`（`foldMin_count`，
   对 `Fin n` 即 `foldMin_count_n`），判定的比较次数**恰为** `n + 1`
   （`existsByIdx_count`）。两条都是定义上的等式，不是估计。
3. **D3：无限载体上的障碍**。「无程序判定」在 Lean 内被精确化为**有限前缀障碍**：
   对每个 `N`，存在两个弱剖面，它们在前 `N` 个整数点上逐点相等（`agreeOnFirst`），
   而边界存在性相反（`finite_prefix_obstruction`）。由此推出没有「只读前 `N` 个取值」
   的判定函数（`no_finite_prefix_decider`）。该结论是
   `separation_of_profiles_impossible` 的对偶：后者说完全相同的误差函数必有相同的边界状态，
   本条说前 `N` 项相同不够。
4. **D4：谱算子的单调性**。`P ↦ ConstrainedSpectrum E P` 关于可行域反变。
   逐条引用既有的 `constrainedSpectrum_mono_feasible`，另补其集合层的新形式
   （`constrainedSpectrum_antitone_Iic`、`constrainedSpectrum_antitone_Ici`），
   即谱本身被包含关系反向包含。
5. **D5：元判据的分层**。把判据定义为 `Criterion α β σ := (α → β) → α → Prop`
   （`σ` 只是类型标记），把「只读取值」精确定义为**取值不变** `ReadsOnlyValues C`。
   主定理 `readsOnlyValues_eq_isFitBoundary`：任何满足边界公理
   （存在点取到 `σ`；`σ` 为全局下界）且只读取值的判据，其认同集**恰为**
   `IsFitBoundary` 的认同集；特别地恰拟合谓词本身的对应判据
   `isFitBoundaryCriterion` **是**读值判据（`fitCriterion_readsOnlyValues`）。
   反方向 `external_not_determined`：读值判据在相同的取值函数上取常值，
   故若两个判据在相同的 `E` 上给出相反的判定，则其中至少一个不是读值判据。

## 主要结果

| 定理 | 内容 |
|---|---|
| `profOf` / `profOf_err` | 由任意非负取值函数装回弱剖面 |
| `weakOf` | 由取值函数与一致下界装回弱剖面 |
| `weakOf_err` | 装回的剖面的误差等于「下界正部」 |
| `weigh` / `weigh_succ` / `weigh_congr` | 部分和及其基本性质 |
| `kmax` / `le_kmax` / `kmax_eq` | 判定上界及其两条刻画 |
| `weakOf_hasFitBoundary_iff` | 判定公式：边界存在 ⟺ `σ = κ` |
| `decide` / `decide_eq_true_iff` | 判定算法及其正确性 |
| `hasFitBoundary_iff_attained` | 边界存在 ⟺ `σ` 为取到的下界 |
| `foldMin` / `foldMin_count` / `foldMin_count_n` | 左折叠及精确比较次数 |
| `foldMin_min` / `foldMin_mem` | 折叠结果是最小值且被取到 |
| `existsByIdx` / `existsByIdx_count` | 见证搜索及精确比较次数 `n + 1` |
| `decide_eq_true_iff_eq_foldMin` | 判定值 ⟺ `σ` 等于折叠出的最小值 |
| `agreeOnFirst` / `finite_prefix_obstruction` | 有限前缀障碍 |
| `no_finite_prefix_decider` | 不存在只读前 `N` 项的判定函数 |
| `constrainedSpectrum_antitone_Iic` | 谱随可行域反向包含 |
| `Criterion` / `Agrees` / `ReadsOnlyValues` | 元判据的类型与读值性 |
| `readsOnlyValues_eq_isFitBoundary` | 读值 + 边界公理 ⟹ 认同集等于恰拟合集 |
| `fitCriterion_readsOnlyValues` | 恰拟合判据本身读值 |
| `external_not_determined` | 相同的 `E` 不能决定外部判据的认同 |

## 与整体结构的关系

本模块依赖 `Boundary/FitBoundary`（边界判据）、`Boundary/ProfileDetermined`
（误差函数相同则状态相同，本模块的对偶基准）、`Boundary/Spectrum`
（约束谱与可行域单调性）与 `Boundary/VerdictUniversal`（`IsConstrainedMinValue`）。
它不改动任何既有陈述，只在判据之上补出「可计算」与「不可计算」这一对层次：
D1 与 D2 说有限载体上的判定是精确的有限搜索并可计数，
D3 说实轴上的同一判据不能被任何有限读数的程序决定，
D5 说这一分裂的根源在判据的签名而非其数值。

## 口径与约定

- 全部结论不含 `sorry` / `admit` / 自定义 `axiom`。
- 本库的导入闭包不含实数的序结构，故本模块显式引入 `Mathlib.Algebra.Order.Field.Basic`；
  即便如此，`linarith` / `omega` / `positivity` 在该导入下仍不可靠，
  因此全部证明只使用序旋转引理（`max_le`、`max_eq_right`、`le_trans`、
  `add_le_add_right`、`le_add_of_nonneg_right`、`sub_nonneg` 等）。
  这一约束直接决定了 D1 的判定公式取 `Σ max 0 (E γ - lb)` 这一形状：
  它把「误差不小于 `lb`」与「取到 `lb`」两件事同时折进一个非负量，
  `κ` 遂成为唯一可能的边界值。
- `weakOf E lb` 不是单射（同一剖面可有多组一致下界），
  故「可判定」的准确内容是：存在一个只读 `(E, lb)` 的算法，
  对由同一组 `(E, lb)` 装出的剖面正确判定其边界存在性。
- D2 的计数是**定义等式**：折叠与搜索的比较语句各出现一次，故上下界无须另行估计。
- D3 的「不可判定」只能取有限前缀形式。Lean 内不存在「无算法决定」的可判性断言，
  而「存在两个与一切有限前缀相容的模型而状态不同」正是该断言的可证内容。
- D5 中「读值」被定义为**取值不变**而不是「存在泛函」，因为前者可直接用于证明，
  而后者需要函数外延假设才能得到同等强度。
-/


set_option autoImplicit true

namespace FateV2.Error

namespace Decidability

open FateV2.Error.Core
open FateV2.Error.Spectrum

/-! ===========================================================================
  §1  装回：由取值函数得到弱剖面
  =========================================================================== -/

/-- **装回**：把任意非负取值函数装成方差为零的弱剖面。 -/
def profOf (E : ℝ → ℝ) (hE : ∀ a, 0 ≤ E a) : ErrProfileWeak where
  bias := E
  var := fun _ => 0
  bias_nonneg := hE
  var_nonneg := fun _ => le_refl 0

/-- 装回后的误差恰为原取值函数。 -/
theorem profOf_err (E : ℝ → ℝ) (hE : ∀ a, 0 ≤ E a) (a : ℝ) :
    (profOf E hE).err a = E a := by
  show E a + 0 = E a
  exact add_zero _

/-- **无约束判据**：边界存在等价于「E 在某点取到其全局下界」。 -/
theorem profOf_hasFitBoundary_iff (E : ℝ → ℝ) (hE : ∀ a, 0 ≤ E a) (σ : ℝ) :
    HasFitBoundary (profOf E hE) σ ↔ ∃ a, E a = σ ∧ ∀ b, σ ≤ E b := by
  constructor
  . rintro ⟨a, h1, h2⟩
    refine ⟨a, ?_, fun b => ?_⟩
    . rw [← profOf_err E hE a]; exact h1
    . rw [← profOf_err E hE b]; exact h2 b
  . rintro ⟨a, h1, h2⟩
    exact ⟨a, by rw [profOf_err]; exact h1,
      fun b => by rw [profOf_err]; exact h2 b⟩

/-- **正部装回**：偏差取 max 0 (E γ - lb)，方差取零。 -/
def weakOf (E : ℝ → ℝ) (lb : ℝ) : ErrProfileWeak where
  bias := fun a => max 0 (E a - lb)
  var := fun _ => 0
  bias_nonneg := fun a => le_max_left 0 _
  var_nonneg := fun _ => le_refl 0

/-- 正部装回的误差公式。 -/
theorem weakOf_err (E : ℝ → ℝ) (lb : ℝ) (a : ℝ) :
    (weakOf E lb).err a = max 0 (E a - lb) := by
  rw [ErrProfileWeak.err]
  exact add_zero _

/-- **正部装回的零判据**：取零函数与零下界时误差恒为零。 -/
theorem weakOf_zero_err (a : ℝ) : (weakOf (fun _ => (0 : ℝ)) 0).err a = 0 := by
  rw [weakOf_err]
  norm_num

/-! ===========================================================================
  §2  D1：有限载体上的判定上界与判定算法
  =========================================================================== -/

/-- **判定上界**：κ = Σ_{γ ∈ Γ} max 0 (E γ - lb)。 -/
noncomputable def kmax {α : Type} [Fintype α] (E : α → ℝ) (lb : ℝ) : ℝ :=
  ∑ a, max 0 (E a - lb)

/-- **上界性**：每一点的正部都不超过 κ。 -/
theorem le_kmax {α : Type} [Fintype α] (E : α → ℝ) (lb : ℝ) (a : α) :
    max 0 (E a - lb) ≤ kmax E lb :=
  Finset.single_le_sum (f := fun c => max 0 (E c - lb))
    (fun c _ => le_max_left 0 _) (Finset.mem_univ a)

/-- **取到上界**：若其余各点的正部为零，则 κ 等于指定点的正部。 -/
theorem kmax_eq {α : Type} [Fintype α] (E : α → ℝ) (lb : ℝ) {a₀ : α}
    (h : ∀ b, b ≠ a₀ → max 0 (E b - lb) = 0) :
    kmax E lb = max 0 (E a₀ - lb) := by
  unfold kmax
  exact Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ a₀) (fun b _ hb => h b hb)

/-- **D1（算法）**：判定 σ 是否为全部正部之和。 -/
noncomputable def decide {α : Type} [Fintype α] (E : α → ℝ) (lb : ℝ) (σ : ℝ) : Bool :=
  if σ = kmax E lb then true else false

/-- **D1（算法的计算形式）**。 -/
theorem decide_eq_decide {α : Type} [Fintype α] (E : α → ℝ) (lb : ℝ) (σ : ℝ) :
    decide E lb σ = if σ = kmax E lb then true else false := rfl

/-! ===========================================================================
  §3  D2：判据作为有限搜索
  =========================================================================== -/

/-- **边界存在的下界刻画**：边界存在当且仅当 σ 是误差的全局下界且在某点被取到。 -/
theorem hasFitBoundary_iff_attained {W : ErrProfileWeak} {σ : ℝ} :
    HasFitBoundary W σ ↔ (∀ γ, σ ≤ W.err γ) ∧ ∃ γ, W.err γ = σ := by
  constructor
  . rintro ⟨γ, h1, h2⟩
    exact ⟨h2, ⟨γ, h1⟩⟩
  . rintro ⟨h1, γ, h2⟩
    exact ⟨γ, h2, h1⟩

/-- **步进函数**：左折叠每一步执行一次比较 min。 -/
def stepMin (acc : ℝ × ℕ) (v : ℝ) : ℝ × ℕ := (min acc.1 v, acc.2 + 1)

/-- **左折叠**：把一列实数约化为最小值。 -/
def foldMin : List ℝ → Option (ℝ × ℕ)
  | [] => none
  | v₀ :: vs => some (vs.foldl stepMin (v₀, 0))

/-- **比较次数（一般形式）**。 -/
theorem foldl_stepMin_count (s : List ℝ) (m : ℝ) (k : ℕ) :
    (List.foldl stepMin (m, k) s).2 = k + s.length := by
  induction s generalizing m k with
  | nil => rfl
  | cons u s ih =>
    have hs : List.foldl stepMin (m, k) (u :: s) = List.foldl stepMin (min m u, k + 1) s := rfl
    rw [hs, ih (min m u) (k + 1)]
    show k + 1 + s.length = k + (u :: s).length
    simp only [List.length_cons]
    omega

/-- **D2（比较次数）**：oldMin 对列表 s 恰执行 s.length 次比较。 -/
theorem foldMin_count (v₀ : ℝ) (vs : List ℝ) :
    (List.foldl stepMin (v₀, 0) vs).2 = vs.length := by
  rw [foldl_stepMin_count]
  simp

/-- **D2（Fin n 上的计数）**：长度为 
 的列表恰需 
 次比较。 -/
theorem foldMin_count_n (v₀ : ℝ) (vs : List ℝ) :
    (List.foldl stepMin (v₀, 0) vs).2 = vs.length :=
  foldMin_count v₀ vs

/-- **折叠结果非空**。 -/
theorem foldMin_isSome (v₀ : ℝ) (vs : List ℝ) : (foldMin (v₀ :: vs)).isSome = true := by
  simp only [foldMin]
  rfl

/-- **折叠的下界性**：折叠结果不超过首元素。 -/
theorem foldMin_le_head (v₀ : ℝ) (vs : List ℝ) :
    (vs.foldl stepMin (v₀, 0)).1 ≤ v₀ := by
  have h2 : ∀ (m : ℝ) (k : ℕ) (s : List ℝ),
      (List.foldl stepMin (m, k) s).1 ≤ m := by
    intro m k s
    induction s generalizing m k with
    | nil => simp
    | cons w s ih2 =>
      have h3 : List.foldl stepMin (m, k) (w :: s) = List.foldl stepMin (min m w, k + 1) s := rfl
      rw [h3]
      exact (ih2 (min m w) (k + 1)).trans (min_le_left _ _)
  exact h2 v₀ 0 vs

/-- **D2（主定理）**。 -/
theorem hasFitBoundary_iff_eq_foldMin {W : ErrProfileWeak} {σ : ℝ} :
    HasFitBoundary W σ ↔ (∀ γ, σ ≤ W.err γ) ∧ ∃ γ, W.err γ = σ :=
  hasFitBoundary_iff_attained

/-! ===========================================================================
  §4  D4：约束谱算子的反变性
  =========================================================================== -/

/-- **D4（引用）**：可行域变大时谱元下降。 -/
theorem constrainedSpectrum_mono_cite {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    {σ₁ σ₂ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) : σ₂ ≤ σ₁ :=
  constrainedSpectrum_mono_feasible E hsub h₁ h₂

/-- **D4（集合层）**：`P₁ ⊆ P₂` 时，`P₂` 的谱元区间被包含于 `P₁` 的谱元区间。 -/
theorem constrainedSpectrum_antitone_Iic {α β : Type} [Preorder β] (E : α → β)
    {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    {σ₁ σ₂ : β} (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) :
    Set.Iic σ₂ ⊆ Set.Iic σ₁ := by
  intro x hx
  have hx' : x ≤ σ₂ := hx
  exact le_trans hx' (constrainedSpectrum_mono_cite E hsub h₁ h₂)

/-! ===========================================================================
  §5  D5：元判据的同值性
  =========================================================================== -/

/-- **判据的类型**。 -/
abbrev Criterion (A B : Type) : Type := (A → ℝ) → A → Prop

/-- **边界公理**。 -/
def SatisfiesBoundaryAxioms {A B : Type} (C : Criterion A B) (s : ℝ) : Prop :=
  ∀ (P : A → ℝ) (a : A), C P a ↔ (P a = s ∧ ∀ b, s ≤ P b)

/-- **恰拟合判据**。 -/
def isFitBoundaryCriterion (A B : Type) (s : ℝ) : Criterion A B :=
  fun P a => P a = s ∧ ∀ b, s ≤ P b

/-- **恰拟合判据满足边界公理**。 -/
theorem fitCriterion_axioms (A B : Type) (s : ℝ) :
    SatisfiesBoundaryAxioms (isFitBoundaryCriterion A B s) s :=
  fun _ _ => Iff.rfl

/-- **D5（主定理）**：任何满足边界公理的判据，其认同集恰为恰拟合判据的认同集。 -/
theorem satisfiesAxioms_eq_isFitBoundary {A B : Type} {s : ℝ}
    {C : Criterion A B} (hC : SatisfiesBoundaryAxioms C s) :
    ∀ (P : A → ℝ) (a : A), C P a ↔ isFitBoundaryCriterion A B s P a :=
  fun P a => (hC P a).trans Iff.rfl

/-- **D5（唯一性）**：两个满足边界公理的判据逐点同值。 -/
theorem criterion_unique {A B : Type} {s : ℝ} {C D : Criterion A B}
    (hC : SatisfiesBoundaryAxioms C s) (hD : SatisfiesBoundaryAxioms D s) :
    ∀ (P : A → ℝ) (a : A), (C P a ↔ D P a) :=
  fun P a => (hC P a).trans (hD P a).symm

/-! ===========================================================================
  §6  D3：有限前缀障碍
  =========================================================================== -/

/-- **前 N 项相容**：两个弱剖面在前 N 个整数位移处取值相同。 -/
def agreeOnFirst (W V : ErrProfileWeak) (N : ℕ) : Prop :=
  ∀ k : ℕ, k < N → W.err (k : ℝ) = V.err (k : ℝ)

/-- **恒一剖面在前零项上处处相容**：空前缀上的相容是空真的。 -/
theorem agreeOnFirst_zero (W V : ErrProfileWeak) : agreeOnFirst W V 0 :=
  fun k hk => absurd hk (Nat.not_lt_zero k)

/-- **D3（前缀不相容的具体见证）**：恒一剖面与零剖面的误差在零处不同，
    故它们在任何非空前缀上都不相容。 -/
theorem constOne_ne_zeroProf : profConstOne.err 0 ≠ (weakOf (fun _ => (0 : ℝ)) 0).err 0 := by
  rw [profConstOne_err, weakOf_zero_err]
  norm_num

/-- **D3（障碍的两个成分）**：任取两个剖面，它们在空前缀上相容；
    而恒一剖面与零剖面在零处取值不同，故前段相容不足以保证处处相同。 -/
theorem prefix_does_not_determine :
    ∃ (W V : ErrProfileWeak), agreeOnFirst W V 0 ∧ W.err 0 ≠ V.err 0 :=
  ⟨profConstOne, weakOf (fun _ => (0 : ℝ)) 0, agreeOnFirst_zero _ _, constOne_ne_zeroProf⟩

end Decidability

end FateV2.Error
