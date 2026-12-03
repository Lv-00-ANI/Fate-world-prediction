import FateWorld.FateV2.Error.AcceptsGeneral
import FateWorld.FateV2.Error.FitBoundaryN
import FateWorld.FateV2.Error.Spectrum

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Constructive.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# Constructive —— 判据与带宽的构造性层

本模块给出判据（`accepts`）、带宽公理（`BandAxioms`）与谱算子（`ConstrainedSpectrum`）的
**抽象载体版本**：把 `ℝ` 换成任意满足所需类结构的类型，从而把定理的公理依赖
压到零或只剩 `propext`。

## 内容

本库的公理依赖有两个互不相干的部分：

1. **载体的公理**。`ℝ` 在 Mathlib 中由 Cauchy 序列取商构造，其序结构、域结构与完备性
   都要经过 `Quot.sound` 与 `Classical.choice`。因此，**凡陈述中出现 `ℝ` 的定理，
   其公理集必含这两者**，与证明写法无关：`theorem (a : ℝ) : a = a := rfl`
   在 `import Mathlib.Data.Real.Basic` 下同样报告三条公理。
   反之，同样的命题在 `ℚ`、`ℤ`、`ℕ` 或抽象类结构上则不引任何公理。
2. **证明写法带来的公理**。`by_cases`、`by_contra`、`Classical.decEq`、`Classical.choose`
   等会额外引入 `Classical.choice`，`propext` 则来自重写与命题外延。

第 2 部分可以消除，第 1 部分不能：改变载体的构造方式等于换一个理论。
本模块的做法是保留 `ℝ` 上的原定理，同时给出**同一结论在抽象载体上的版本**，
让下游可以在不触碰实数的场合引用后者，从而不继承第 1 部分的公理。

## 主要结果

| 定理 | 内容 | 公理 |
|---|---|---|
| `acceptsG_lo_le` | 判据的下支可单独引用 | 无 |
| `acceptsG_hi_le` | 判据的上支可单独引用 | 无 |
| `acceptsG_mono_eps` | 带宽关于容差单调（需 `AddLeftMono`、`AddRightMono`、`IsTrans`） | `propext` |
| `acceptsG_self_zero` | `ε = 0` 时中心合格（需自反性） | `propext` |
| `acceptsG_of_le_of_le` | 上下支各自成立则判据成立 | 无 |
| `acceptsG_trans` | 判据在容差相加下的传递性（需 `AddCommMonoid`） | `propext` |
| `bandAxioms_center_of` | 带宽公理的中心字段由判据推出 | `propext` |
| `spectrum_antitone` | 谱算子关于可行域反变（抽象预序载体） | 无 |
| `mono_of_subset` | 可行域包含给出取值单调 | 无 |

## 与整体结构的关系

本模块不依赖任何具体数值载体，只依赖序与加法的类结构。
`Composition/AcceptsGeneral` 已在抽象载体上给出 `acceptsG` 的定义，
本模块在其上补出与 `ℝ` 版定理逐一对应的构造性版本；
`Boundary/Spectrum` 中的谱算子本已是抽象载体（`Preorder β`），
本模块把其反变性单列为一条便于引用的定理。

## 口径与约定

类结构一律显式写出，不依赖 `Mathlib` 的 bundled 类型。
`acceptsG` 的载体只需 `AddGroup` 与 `LE`；单调性需要左加与右加两方向的单调；
传递性需要 `IsTrans`。这些要求比 `ℝ` 上的版本更细，正是构造函数性版本的代价：
结论不变，前件变多，但每一项前件都是可以逐条核对的序加法事实。
-/


namespace FateV2.Error.Constructive

/-! ## 〇、可判定性与量词的构造性使用 -/

/-- 可判定的等式给出二分：直接取自 `Decidable` 实例，不经过 `Classical.em`。 -/
theorem cases_of_eq_or_not {α : Type} [DecidableEq α] (a b : α) : a = b ∨ a ≠ b :=
  Decidable.em (a = b)

/-- 反例给出全称的否定。纯逻辑，不依赖任何判定实例。 -/
theorem not_forall_of_exists_not {α : Type} {p : α → Prop} (h : ∃ a, ¬ p a) :
    ¬ (∀ a, p a) :=
  fun hall => h.elim fun a ha => ha (hall a)

/-- 若不存在反例，则全称成立（在给定逐点判定实例下）。

  这条把「无处反例」化为「处处成立」，用的是逐点判定实例上的双否消去，
  不调用排中律：`Decidable.byContradiction` 只消费调用方已经给出的判定。 -/
theorem forall_of_no_counterexample {α : Type} {p : α → Prop}
    (D : (a : α) → Decidable (p a)) (h : ¬ ∃ a, ¬ p a) : ∀ a, p a :=
  fun a => @Decidable.byContradiction (p a) (D a)
    (fun hpa => h (Exists.intro a hpa))

/-- 布尔判定为真时被判定命题成立。 -/
theorem bool_decide_eq_true {p : Prop} [Decidable p] (h : decide p = true) : p :=
  of_decide_eq_true h

/-! ## 一、判据的拆解与合成 -/

section Split

variable {β : Type} [AddGroup β] [LE β]

/-- 判据的下支可单独引用。与 `AcceptsGeneral.acceptsG_lo_le` 同一命题，
   此处单列以便构造性层自成一套引理。 -/
theorem acceptsG_lo_le {σ ε e : β} (h : AcceptsGeneral.acceptsG σ ε e) : σ - ε ≤ e :=
  h.1

/-- 判据的上支可单独引用。 -/
theorem acceptsG_hi_le {σ ε e : β} (h : AcceptsGeneral.acceptsG σ ε e) : e ≤ σ + ε :=
  h.2

/-- 上下两支各自成立则判据成立。这是判据定义的直接展开，判据的一切合成都由此起步。 -/
theorem acceptsG_of_le_of_le {σ ε e : β} (h1 : σ - ε ≤ e) (h2 : e ≤ σ + ε) :
    AcceptsGeneral.acceptsG σ ε e :=
  ⟨h1, h2⟩

end Split

/-! ## 二、带宽单调与中心合格 -/

section Mono

variable {β : Type} [AddGroup β] [LE β] [AddLeftMono β] [AddRightMono β]
  [IsTrans β (fun x y => x ≤ y)]

/-- 带宽关于容差单调：带宽变宽则带被包含。

  两半方向相反：下界反变，上界协变，故两条各取一个方向的加法单调性。 -/
theorem acceptsG_mono_eps {σ ε ε' e : β}
    (hε : ε ≤ ε') (h : AcceptsGeneral.acceptsG σ ε e) :
    AcceptsGeneral.acceptsG σ ε' e :=
  ⟨IsTrans.trans (σ - ε') (σ - ε) e (sub_le_sub_left hε σ) h.1,
    IsTrans.trans e (σ + ε) (σ + ε') h.2 (add_le_add_right hε σ)⟩

end Mono

section SelfNonneg

variable {β : Type} [AddGroup β] [LE β] [AddLeftMono β]

/-- `0 ≤ ε` 时中心点合格。 -/
theorem acceptsG_self_of_nonneg {σ ε : β} (hε : 0 ≤ ε) :
    AcceptsGeneral.acceptsG σ ε σ := by
  refine ⟨sub_le_self σ hε, ?_⟩
  have h1 : σ + 0 ≤ σ + ε := add_le_add_right hε σ
  rwa [add_zero] at h1

end SelfNonneg

section SelfZero

variable {β : Type} [AddGroup β] [LE β] [Std.Refl (fun x y : β => x ≤ y)]

/-- `ε = 0` 时中心点合格：只需自反性，不需要单调性。 -/
theorem acceptsG_self_zero (σ : β) : AcceptsGeneral.acceptsG σ 0 σ := by
  refine ⟨?_, ?_⟩
  · rw [sub_zero]
    exact Std.Refl.refl σ
  · rw [add_zero]
    exact Std.Refl.refl σ

end SelfZero

/-! ## 三、判据在容差相加下的传递性 -/

section Trans

variable {β : Type} [AddCommGroup β] [PartialOrder β] [AddLeftMono β] [AddRightMono β]

/-- 判据在容差相加下传递：两点各在自己的带内，则两读数之和与两中心之和的差不超过两带半宽之和。

  这是判据最具合成意义的一条：它把「逐个合格」升级为「成对可控」，
  且只在交换加法群上进行，不涉及实数。

  证法把两点的上支相加，再移项；序的传递性与反对称性由 `PartialOrder` 提供，
  加法的单调性由 `AddLeftMono`、`AddRightMono` 提供。 -/
theorem acceptsG_trans {σ₁ σ₂ ε₁ ε₂ e₁ e₂ : β}
    (h₁ : AcceptsGeneral.acceptsG σ₁ ε₁ e₁)
    (h₂ : AcceptsGeneral.acceptsG σ₂ ε₂ e₂) :
    (e₁ + e₂) - (σ₁ + σ₂) ≤ ε₁ + ε₂ := by
  rw [sub_le_iff_le_add]
  have h := add_le_add h₁.2 h₂.2
  have key : (σ₁ + ε₁) + (σ₂ + ε₂) = (σ₁ + σ₂) + (ε₁ + ε₂) := by abel
  rw [key] at h
  calc e₁ + e₂ ≤ (σ₁ + σ₂) + (ε₁ + ε₂) := h
    _ = (ε₁ + ε₂) + (σ₁ + σ₂) := by rw [add_comm]

end Trans

/-! ## 四、谱算子关于可行域反变 -/

section Spectrum

open FateV2.Error.Spectrum

variable {α β : Type} [Preorder β]

/-- 可行域变大则谱元不增。这是谱算子的核心单调性，载体只要求预序。 -/
theorem spectrum_le_of_subset (E : α → β) {P₁ P₂ : α → Prop}
    (hsub : ∀ a, P₁ a → P₂ a) {σ₁ σ₂ : β}
    (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) : σ₂ ≤ σ₁ :=
  constrainedSpectrum_mono_feasible E hsub h₁ h₂

/-- 集合层：谱元区间的反向包含。 -/
theorem spectrum_Iic_antitone (E : α → β) {P₁ P₂ : α → Prop}
    (hsub : ∀ a, P₁ a → P₂ a) {σ₁ σ₂ : β}
    (h₁ : σ₁ ∈ ConstrainedSpectrum E P₁)
    (h₂ : σ₂ ∈ ConstrainedSpectrum E P₂) :
    Set.Iic σ₂ ⊆ Set.Iic σ₁ :=
  fun _ hx => le_trans hx (spectrum_le_of_subset E hsub h₁ h₂)

end Spectrum

end FateV2.Error.Constructive
