import FateWorld.FateV2.Error.MainLoopSupportBridge
import FateWorld.FateV2.Meta.InvarianceContentful

/-!
# Integration · Error/Meta · 支持度门槛的边界分歧，不变性槽位的内容化

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.MainLoopSupportBridge` | 11 | 支持度阈值与主循环暂停 |
| `Meta.InvarianceContentful` | 11 | `invariance` 槽位从 `True` 改为**有内容**命题 |

## 消费的定理

`Error.MainLoopSupportBridge`（namespace `FateV2.Error`）：
- `paused_iff_supp_le_threshold`  暂停 ⟺ 支持度 `≤` 阈值
- `always_paused_forces_boundary_support`  恒暂停 ⟹ 支持度**恰在边界**
- `two_sources_are_distinct`  `Achievable` 与 `Supported` **是两个不同的概念**

`Meta.InvarianceContentful`（namespace `FateV2.Meta.InvarianceContentful`）：
- `invariance_iff_const`  不变 ⟺ **常函数**（需 `Nonempty`）
- `invariance_fails_of_nontrivial_fin2`  `Fin 2` 上**存在**非不变函数
- `contentfulDataLayer_invariance`  内容化后的槽位**为真**（有证明）

## 组合的实质

### 主题 A：边界点上的**双判据分歧**

`paused_iff_supp_le_threshold`：主循环暂停 **⟺** `S.supp γ ≤ s`
（支持度**小于等于**阈值）。

**注意这是 `≤` 而不是 `<`** —— 于是**恰等于**阈值时：
- 主循环判为**暂停**（因为 `≤`）；
- 而 `SuppProfile.Supported` 判为**充足**（源文件明确登记）。

**这是一个真实的分歧，且必须显式登记**。

`always_paused_forces_boundary_support` 把这个分歧**逼到极端**：
若对**所有** `γ` 都暂停，则对任何可行的 `γ₀`，`S.supp γ₀` **恰好等于** `s`。
即：**恒暂停只能发生在「支持度处处恰在边界」的退化情形**。

**为什么这条重要**：
  它说明「恒暂停」不是一个正常状态，而是**恰好卡在边界**的病态。
  若阈值取 `<` 而非 `≤`，就不会有这个退化。

`two_sources_are_distinct` 是**更根本的**：
存在 `W, σ` 使**任何** `S, s` 都不满足 `Achievable W S σ s`。
即：**`Achievable` 与 `Supported` 是两个不同的概念**，
不能互相替代。

**这三条合起来才是完整的图景**：
- `paused_iff_supp_le_threshold`：暂停的**精确条件**；
- `always_paused_forces_boundary_support`：该条件的**退化后果**；
- `two_sources_are_distinct`：为什么**必须**区分两个判据。

**即：边界条件的选择（`≤` vs `<`）有实际后果**，
而两个判据**不能合并**。

### 主题 B：把 `True` 换成**有内容**的命题

源文件说明：`Adjudication.extendedDataLayer` 的 `invariance` 填 `True`（**无内容**）。
方案 D 把它换成**有内容**的命题。

`invariance_iff_const`：`(∀ e e', f e = f e') ↔ ∃ c, ∀ e, f e = c`。
即：**不变 ⟺ 常函数**。

**注意它需要 `[Nonempty E]`** ——
若 `E` 为空，「对所有 `e e'`」**空真**成立，但「存在 `c`」也需要构造。
空类型上两者可能不等价。

`invariance_fails_of_nontrivial_fin2`：`Fin 2` 上存在**非**不变函数。
即：**不变性不是自动成立的**（在非平凡类型上）。

`contentfulDataLayer_invariance`：内容化后的槽位**有证明**（`constObs_invariant`）。

**源文件还有一个对照组**（同文件的 `contentfulDataLayer_false_variant`）：
存在一个 `ExtendedDataLayer` 其 `invariance` 填**假**命题。

**这个对照是关键的**：
  它说明 `invariance` 槽位**不是恒真**的 ——
  `True` 之外**还有可判定的实质取值**。

  **即：把 `True` 换成实质命题后，该槽位真的能「区分」不同的填充。**

**这与第 165 轮 `Sigma` 的 `sigmaBridge_not_trivially_true`
（否定平凡性）是同一模式**：
  「证明某槽位不是恒真的」比「证明它能填真值」更重要 ——
  因为前者排除了「这个槽位毫无约束」的可能。

### 两个模块的共同点

**都在处理「边界/平凡性」**：

| 模块 | 问题 |
|---|---|
| `MainLoopSupportBridge` | 边界取 `≤` 还是 `<`？两个判据能否合并？ |
| `InvarianceContentful` | 槽位填 `True` 还是实质命题？ |

**两者都给出「不能含糊」的答案**：
- 前者：**不能**合并（`two_sources_are_distinct`）；
- 后者：**必须**内容化（因为 `True` 无约束）。

**这是本项目「消除无内容的占位」的一贯立场**：
  `True` 形式的槽位被逐个替换为可判定的命题，
  并用**反例**证明替换后的槽位**真的能区分**。

**这与第 172 轮 `Quote` 的「部分保真」、第 149 轮我自己的
「`True := trivial` 语义空洞」是同一主题的两面**：
- 前者是**发现**并**登记**已有代码里的空洞；
- 后者是**避免**自己引入空洞。

**两者共同构成本项目的「无空洞」标准。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SupportInvarianceCapstone

/-! ---------------------------------------------------------------------------
  §1  支持度门槛：边界分歧与两判据不可合并
  --------------------------------------------------------------------------- -/

namespace SupportNS

open FateV2.Loop
open FateV2.Rules
open FateV2.Model
open FateV2.Modeling
open FateV2.Error
open FateV2.Error.MainLoopSupport
open FateV2.Error.R_SupportBound
open FateV2.Error.Core

/-- ⭐⭐⭐ **暂停的精确条件（`≤`），及其退化后果**。

1. **精确条件**：主循环暂停 **⟺** `S.supp γ ≤ s`；
2. **退化后果**：若对**所有** `γ` 都暂停，
   则对任何可行的 `γ₀`，`S.supp γ₀` **恰等于** `s`。

**为什么「`≤` 而非 `<`」有实际后果**：
  第 1 条用 `≤` —— 于是**恰等于**阈值时判为**暂停**。
  而 `SuppProfile.Supported` 在**同一情形**判为**充足**（源文件登记）。
  **这是一个真实分歧，必须显式登记。**

  第 2 条把分歧逼到极端：
  **恒暂停只能发生在「支持度处处恰在边界」的退化情形**。
  即「恒暂停」不是正常状态，而是恰好卡在边界的病态。

  若阈值取 `<`，这个退化就不会出现 ——
  **所以「取 `≤` 还是 `<`」是一个有实际后果的设计决定**，
  不是无关紧要的符号选择。 -/
theorem pause_condition_and_degeneracy (S : SuppProfile) (s m : ℝ)
    (hpause : ∀ γ,
      FateV2.Loop.MainLoop.step (S.supp γ) s m FateV2.Loop.MainLoop.LoopState.running
        = FateV2.Loop.MainLoop.LoopState.paused)
    {γ₀ : ℝ} (hfeas : s ≤ S.supp γ₀) :
    ((FateV2.Loop.MainLoop.step (S.supp γ₀) s m
          FateV2.Loop.MainLoop.LoopState.running
        = FateV2.Loop.MainLoop.LoopState.paused)
      ↔ (S.supp γ₀ ≤ s))
      ∧ (S.supp γ₀ = s) :=
  ⟨paused_iff_supp_le_threshold S s m γ₀,
   always_paused_forces_boundary_support S s m hpause hfeas⟩

/-- ⭐⭐⭐ **`Achievable` 与 `Supported` **不能**合并（根本性的分离）**。

存在 `W : ErrProfileWeak` 与 `σ : ℝ` 使**任何** `S : SuppProfile` 与 `s : ℝ`
都**不**满足 `Achievable W S σ s`。

**为什么这条比「边界分歧」更根本**：
  上面的分歧是**同一判据内部**的边界约定问题（`≤` vs `<`）。
  本条说的是**两个不同判据**（`Achievable` 与 `Supported`）
  **在任何参数下都不重合**。

  **即：它们不是"同一概念的两种表述"，而是两个真正不同的概念。**

  **这与第 65 轮 `FitBoundaryLowerBoundConsumer` 的「两条路线成败对照」
  是同一模式**：不是「哪个更好」，而是「它们是不同的东西」。

  且与第 183 轮 `SigmaUnified` 的「四来源不可统一」同族：
  **多个看似相关的判据/来源，实际上不可互相替代。** -/
theorem achievable_and_supported_distinct :
    (∃ (W : ErrProfileWeak) (σ : ℝ),
        ∀ (S : SuppProfile) (s : ℝ), ¬ Achievable W S σ s) :=
  two_sources_are_distinct

end SupportNS

/-! ---------------------------------------------------------------------------
  §2  不变性槽位：从 True 到有内容的命题
  --------------------------------------------------------------------------- -/

namespace InvNS

open FateV2.Meta
open FateV2.Meta.InvarianceContentful

/-- ⭐⭐⭐ **不变 ⟺ 常函数，且不变性**不是**自动成立的**。

1. **等价刻画**：在 `[Nonempty E]` 下，
   `(∀ e e', f e = f e') ↔ ∃ c, ∀ e, f e = c`
   —— 「不变」**就是**「常函数」；
2. **反例**：`Fin 2` 上**存在**非不变函数。

**为什么第 1 条需要 `[Nonempty E]`**：
  若 `E` 为空，「对所有 `e e'`」**空真**成立，
  但「存在 `c`」需要构造 —— 两者在空类型上不等价。

  **「空真 vs 有内容」的分界正是这个前提的作用。**

  **第 2 条排除了「不变性自动成立」的可能**：
  在**非平凡**类型（`Fin 2`）上，确有非不变函数。
  于是「不变」是一个**有内容的约束**，不是恒真命题。

  **这与第 165 轮 `Sigma` 的 `sigmaBridge_not_trivially_true`
  是同一模式**：证明某性质**不是**自动成立，
  比证明它能成立更重要。 -/
theorem invariance_is_const_and_not_automatic {E : Type} [Nonempty E] (f : E → ℝ) :
    ((∀ e e' : E, f e = f e') ↔ ∃ c : ℝ, ∀ e : E, f e = c)
      ∧ (∃ (g : Fin 2 → ℝ), ¬ ∀ e e' : Fin 2, g e = g e') :=
  ⟨invariance_iff_const f, invariance_fails_of_nontrivial_fin2⟩

/-- ⭐⭐⭐ **内容化后的槽位为真，且该槽位**不是**恒真的**。

1. **内容化成功**：`contentfulDataLayer.invariance` 成立（`constObs_invariant`）；
2. **非同义反复**：`invariance` 槽位**不是**恒真 ——
   存在一个 `ExtendedDataLayer` 其 `invariance` 填**假**命题。

**为什么第 2 项必须与第 1 项并置 —— 这是本模块最重要的**：
  只给第 1 项 ⟹ 读者会以为「反正填什么都能证」（因为原本填的是 `True`）；
  只给第 2 项 ⟹ 读者不知道内容化是**可能的**。

  **合起来才说明**：把 `True` 换成实质命题后，
  **该槽位真的能区分不同的填充** ——
  有的填充可证，有的不可证。

  **这正是「消除无内容占位」的完整论证**：
  不是简单地把 `True` 换成一个**碰巧为真**的命题，
  而是换成一个**有真假之分**的命题。

  **这与第 165 轮 `Sigma` 的否定平凡性、第 149 轮我自己的
  「`True := trivial` 语义空洞」是同一主题的两面**：
  - 前者发现并登记已有代码里的空洞；
  - 后者避免自己引入空洞。
  **两者共同构成本项目的「无空洞」标准。** -/
theorem contentful_invariance_is_meaningful :
    (contentfulDataLayer.invariance)
      ∧ (∃ (d : ExtendedDataLayer), ¬ d.invariance) :=
  ⟨contentfulDataLayer_invariance, contentfulDataLayer_false_variant⟩

end InvNS

end SupportInvarianceCapstone

end FateV2.Integration