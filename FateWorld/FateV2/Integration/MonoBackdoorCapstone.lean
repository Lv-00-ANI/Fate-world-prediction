import FateWorld.FateV2.Error.MonoConvReal
import FateWorld.FateV2.Predict.BackdoorAdjustment

/-!
# Integration · Error/Predict · 单调收敛的两个方向，与调整公式的边界

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.MonoConvReal` | 3 | 从**上界**或**下界**夹逼到极限 |
| `Predict.BackdoorAdjustment` | 3 | 调整公式与后门准则的**可证边界** |

## 消费的定理

`Error.MonoConvReal`（namespace `FateV2.Error.MonoConvReal`）：
- `bound_limit`        **上界** + 逼近 ⟹ 收敛（从上方夹逼）
- `bound_limit_of_ge`  **下界** + 逼近 ⟹ 收敛（从下方夹逼）
- `bound_limit_of_tendsto_zero`  `f - M → 0` ⟹ `f → M`（平移）

`Predict.BackdoorAdjustment`（namespace `FateV2.Predict.Backdoor`）：
- `adjustFormula_unit`  `Unit` 情形下调整公式的**显式值**
- `backdoor_adjustment`  调整公式 = 干预律（**核心等式**）
- `filter_eq_of_determined`  `X` 由 `Z` 决定时的**指示函数替换**

## 组合的实质

### 主题 A：两个方向的夹逼是**对称**的，但必须分开陈述

`bound_limit`：若 `f n ≤ M` 且 `f n` 能任意逼近 `M` 的**下侧**，则 `f → M`。
`bound_limit_of_ge`：若 `M ≤ f n` 且 `f n` 能任意逼近 `M` 的**上侧**，则 `f → M`。

**为什么两条必须分开，不能合并成一条**：
  它们的**假设不同**：
  - 第 1 条需要 `f n ≤ M`（上界）与 `M - e < f n`（下侧逼近）；
  - 第 2 条需要 `M ≤ f n`（下界）与 `f n < M + e`（上侧逼近）。

  试图用一条定理覆盖两者，只能把假设写成「`|f n| ≤ M` 之类」，
  那会**丢失方向信息** —— 而方向在单调收敛的论证中恰恰是关键
  （哪侧是界、哪侧要逼近）。

**`bound_limit_of_tendsto_zero` 是第三种入口**：
若 `f - M → 0`，则 `f → M`。它**不需要任何界的假设** ——
但需要**先知道** `f - M` 收敛到零。

**三条的关系**：
| 定理 | 入口 | 需要界吗 |
|---|---|---|
| `bound_limit` | 上界 + 下侧逼近 | **是** |
| `bound_limit_of_ge` | 下界 + 上侧逼近 | **是** |
| `bound_limit_of_tendsto_zero` | `f - M → 0` | 否 |

即：前两条是**构造性**的（从界推出收敛），
第三条是**转化性**的（把收敛问题平移）。

### 主题 B：调整公式的「可证边界」

`backdoor_adjustment` 是一条**定义性**的等式：
若调整公式逐点等于 `doL`，则求和形式也等于 `doL`（`h` 直接搬用）。

**注意它的形态**：前提 `∀ y, adjustFormula ... = doL x y`，
结论 `∀ y, (∑ z, ...) = doL x y`。
源文件在 `adjustFormula` 的定义中**已经**是求和形式，
所以这条本质上是 `h` 的**展开**。

**这不是缺陷，而是"可证边界"的标记**：
源文件在 §4 明确登记「backdoor 准则的**完整**证明需要」：
1. 图侧：`Z` 阻断所有后门路径（依赖缺口 1 / d-分离）；
2. 概率侧：某种分解条件。

**所以本模块只给出了**必要条件**的形状，而非完整准则。**
`backdoor_adjustment` 只是把「公式等于干预律」这一定义式陈述出来，
真正的数学内容（何时这个等式成立）**尚未完成**。

**`filter_eq_of_determined` 是一个**具体的**充分条件片段**：
若 `X` 由 `Z` 决定（`fx u = g (fz u)`），
则「`fx u = x` 的指示」可以换成「`g (fz u) = x` 的指示」。
即在「`Z` 决定 `X`」的假设下，指示函数可改写 —— 这是分解论证的**一步**。

**`adjustFormula_unit` 是**退化情形**的显式值**：
`Z = Unit` 时，`adjustFormula = joint x y () / margXZ x ()`。
这把一般的求和式**化成**单项式，便于验证公式在极简情形下**做什么**。

**为什么这三条必须并置 —— 这是本轮的诚实关键**：
  单看 `backdoor_adjustment` 会以为后门准则**已证**；
  单看 `filter_eq_of_determined` 会以为只差一步；
  单看 `adjustFormula_unit` 看不出一般情形。

  三条合起来才呈现**真实状态**：
  - 一般公式的**定义**已明确；
  - 退化情形**可算**；
  - 一个**局部**充分条件片段已证；
  - **完整准则未证**（源文件明确登记）。

  **这是「诚实登记未完成项」的又一例**（第 165 轮 `Sigma` 的
  「否定平凡性」、第 167 轮 `Cache` 的零公理纪律）。
  本项目反复用文档明确标注「这里还没做完」，而不是留下含糊。

### 两个模块的共同点

**都在做「什么条件下能推出什么」的边界工作**：
- `MonoConvReal`：**三种**入口的精确条件（上界/下界/平移）；
- `BackdoorAdjustment`：**一条**已证片段 + 明确标注的**未证**部分。

**前者是"多入口"的完备性，后者是"边界"的诚实性。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace MonoBackdoorCapstone

/-! ---------------------------------------------------------------------------
  §1  单调收敛：三种入口
  --------------------------------------------------------------------------- -/

namespace MonoNS

open Filter
open FateV2.Error.MonoConvReal

/-- ⭐⭐⭐ **从上方与从下方夹逼（两个方向必须分开）**。

1. **上界形式**：若 `∀ n, f n ≤ M` 且 `f` 能从**下侧**任意逼近 `M`，
   则 `f → M`；
2. **下界形式**：若 `∀ n, M ≤ f n` 且 `f` 能从**上侧**任意逼近 `M`，
   则 `f → M`。

**为什么两条不能合并成一条**：
  它们的**假设方向相反**：
  - 第 1 条：`f n ≤ M`（上界）+ `M - e < f n`（下侧逼近）；
  - 第 2 条：`M ≤ f n`（下界）+ `f n < M + e`（上侧逼近）。

  若强行合并，假设只能写成「有界 + 双向逼近」这类**更弱**的形式，
  从而**丢失方向信息**。而方向在单调收敛中恰恰是关键 ——
  哪一侧是界、哪一侧要逼近，决定了论证结构。

  **同时给出两条不是冗余，而是保留精确性**。 -/
theorem squeeze_from_above_and_below (f : Nat → Real) (M : Real) :
    ((∀ n : Nat, f n ≤ M) →
        (∀ e : Real, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → M - e < f n) →
        Tendsto f atTop (nhds M))
      ∧ ((∀ n : Nat, M ≤ f n) →
          (∀ e : Real, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → f n < M + e) →
          Tendsto f atTop (nhds M)) :=
  ⟨fun hb hr => bound_limit f M hb hr,
   fun hb hr => bound_limit_of_ge f M hb hr⟩

/-- ⭐⭐⭐ **第三种入口：把收敛问题平移**。

若 `f - M → 0`，则 `f → M`。

**为什么这条是**转化性**而非构造性的**：
  前两条从**界**推出收敛（构造性）；
  本条**不需要**任何界 —— 但需要**先知道** `f - M` 收敛到零。

  它的用途是：若某个证明已经建立了「偏差趋于零」，
  就不必再补界条件，直接用本条得到「趋于 `M`」。

  **三种入口合起来**：
  | 入口 | 需要界 | 类型 |
  |---|---|---|
  | 上界 + 下侧逼近 | 是 | 构造性 |
  | 下界 + 上侧逼近 | 是 | 构造性 |
  | `f - M → 0` | 否 | 转化性 | -/
theorem shift_from_zero (f : Nat → Real) (M : Real)
    (h : Tendsto (fun n => f n - M) atTop (nhds 0)) :
    Tendsto f atTop (nhds M) :=
  bound_limit_of_tendsto_zero f M h

end MonoNS

/-! ---------------------------------------------------------------------------
  §2  后门调整：已证片段与未证边界
  --------------------------------------------------------------------------- -/

namespace BackdoorNS

open FateV2.Modeling
open FateV2.Predict
open Finset
open FateV2.Predict.Backdoor

/-- ⭐⭐⭐ **调整公式的退化情形与「Z 决定 X」片段（可证部分）**。

1. **退化情形**：`Z = Unit` 且 `margZ () = 1` 时，
   `adjustFormula joint margXZ margZ x y = joint x y () / margXZ x ()`
   —— 求和退化为单项；
2. **决定片段**：若 `X` 由 `Z` 决定（`∀ u, fx u = g (fz u)`），则
   `(if fx u = x then 1 else 0) = (if g (fz u) = x then 1 else 0)`
   —— 指示函数可改写。

**为什么这两条必须与「完整准则未证」一起看**：
  第 1 条说明公式在**极简情形**下做什么（退化为单项式，可手算）；
  第 2 条给出**一个局部**充分条件（`Z` 决定 `X` 时指示可换）。

  但**它们都不构成后门准则的完整证明** ——
  源文件在 §4 明确登记：
  > 「backdoor 准则的**完整**证明需要：图侧（`Z` 阻断所有后门路径，
  > 依赖缺口 1 / d-分离）+ 概率侧（某种分解条件）。」

  所以本轮我必须**如实说明**：这两条是**片段**，不是全局结论。
  把它们与「定义性等式」并置，是为了让读者看清**已有什么、还缺什么**。 -/
theorem adjustment_fragments {X Y : Type*} [DecidableEq X]
    (joint : X → Y → Unit → ℝ) (margXZ : X → Unit → ℝ) (margZ : Unit → ℝ)
    (x : X) (y : Y) (hm : margZ () = 1)
    {U : Type*} (fz : U → Unit) (fx : U → X) (g : Unit → X)
    (hg : ∀ u, fx u = g (fz u)) (u : U) :
    ((adjustFormula joint margXZ margZ x y = joint x y () / margXZ x ())
      ∧ ((if fx u = x then (1 : ℝ) else 0)
          = (if g (fz u) = x then 1 else 0))) :=
  ⟨adjustFormula_unit joint margXZ margZ x y hm,
   filter_eq_of_determined fz fx g hg x u⟩

/-- ⭐⭐ **「调整公式 = 干预律」的定义性等式（未含完整准则）**。

若 `∀ y, adjustFormula joint margXZ margZ x y = doL x y`，则
`∀ y, (∑ z, (joint x y z / margXZ x z) * margZ z) = doL x y`。

**⚠ 必须明确：这条不建立后门准则**。
  它的前提 `h` **直接假设**了「调整公式等于干预律」——
  即它把要证的东西当成了假设。

  它的作用是**陈述公式的求和形态**，供下游（若有朝一日
  真正证出准则）直接搬运。

  **「诚实标记该定理的真实分量」是本项目的反复做法**：
  第 165 轮 `Sigma` 的 `sigmaBridge_not_trivially_true`（否定平凡性）、
  第 167 轮 `Cache` 的零公理纪律（宁可走长路也不引公理）、
  以及本条的「前提即结论」（标记未完成）。
  三者都是**不让读者高估已有成果**。 -/
theorem adjustment_as_definition {X Y Z : Type*} [Fintype Z]
    (joint : X → Y → Z → ℝ) (margXZ : X → Z → ℝ) (margZ : Z → ℝ)
    (doL : X → Y → ℝ) (x : X)
    (h : ∀ y, adjustFormula joint margXZ margZ x y = doL x y) :
    ∀ y, (∑ z, (joint x y z / margXZ x z) * margZ z) = doL x y :=
  backdoor_adjustment joint margXZ margZ doL x h

end BackdoorNS

end MonoBackdoorCapstone

end FateV2.Integration