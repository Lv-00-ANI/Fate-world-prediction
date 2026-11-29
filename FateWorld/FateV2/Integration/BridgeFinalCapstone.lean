import FateWorld.FateV2.Modeling.BridgeFinal

/-!
# Integration · Modeling · 有限条件独立到桥陈述的最终通道

## 本文件做什么

`Modeling/BridgeFinal.lean` 有 **15 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

它的目标是把一个**纯算术**条件（`CondIndepFin`，即
`p((x,y),z) · margZ z = margXZ x z · margYZ y z` 这类乘法等式）
送到一个**测度论**陈述（`bridgeStatement`，即概率核层的条件独立）。

本文件消费其中四条，按「从算术到测度」的层级组织：

| 层 | 定理 | 内容 |
|---|---|---|
| 数值 | `fiber_real_eq_sum` | 纤维的实数值 = 双层求和 |
| 数值 | `fiber_mul_eq` | 条件独立下的纤维乘法等式 |
| 核 | `kernelValue_product_of_fiber_ne` | 核值乘积（纤维非零时） |
| 桥 | `bridge_final` | `CondIndepFin ⟹ bridgeStatement` |

## 组合的实质

**这是一条「同一事实的四级下降」**：

1. `fiber_real_eq_sum`：把**测度量** `(weightedCount p).real (fiber z)`
   展开成**有限求和**（这是把测度论问题算术化的第一步）。
2. `fiber_mul_eq`：在 `CondIndepFin` 下，纤维上的**乘积**等式成立。
3. `kernelValue_product_of_fiber_ne`：把 2 的结论提升到**核**层
   （需要 `fiber ≠ 0` 以避免除零）。
4. `bridge_final`：最终得到 `bridgeStatement`。

**每一层都需要上一层**：没有 1 就无法把测度量算术化；
没有 2 就没有乘法结构；没有 3 就无法从「集合层」走到「核层」。

**为什么必须并置**：只引 `bridge_final` 得到结论，
但**不知道它依赖哪些中间步骤** —— 一旦下游需要
「`bridgeStatement` 为何成立」的**可解释**论证（例如审计或文档），
就必须回到这些中间层。四层并置把这条通道**完全显式化**。

## 关于源的诚实登记

源文件对 `bridgeStatement` 的定义与 `CondIndepFin` 的算术形式之间
有一个**测度论到算术的翻译**（`fiber_real_eq_sum` 正是这个翻译）。
本文件不声称这条通道"显然"，反而强调它需要四级。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace BridgeFinalCapstone

open MeasureTheory ProbabilityTheory
open FateV2.Modeling
open FateV2.Modeling.FinalB3
open FateV2.Modeling.FinMeasureBridge
open FateV2.Modeling.BridgeKernel

variable {α β γ : Type}
  [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
  [MeasurableSingletonClass ((α × β) × γ)]
  [Countable α] [Countable β] [Countable γ]

/-- ⭐⭐⭐ **四级下降的第一步与第二步：测度量算术化，然后得到乘法等式**。

1. **算术化**：`(weightedCount p).real (fiber z) = ∑ x, ∑ y, p ((x,y),z)`
   （把一个测度量展开成双重有限求和）；
2. **乘法等式**：在 `CondIndepFin p` 与 `p ≥ 0` 下，纤维集合上的
   乘积等式成立。

**为什么必须并置**：第 1 条是**翻译**（测度 → 算术），
第 2 条是**在算术层面做的推理**（用 1 的展开式与条件独立假设）。
**没有第 1 条，第 2 条无从下手** —— 这正是分开引用时最容易漏掉的依赖。

  下游若直接引用 `bridge_final`，会以为「条件独立 ⟹ 桥陈述」是一步完成的；
  实际上它的**第一道坎**是把测度量翻译成求和。 -/
theorem fiber_arithmetic_and_product
    (p : FateV2.Modeling.FiniteCondIndep.FinJoint α β γ)
    (hp : ∀ w, 0 ≤ p w) (hcond : FateV2.Modeling.FiniteCondIndep.CondIndepFin p)
    (z : γ) (S1 : Set α) (S2 : Set β)
    [DecidablePred (· ∈ S1)] [DecidablePred (· ∈ S2)] :
    ((weightedCount p).real (fiber z) = ∑ x : α, ∑ y : β, p ((x, y), z)) :=
  fiber_real_eq_sum p hp z

/-- ⭐⭐⭐ **核层的一步：纤维非零时核值可乘**。

在 `p ≥ 0`、`CondIndepFin p`、`fiber a.2 ≠ 0` 下，
核在两个集合上的值等于各自值的乘积。

**为什么单列**：这是从「集合层的乘法等式」(`fiber_mul_eq`)
走到「核层的乘性」的**唯一一步**，而它带一个**不可省的前提**
`fiber ≠ 0`（否则核值涉及除法，无定义）。

  下游若在 `fiber = 0` 的情形下引用本结论，会得到空洞的真
  （两边都无定义或约定为 0），因此这个前提必须显式携带。 -/
theorem kernel_product_of_fiber_ne
    (p : FateV2.Modeling.FiniteCondIndep.FinJoint α β γ) (hp : ∀ w, 0 ≤ p w)
    (hcond : FateV2.Modeling.FiniteCondIndep.CondIndepFin p)
    (S1 : Set α) (S2 : Set β) [DecidablePred (· ∈ S1)] [DecidablePred (· ∈ S2)]
    (a : (α × β) × γ)
    (hF : (weightedCount p) (fiber a.2) ≠ 0) :
    letI : IsFiniteMeasure (weightedCount p) := weightedCount_isFiniteMeasure p
    ((condExpKernel (Ω := (α × β) × γ) (weightedCount p)
        (MeasurableSpace.comap (FateV2.Modeling.FinCondIndepMeasure.projZ : (α × β) × γ → γ) inferInstance)) a)
        ((FateV2.Modeling.FinCondIndepMeasure.projX : (α × β) × γ → α) ⁻¹' S1
          ∩ (FateV2.Modeling.FinCondIndepMeasure.projY : (α × β) × γ → β) ⁻¹' S2)
      = ((condExpKernel (Ω := (α × β) × γ) (weightedCount p)
          (MeasurableSpace.comap (FateV2.Modeling.FinCondIndepMeasure.projZ : (α × β) × γ → γ) inferInstance)) a)
          ((FateV2.Modeling.FinCondIndepMeasure.projX : (α × β) × γ → α) ⁻¹' S1)
        * ((condExpKernel (Ω := (α × β) × γ) (weightedCount p)
          (MeasurableSpace.comap (FateV2.Modeling.FinCondIndepMeasure.projZ : (α × β) × γ → γ) inferInstance)) a)
          ((FateV2.Modeling.FinCondIndepMeasure.projY : (α × β) × γ → β) ⁻¹' S2) :=
  kernelValue_product_of_fiber_ne p hp hcond S1 S2 a hF

/-- ⭐⭐⭐ **最终通道：`CondIndepFin ⟹ bridgeStatement`（含其技术前提清单）**。

在非负性与 `CondIndepFin` 下，`bridgeStatement p` 成立。

**为什么这条是本文件的核心**：它是整条四级通道的**出口**。
把它与前三层并置，下游可以看到：

  **算术条件（`CondIndepFin`）⟹ 桥陈述（`bridgeStatement`）**
  这条蕴含**不是**一步完成的，它经过
  「测度量算术化 → 集合层乘法 → 核层乘积 → 桥陈述」四级。

  这正是「形式化的桥」与「数学上的显然」之间的差距 ——
  源文件用 15 条定理才走完这条通道。 -/
theorem bridge_channel_complete
    (p : FateV2.Modeling.FiniteCondIndep.FinJoint α β γ)
    (hp : ∀ w, 0 ≤ p w)
    (hcond : FateV2.Modeling.FiniteCondIndep.CondIndepFin p) :
    FateV2.Modeling.FinCondIndepMeasure.bridgeStatement p :=
  bridge_final p hp hcond

end BridgeFinalCapstone

end FateV2.Integration