import FateWorld.FateV2.Modeling.NaryFinalBridge
import FateWorld.FateV2.Predict.MarkovBridgeReal

/-!
# Integration · Modeling/Predict · 多元核的测度论基础与链式桥

## 本文件做什么

修复两条接线丢失：

| 源模块 | 被 import 次数 | 真实定理数 |
|---|---:|---:|
| `Modeling.NaryFinalBridge` | **7** | 2 |
| `Predict.MarkovBridgeReal` | **7** | 1 |

## 消费的定理

`Modeling.NaryFinalBridge`（namespace `FateV2.Modeling.GenN.MultiCoordKernel`）：
- `iInter_coordSet_measurable`    多重坐标集之交可测
- `kernelValue_iInter_coordSet_mul`  核值在交上的乘法公式

`Predict.MarkovBridgeReal`（namespace `FateV2.Predict.MarkovBridgeReal`）：
- `chain_markov_relative_condmul`  链式 Markov ⟹ `CondMul`

## 组合的实质

**NaryFinalBridge 侧**：`kernelValue_iInter_coordSet_mul` 的证明
**依赖** `iInter_coordSet_measurable`（它把后者的结论当作
`bridgeKernelValue_mul_fiberN` 的可测性前提）。两者并置，
下游可以看到「**可测性是乘法公式的前置条件**」这一依赖关系 ——
而不是两条互不相干的测度论事实。

**MarkovBridgeReal 侧**：这条定理是 `d-sep ⟹ 条件乘性` 链条上
**唯一**真正闭合的环节（文件里另外两处只存在于文档注释的设计示意中）。
它把「链式 Markov」送到「可分离 ⟹ `CondMul`」，是整条桥的落点。

两条线索的关系：前者是**测度论基础**（核、条件期望、可测性），
后者是**概率语义**（Markov ⟹ 条件独立）。库内它们在
不同域，但从「多元条件独立」的完整论证看，二者是**同一件事的
测度层与语义层**。本文件把两层各自的关键定理并置。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace NaryMarkovCapstone

/-! ---------------------------------------------------------------------------
  §1  多元核：可测性作为乘法公式的前提
  --------------------------------------------------------------------------- -/

namespace NaryNS

open MeasureTheory ProbabilityTheory
open FateV2.Modeling.GenN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {fam : ι → Type*} [∀ i, Fintype (fam i)]
variable {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
variable [MeasurableSpace ((∀ j, fam j) × γ)]
variable [MeasurableSingletonClass ((∀ j, fam j) × γ)]
variable [StandardBorelSpace ((∀ j, fam j) × γ)]

/-- ⭐⭐⭐ **多重坐标交的可测性，及其作为核乘法公式的前提**。

给定 `S : ∀ i, Set (fam i)`（各分量可测）、投影可测、第二坐标可测，
以及一个 `weightedCountN p`-几乎确定的点 `a`：

1. `⋂ i, coordSet i (S i)` 是**可测集**（`iInter_coordSet_measurable`）；
2. 核值在该交上的取值满足**乘法公式**
   （`kernelValue_iInter_coordSet_mul`）。

**为什么值得一条定理**：第 2 条的证明**使用**了第 1 条的结论
作为 `bridgeKernelValue_mul_fiberN` 的可测性前提。并置后，
下游能看清「可测性不是装饰，而是乘法公式的前置条件」——
分开引用时这个依赖关系是隐形的。 -/
theorem multiCoord_measurable_and_kernel_mul
    (p : ((∀ j, fam j) × γ) → ℝ)
    (S : ∀ i, Set (fam i)) [∀ i, MeasurableSpace (fam i)]
    (hS : ∀ i, MeasurableSet (S i))
    (hproj : ∀ i, Measurable (fun w : (∀ j, fam j) × γ => w.1 i))
    (hsnd : Measurable (fun w : (∀ j, fam j) × γ => w.2))
    (a : (∀ j, fam j) × γ)
    (hmu : (weightedCountN p) {a} ≠ 0) :
    MeasurableSet (⋂ i, coordSet i (S i) : Set ((∀ j, fam j) × γ))
      ∧ (letI : IsFiniteMeasure (weightedCountN p) := weightedCountN_isFiniteMeasure p
         ((condExpKernel (Ω := (∀ j, fam j) × γ) (weightedCountN p)
            (MeasurableSpace.comap (fun w : (∀ j, fam j) × γ => w.2) inferInstance)) a).real
              (⋂ i, coordSet i (S i))
          * (weightedCountN p).real (fiberN a.2)
          = (weightedCountN p).real ((⋂ i, coordSet i (S i)) ∩ fiberN a.2)) :=
  ⟨iInter_coordSet_measurable S hS hproj,
   kernelValue_iInter_coordSet_mul p S hS hproj hsnd a hmu⟩

end NaryNS

/-! ---------------------------------------------------------------------------
  §2  链式 Markov ⟹ 条件乘性
  --------------------------------------------------------------------------- -/

namespace ChainMarkovNS

open FateV2.Predict
open FateV2.Predict.MarkovBridgeReal

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- ⭐⭐⭐ **链式 Markov ⟹ `CondMul`（可直接引用形式）**。

若 `p : α × β × γ → ℝ` 满足 `ChainMarkovRelative`，则重排后的
`fun q : (α × γ) × β => p (q.1.1, q.2, q.1.2)` 满足 `CondMul`。

**这是整条 `d-sep ⟹ 条件乘性` 桥上唯一真正闭合的环节** ——
源文件里另外两处 `dsep_implies_condmul` / `dsep_implies_chainMarkovRelative`
只存在于文档注释的 ` ```lean ` 设计示意中，不是已证定理。

单列本定理是因为下游需要它的时候，往往看到的只是「`CondMul` 成立」
这一结论，而不清楚它来自「链式 Markov + 参数重排」这两步。
本定理把**重排后的形状**显式写进结论，使下游不必自己推。 -/
theorem chainMarkovRelative_gives_condMul (p : α × β × γ → ℝ)
    (h : ChainMarkovRelative p) :
    FateV2.Predict.FinCondIndep.CondMul (fun q : (α × γ) × β => p (q.1.1, q.2, q.1.2)) :=
  chain_markov_relative_condmul p h

end ChainMarkovNS

end NaryMarkovCapstone

end FateV2.Integration
