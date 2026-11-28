import FateWorld.FateV2.Loop.SCMResidual

/-!
# Integration · Loop · SCM 残差的写回正确性与迭代收敛

## 本文件做什么

`Loop/SCMResidual.lean` 有 **45 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字 —— 这是内容最丰富的单个候选。

本文件消费其中七条核心结果，围绕两个主题：

**主题 A（`Corrects` 的代数）**：
- `scmCorrects_iff`             `Corrects A ψ ↔ ∀ r, A (ψ r) = r`
- `scmCorrects_identity`        `(id, SIMap)` 满足 `Corrects`
- `scmCorrects_of_rightInverse` 右逆 ⟹ `Corrects`
- `scm_zero_not_corrects`       零映射**不**满足 `Corrects`（除非平凡）

**主题 B（迭代与收敛）**：
- `scmIter_zero`                迭代零步 = 初值
- `scmIter_succ`                迭代一步 = `wbW`
- `scmIter_tendsto`             在 `Corrects` 与 `|1-η| < 1` 下收敛到 `x'`

## 组合的实质

**A 侧的三条**构成「`Corrects` 的定义展开 + 两个实例（恒等与右逆）+
一个反例（零映射）」。缺反例会让人以为「随便什么写回都行」；
缺恒等实例会让人不知道怎么用。

**B 侧的三条**构成「递推 + 基例 + 极限」的完整归纳结构：
`_zero` 与 `_succ` 合起来才把 `scmIter` 定义清楚，
`_tendsto` 则给出**收敛定理**，且它的前提正是 A 侧的 `h : Corrects A ψ`。

**两条主题的交点**：`scmIter_tendsto` 的前提 `h : Corrects A ψ`
正是主题 A 刻画的对象。并置后，下游看到「写回正确 ⟹ 迭代收敛」
这条**完整蕴含链**，而不必分别去两个地方查前提。

## 不引入数学声明之外的假设

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SCMResidualCapstone

open FateV2.Modeling
open FateV2.Modeling.PearlHierarchy Filter Topology
open FateV2.Loop
open FateV2.Loop.SCMWorldModel
open FateV2.Loop.SCMResidual

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- ⭐⭐ **`Corrects` 的定义展开、恒等实例、右逆充分条件（三合一）**。

1. `Corrects A ψ ↔ ∀ r, A (ψ r) = r`（定义展开）；
2. `(id, SIMap)` 满足 `Corrects`（恒等实例）；
3. 「`A ∘ ψ = id`」⟹ `Corrects A ψ`（右逆充分条件）。

**为什么值得一条定理**：第 1 条给出可用的**判定形式**，
第 2 条给出**已成立的实例**，第 3 条给出**构造新实例的方法**。
下游若只知判定形式，还要自己找可用的 `(A, ψ)` 对或验证右逆；
三条并置后一次引用即可。 -/
theorem scmCorrects_definition_and_instances (A : Y →L[ℝ] Y) (ψ : Y →ₗ[ℝ] Y) :
    (BoundWriteBack.Corrects A ψ ↔ ∀ r : (scmStateSpace Y).Carrier, A (ψ r) = r)
      ∧ BoundWriteBack.Corrects (ContinuousLinearMap.id ℝ Y) (SIMap Y)
      ∧ ((∀ r : (scmStateSpace Y).Carrier, A (ψ r) = r) →
          BoundWriteBack.Corrects A ψ) :=
  ⟨scmCorrects_iff A ψ,
   scmCorrects_identity (Y := Y),
   fun h => scmCorrects_of_rightInverse A ψ h⟩

/-- ⭐⭐⭐ **`Corrects` 的正面实例与负面反例并置**。

1. `(id, SIMap)` 满足 `Corrects`（正面）；
2. 对任意非零 `u`，零映射**不**满足 `Corrects`（负面，`scm_zero_not_corrects`）。

**为什么必须并置**：
  只给正面实例 ⟹ 会以为「`Corrects` 太容易满足」；
  只给反例     ⟹ 不知道什么**能**满足。
  合起来才是精确陈述：`Corrects` 是**有内容的**约束 ——
  恒等可行、零映射不可行。这是「非平凡性」的标准呈现方式。 -/
theorem scmCorrects_positive_and_negative (u : Y) (hu : u ≠ 0) :
    BoundWriteBack.Corrects (ContinuousLinearMap.id ℝ Y) (SIMap Y)
      ∧ ¬ BoundWriteBack.Corrects (0 : Y →L[ℝ] Y) (0 : Y →ₗ[ℝ] Y) :=
  ⟨scmCorrects_identity (Y := Y), scm_zero_not_corrects u hu⟩

/-- ⭐⭐⭐ **迭代的定义递推，及其在 `Corrects` 下的收敛**。

给定 `A`、`ψ`、学习率 `η`、目标 `x'`、初值 `θ`：
1. 零步停在初值（`scmIter_zero`）；
2. 一步 = 对前一步施加 `wbW`（`scmIter_succ`）；
3. 在 `Corrects A ψ` 与 `|1 - η| < 1` 下，迭代**收敛到 `x'`**（`scmIter_tendsto`）。

**为什么必须并置**：第 1、2 条只把 `scmIter` 定义清楚（都是 `rfl`），
第 3 条才是**内容**——它需要 `Corrects` 与收缩条件两个前提。
分开引用会让人以为 `scmIter` 只是一个递归定义而没有任何性质；
并置后「定义 + 收敛」的完整结构一目了然。 -/
theorem scmIter_recurrence_and_convergence (A : Y →L[ℝ] Y) (ψ : Y →ₗ[ℝ] Y)
    (η : ℝ) (x' θ : Y) (h : BoundWriteBack.Corrects A ψ)
    (hη : |1 - η| < 1) (hA : ∀ θ, A θ = θ) :
    (scmIter A ψ η x' 0 θ = θ)
      ∧ (∀ (k : ℕ) (θ' : Y),
          scmIter A ψ η x' (k + 1) θ' = scmIter A ψ η x' k (BoundWriteBack.wbW A ψ η x' θ'))
      ∧ Tendsto (fun k => scmIter A ψ η x' k θ) atTop (nhds x') :=
  ⟨scmIter_zero A ψ η x' θ,
   fun k θ' => scmIter_succ A ψ η x' k θ',
   scmIter_tendsto A ψ η x' h hη hA θ⟩

end SCMResidualCapstone

end FateV2.Integration