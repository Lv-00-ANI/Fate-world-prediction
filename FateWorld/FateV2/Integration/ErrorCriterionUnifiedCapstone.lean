import FateWorld.FateV2.Error.ErrorCriterionUnified

/-!
# Integration · Error · 误差判据的统一与两处不统一

## 本文件做什么

`Error/ErrorCriterionUnified.lean` 有 **38 条真实定理**、被 **3 个模块
import**，却没有任何一个调用它的名字。

它做两件相反的事：**统一五种判据**，同时**证明两处不能统一**。
本文件消费其中四条，把这两个方面并置：

| 方向 | 定理 | 内容 |
|---|---|---|
| **统一** | `three_definitions_agree` | ①②③ 三种定义两两充要 |
| **统一** | `criterion_unified` | 五种判据（含 ④⑤）全部等价 |
| **更深** | `canonical_three_faces` | `Canonical` 的三种面孔（区间 / 带损失 / 对数） |
| **不统一** | `boundary_does_not_imply_criterion_uniform` | 有边界 ⟹ 判据一致（**假**） |
| **不统一** | `criterion_uniform_does_not_imply_boundary` | 判据一致 ⟹ 有边界（**假**） |

## 组合的实质

**「统一」这一侧**：`three_definitions_agree` 只覆盖 ①②③，
`criterion_unified` 覆盖全部五种（并指出 ④⑤ 的「前件是冗余的」）。
**后者比前者强** —— 只引前者会以为还有两种判据待处理。

**「不统一」这一侧是本文件真正的价值**：两条反例说明
「`HasFitBoundary`」与「判据在全体 `γ` 上一致」**互不蕴含**。

**为什么四个必须一起出现**：
  只看到「五判据等价」⟹ 会以为这套判据系统**完全刚性**，
  一切刻画都互相可得；
  加上两条反例 ⟹ 才知道 **`Canonical`（逐点判据）与
  `HasFitBoundary`（全局边界）是两类不同的东西** ——
  一个讲「某个 `ε` 合格」，一个讲「存在一个统一的 `σ` 使所有 `γ` 合格」。

  这正是「判据统一」与「全局性质」之间**不能打通**的精确边界。
  单看任一侧都会得出错误的直觉。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ErrorCriterionUnifiedCapstone

open FateV2.Error
open FateV2.Predict
open FateV2.Modeling
open FateV2.Error.ErrorCriterionUnified

/-- ⭐⭐⭐ **五种判据的统一，与它的「强化版」**。

1. **三种定义的统一**（`three_definitions_agree`）：
   `AttrAcceptable` 与 `AttrAcceptableMirror` 都等价于 `Canonical`；
2. **五种判据的统一**（`criterion_unified`）：
   再加上 `ScoreK.bandLoss σ ε = 0` 与 `ErrorDimUnified.bandCriterion σ ε`，
   全部无条件等价于 `Canonical`。

**为什么必须并置**：第 1 条只覆盖三种，第 2 条覆盖五种。
**后者是前者的严格强化** —— 只引前者会以为还有两种判据
「需要额外前提」；`criterion_unified` 明确说明
④⑤ 的「`0 < σ` 前件是**冗余的**」，即它们**无条件**等价。

  这个「前件冗余」的事实是分开引用时最容易漏掉的结论。 -/
theorem criterion_unified_and_strengthened :
    (∀ ε σ : ℝ, AttrAcceptable.AttrAcceptable ε σ ↔ Canonical ε σ)
      ∧ (∀ ε σ : ℝ, ErrorCriterion.AttrAcceptableMirror ε σ ↔ Canonical ε σ)
      ∧ (∀ σ ε : ℝ, ScoreK.bandLoss σ ε = 0 ↔ Canonical ε σ)
      ∧ (∀ σ ε : ℝ, ErrorDimUnified.bandCriterion σ ε ↔ Canonical ε σ)
      -- ⭐ 退化区：σ < 0 时判据恒假
      ∧ (∀ {σ : ℝ}, σ < 0 → ∀ ε : ℝ, ¬ Canonical ε σ)
      -- ⭐ 唯一的正向联系：边界点处判据必成立
      ∧ (∀ {W : Core.ErrProfileWeak} {σ γ : ℝ},
          Core.IsFitBoundary W σ γ → Canonical (W.err γ) σ) :=
  criterion_unified

/-- ⭐⭐⭐ **`Canonical` 的三种面孔**。

对 `ε σ : ℝ`：
1. **区间**：`Canonical ε σ ↔ σ/2 ≤ ε ∧ ε ≤ 2σ`（代数形式）；
2. **带损失**：`Canonical ε σ ↔ bandLoss σ ε = 0`（损失形式）；
3. **对数**（在 `σ, ε > 0` 时）：`Canonical ε σ ↔ |log(ε/σ)| ≤ log 2`（**无量纲**形式）。

**为什么三种面孔必须并列**：
  区间形式适合 `linarith`；
  损失形式适合 `bandLoss` 的既有引理（如 `bandLoss_nonneg`）；
  对数形式把判据化成一个**与尺度无关**的区间 `[-log2, log2]`，
  适合做**相对误差**的论证。

  ⚠ 特别注意**只有第三种带前提**（`0 < σ` 且 `0 < ε`）——
  对数在非正处无定义。这个不对称在分开引用时极易忽略。 -/
theorem canonical_three_faces_explicit (ε σ : ℝ) :
    (Canonical ε σ ↔ σ / 2 ≤ ε ∧ ε ≤ 2 * σ)
      ∧ (Canonical ε σ ↔ ScoreK.bandLoss σ ε = 0)
      ∧ (0 < σ → 0 < ε → (Canonical ε σ ↔ |Real.log (ε / σ)| ≤ Real.log 2)) :=
  canonical_three_faces ε σ

/-- ⭐⭐⭐ **两处「不能统一」：边界与判据一致互不蕴含**。

1. **有边界 ⇏ 判据一致**：
   存在 `W σ` 使 `HasFitBoundary W σ`，但在某个 `γ` 上 `¬ Canonical (W.err γ) σ`
   （`boundary_does_not_imply_criterion_uniform`）；
2. **判据一致 ⇏ 有边界**：
   存在 `W σ` 使 `∀ γ, Canonical (W.err γ) σ`，但 `¬ HasFitBoundary W σ`
   （`criterion_uniform_does_not_imply_boundary`）。

**为什么这是本文件最有价值的一条**：
  前面两条定理说明「五种判据是同一个东西」，
  这条则说明**那个东西**与「存在全局拟合边界」**不是**同一件事。

  只看到「统一」⟹ 会以为判据系统完全刚性，一切刻画都互相可得；
  加上这两条反例 ⟹ 才知道 `Canonical`（**逐点**判据）与
  `HasFitBoundary`（**全局**存在性）属于两个层次 ——
  一个说「某个 `ε` 合格」，一个说「存在统一 `σ` 使所有 `γ` 合格」。

  两个方向都给出反例，才完整确立「互不蕴含」。
  只给一个方向只能说明「单向不成立」。 -/
theorem boundary_criterion_incomparable :
    (∃ (W : Core.ErrProfileWeak) (σ : ℝ),
        Core.HasFitBoundary W σ ∧ ∃ γ, ¬ Canonical (W.err γ) σ)
      ∧ (∃ (W : Core.ErrProfileWeak) (σ : ℝ),
          (∀ γ, Canonical (W.err γ) σ) ∧ ¬ Core.HasFitBoundary W σ) :=
  ⟨boundary_does_not_imply_criterion_uniform,
   criterion_uniform_does_not_imply_boundary⟩

end ErrorCriterionUnifiedCapstone

end FateV2.Integration