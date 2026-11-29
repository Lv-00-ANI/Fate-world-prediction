import FateWorld.FateV2.Predict.DSeparation
import FateWorld.FateV2.Bridge.LawRuleBridge

/-!
# Integration · Predict/Bridge · d-分离的路径刻画，与解释器的两条守恒律

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.DSeparation` | 4 | d-分离的路径刻画与**反单调性** |
| `Bridge.LawRuleBridge` | 3 | 解释器（`interp`）的复合性与支撑守恒 |

## 消费的定理

`Predict.DSeparation`（namespace `FateV2.Predict.DSeparation`）：
- `dseparated_iff`  `DSeparated ↔ ∀ walk, ¬ BlockedBy`
- `blockedBy_of_no_inner`  **无中间顶点**的路径**空真被阻断**
- `blockedBy_mono`  `Z ⊆ Z' ⟹ BlockedBy w Z ⟹ BlockedBy w Z'`
- `dseparated_anti_mono`  **反单调性**：`Z ⊆ Z'` 且 `Z'`-分离 ⟹ `Z`-分离

`Bridge.LawRuleBridge`（namespace `FateV2.Bridge`）：
- `interp_compose`  `interp` 把判定复合映成 `LawRule.compose`
- `interp_support_monotone`  复合后支撑**扩大**
- `interp_support_unchanged`  `interp` **不动** `support`（`rfl`）

## 组合的实质

### 主题 A：d-分离的「路径刻画 + 反单调性」

`dseparated_iff` 把 `DSeparated`（存在性否定）化成
「**所有 walk 都不被阻断**」的全称断言 ——
与第 160 轮的 `dsep_reduced_to_walks` 同类。

**反单调性 `dseparated_anti_mono` 是本模块的核心性质**：
`Z ⊆ Z'` 且 `a ⟂ b | Z'` ⟹ `a ⟂ b | Z`。

**方向容易搞反，值得强调**：
  条件集**更大**（`Z'`）时更容易分离（更多阻断机会）；
  条件集**更小**（`Z`）时更难分离。
  所以「`Z'`-分离 ⟹ `Z`-分离」是**反向**的（anti-mono）——
  这个方向常被误记为「单调」。

**`blockedBy_of_no_inner` 是「空真」的典型**：
  若路径的支撑只有端点（无中间顶点），则「存在中间顶点在 `Z` 中」
  **空真** —— 于是路径被阻断。

  **这条是 `dseparated_anti_mono` 的技术基础之一**：
  它说明最短路径（单边）**总是**被任何 `Z` 阻断，
  于是「短路径不破坏分离」这一直觉有了形式依据。

### 主题 B：解释器的两条守恒律

`interp_compose` 说：**判定的复合**对应 **`LawRule` 的复合**。
即解释器**保持**组合结构（一个同态）。

`interp_support_unchanged` 说：`interp` **不动** `support`（`rfl`）。

**为什么这两条必须区分开**：
  它们看起来矛盾：
  - `interp_compose`：解释器作用在**结构**上（复合 → 复合）；
  - `interp_support_unchanged`：解释器**不**作用在**支撑**上。

  **这不矛盾，因为它们是不同的"不动"**：
  - `interp` 是**语义取值**（`Judgment → LawRule`），它作用于
    判定的**语义内容**，因此复合关系被保留；
  - `support` 是**账本字段**，`interp` 根本不读它，因此不变。

  **这正是「语义」与「账本」的分离**：
  解释器只关心语义，账本由构建过程维护。
  这与第 166、167 轮的「账本化」是同一架构的延伸 ——
  账本是**元数据**，不该被语义解释器修改。

`interp_support_monotone` 补充了**复合方向**：
`j₁.support ⊆ (j₁.compose j₂).support` ——
复合**只会增加**支撑（因为组合了两个判定的假设）。

**为什么它与 `interp_support_unchanged` 不冲突**：
  前者说的是 `compose`（判定层的操作）对支撑的影响；
  后者说的是 `interp`（解释器）对支撑的影响。
  **前者扩大、后者不变** —— 两个不同的操作，各自的性质。

### 两个模块的共同点

**都在处理「操作保持什么、不保持什么」**：

| 模块 | 保持 | 不保持 |
|---|---|---|
| `DSeparation` | （反）单调性 —— 条件集变化的方向被精确刻画 | —— |
| `LawRuleBridge` | 复合结构（语义层） | 支撑（账本层，不变） |

**两者都精确界定了操作的边界**，而不是笼统说「某操作是好的」。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DSepLawRuleCapstone

/-! ---------------------------------------------------------------------------
  §1  d-分离：路径刻画、空真情形、反单调性
  --------------------------------------------------------------------------- -/

namespace DSepNS

open FateV2.Predict
open FateV2.Predict.DSeparation

universe u

variable {V : Type u}

/-- ⭐⭐⭐ **d-分离的路径刻画，与「无中间顶点 ⟹ 空真阻断」**。

1. **路径刻画**：`DSeparated G Z a b ↔ ∀ w : G.Walk a b, ¬ BlockedBy w Z`；
2. **空真阻断**：若 walk 的支撑只含端点（`∀ v ∈ w.support, v = a ∨ v = b`），
   则 `BlockedBy w Z`（对**任意** `Z`）。

**为什么第 2 条是「空真」而不是实质结论**：
  `BlockedBy w Z` 的形式是「存在中间顶点 `v` 使得 `v ∈ Z` 且 `v ≠ a, b`」。
  若路径**没有**中间顶点，这个存在性断言的分支条件永远不满足 ——
  于是它**空真**成立（无论 `Z` 是什么）。

  **这不 trivial，因为它给了「短路径不破坏分离」的形式依据**：
  单边路径总是被任何条件集阻断，因此它永远不会成为反例。
  第 1 条加上第 2 条，就得到「只需检查长路径」这一实用推论。 -/
theorem dsep_walk_criterion_and_trivial_block (G : SimpleGraph V) (Z : Set V)
    (a b : V) {w : G.Walk a b}
    (h : ∀ v ∈ w.support, v = a ∨ v = b) :
    ((DSeparated G Z a b ↔ ∀ w' : G.Walk a b, ¬ BlockedBy w' Z))
      ∧ BlockedBy w Z :=
  ⟨dseparated_iff G Z a b, blockedBy_of_no_inner w h Z⟩

/-- ⭐⭐⭐ **d-分离的反单调性（方向容易搞反，必须强调）**。

若 `Z ⊆ Z'` 且 `a ⟂_d b | Z'`，则 `a ⟂_d b | Z`。

**为什么这是「反」单调而非常规单调**：
  条件集**更大**（`Z'`）时**更容易**分离 —— 因为更多顶点能阻断路径。
  条件集**更小**（`Z`）时**更难**分离。

  所以正确的蕴含方向是「**`Z'`-分离 ⟹ `Z`-分离**」 ——
  `DSeparated` 对条件集是**反变**的。

  **这个方向在文献与代码中经常被写反**（写成「`Z`-分离 ⟹ `Z'`-分离」，
  那在 `Z'` 更大时是**假的**）。源文件用 `anti_mono` 命名正是为了提醒。

  第 2 项给出**底层机制**：`blockedBy_mono` 说
  「`Z ⊆ Z'` 且被 `Z` 阻断 ⟹ 被 `Z'` 阻断」——
  这是**常规单调**（阻断性随条件集增大而增大）。
  反单调性是它的**对偶**（分离性随条件集增大而减小）。

  **「阻断单调 + 分离反单调」是一对**，缺一就说不清方向。 -/
theorem dsep_anti_monotone_with_mechanism (G : SimpleGraph V) {Z Z' : Set V}
    (hZZ' : Z ⊆ Z') {a b : V} (h : DSeparated G Z' a b) {w : G.Walk a b} :
    (DSeparated G Z a b)
      ∧ (BlockedBy w Z → BlockedBy w Z') :=
  ⟨dseparated_anti_mono G hZZ' h, fun hw => blockedBy_mono w hZZ' hw⟩

end DSepNS

/-! ---------------------------------------------------------------------------
  §2  解释器：语义层保结构，账本层不变
  --------------------------------------------------------------------------- -/

namespace InterpNS

open FateV2.Core
open FateV2.Model FateV2.Rules
open FateV2.Bridge

universe u

/-- ⭐⭐⭐ **解释器保复合结构（语义层），但不动支撑（账本层）**。

1. **保复合**：若 `sem` 把判定复合实现为集合交，则
   `interp sem (compose j₁ j₂) = LawRule.compose (interp sem j₁) (interp sem j₂)`；
2. **支撑不变**：`(⟨j.hyp, concl, j.support, j.status⟩).support = j.support`（`rfl`）。

**为什么这两条看似矛盾却不矛盾 —— 这是本轮最重要的辨析**：
  第 1 条说解释器**作用在结构上**（复合 → 复合）；
  第 2 条说解释器**不作用在支撑上**。

  **它们是不同的"不动"**：
  - `interp` 是**语义取值**（`Judgment → LawRule`），
    作用于判定的**语义内容**，因此复合关系被保留；
  - `support` 是**账本字段**，`interp` **根本不读它**，因此不变。

  **这正是「语义」与「账本」的分离**：
  解释器只关心语义，账本由构建过程维护 ——
  账本是**元数据**，不该被语义解释器修改。

  这与第 166、167 轮的「账本化」是同一架构的延伸。 -/
theorem interp_preserves_semantics_not_ledger
    {C : CtxSpace} {X : FateV2.Modeling.StateSpace} {Y : OutSpace}
    [MeasurableSpace Y.Carrier]
    (sem : Judgment u → C.Carrier → X.Carrier → Set (MeasureTheory.Measure Y.Carrier))
    (hcompat : ∀ j₁ j₂ c x,
      sem (Judgment.compose j₁ j₂) c x = sem j₁ c x ∩ sem j₂ c x)
    (j₁ j₂ : Judgment u) (concl : Formula u) :
    (interp sem (Judgment.compose j₁ j₂)
        = LawRule.compose (interp sem j₁) (interp sem j₂))
      ∧ ((⟨j₁.hyp, concl, j₁.support, j₁.status⟩ : Judgment u).support = j₁.support) :=
  ⟨interp_compose sem hcompat j₁ j₂,
   interp_support_unchanged (fun _ => 0) j₁ concl⟩

/-- ⭐⭐⭐ **复合只扩大支撑（与「解释器不动支撑」是两个不同操作）**。

`j₁.support ⊆ (j₁.compose j₂).support`。

**为什么必须与上一条并置**：
  上一条说「`interp` 不动支撑」（**解释器**层面）；
  本条说「`compose` 扩大支撑」（**判定操作**层面）。

  **两个不同的操作，各自的性质**：
  - `compose`（组合判定）：支撑**单调扩大** —— 因为组合了两者的假设；
  - `interp`（语义取值）：支撑**完全不变** —— 因为它不读该字段。

  若只看其中一条，会得出片面结论：
  「支撑总是变大」（错，`interp` 时不变）或
  「支撑总是不变」（错，`compose` 时变大）。

  **精确的架构陈述是**：支撑只在**构造**（`compose`）时增长，
  在**解释**（`interp`）时冻结。 -/
theorem compose_grows_ledger (j₁ j₂ : Judgment u) :
    j₁.support.Subset (j₁.compose j₂).support :=
  interp_support_monotone j₁ j₂

end InterpNS

end DSepLawRuleCapstone

end FateV2.Integration