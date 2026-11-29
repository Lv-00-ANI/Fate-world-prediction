import FateWorld.FateV2.Predict.PearlGlobalMarkov
import FateWorld.FateV2.Error.ErrorGraph

/-!
# Integration · Predict/Error · d-分离的路径化，与门槛判定的双向形式

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.PearlGlobalMarkov` | 21 | d-分离的**路径化归约** |
| `Error.ErrorGraph` | 18 | 误差图的门槛判定（`gateOK`） |

## 消费的定理

`Predict.PearlGlobalMarkov`（namespace `FateV2.Predict.PearlGlobalMarkov`）：
- `dsep_set_iff_pairwise`  集合层 d-分离 = 逐元素 d-分离（`Iff.rfl`）
- `dsep_set_iff_all_walks_blocked`  逐元素 = 所有 walk 被阻断
- `dsep_set_reduced_to_paths`  两者的合成

`Error.ErrorGraph`（namespace `FateV2.Error.ErrGraph`）：
- `E2E.gateOK_iff`  `gateOK ↔ σ₂/2 ≤ ε ≤ 2σ₂`（`0 < σ₂` 时）
- `E2E.not_gateOK_of_undershoot`  低于下界 ⟹ 不合格
- `E2E.not_gateOK_of_overshoot`   高于上界 ⟹ 不合格
- `criterion_pair`  `gateOK ↔ bandLoss σ₂ ε = 0`，`gapOK ↔ bandLoss σ₁ ε = 0`
- `ErrorGraph.ok_iff`  图谱合格 = 端到端合格 ∧ 逐层合格

## 组合的实质

**`PearlGlobalMarkov` 侧是一次「归约的诚实登记」**：
`dsep_set_iff_pairwise` 是 `Iff.rfl` —— 即「集合层 d-分离」
**按定义就是**逐元素 d-分离。源文件明确说这层**「完全没有内容」**。

真正的归约在 `dsep_set_iff_all_walks_blocked`：
它把「不存在**某条** d-连接路径」这个**存在性否定**，
转成「所有 walk 都被阻断」这个**全称断言**。

**为什么这个转化是有内容的**：
`¬ ∃ path, open path` 与 `∀ walk, ¬ open walk` 在经典逻辑下等价，
但**在构造性使用中不同** —— 后者给出**可逐条验证**的方法：
对任意给定的 walk，都能判定它是否 open。
前者只告诉你「不存在」，不给你验证手段。

**`ErrorGraph` 侧是同一个模式的实例**：
`E2E.gateOK_iff` 把 `gateOK`（抽象谓词）化成**区间条件**
`σ₂/2 ≤ ε ≤ 2σ₂`（可 `linarith` 的直接形式）。
而两条 `not_gateOK_of_*` 给出**两个方向的否定** ——
低于下界、高于上界都导致不合格。

**为什么两个 `not_*` 都要**：
  只给下界 ⟹ 以为「只有太小才不合格」；
  只给上界 ⟹ 以为「只有太大才不合格」。
  两条并置才是「**带外必不合格**」的完整陈述。

**`criterion_pair` 把两条判据并置**：
`gateOK` 对应 `bandLoss σ₂ ε = 0`，`gapOK` 对应 `bandLoss σ₁ ε = 0`。
即：**同一个 `bandLoss` 函数，两个不同的尺度**。
这解释了为什么两个判定可以共存而不冲突 —— 它们量的是不同的 `σ`。

**`ErrorGraph.ok_iff` 是逐层与整体的关系**：
`G.OK toReal ↔ G.e2e.gateOK ∧ ∀ L, LayerOK (G.layers L) (toReal L)`。
**这是「局部合格 ⟹ 整体合格」的 iff 形式** ——
不只是在某个方向上蕴含，而是**完全等价**。

## 两个模块的共同方法论

两者都在做同一件事：**把「抽象的合格性」转成「可逐项验证的条件」**。
- d-分离：`¬∃path` → `∀walk, ¬open`（可逐条判）
- 误差图：`gateOK` → 区间条件（可 `linarith` 判）

这是本项目证明风格的**第六种表现**：
**存在性否定 → 全称可验证**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SepGateCapstone

open FateV2.Predict
open FateV2.Predict.CausalDescendant FateV2.Predict.CausalPath
open FateV2.Predict.PearlGlobalMarkov
open FateV2.Error
open FateV2.Error.ErrGraph

universe u

/-! ---------------------------------------------------------------------------
  §1  d-分离：集合层、逐元素层、walk 层
  --------------------------------------------------------------------------- -/

variable {V : Type u}

/-- ⭐⭐ **集合层的 d-分离就是逐元素 d-分离（且这是定义性等价）**。

`(∀ x ∈ X, ∀ y ∈ Y, DSeparatedStd G Z x y) ↔ (∀ x ∈ X, ∀ y ∈ Y, ¬ DConnectedStd G Z x y)`。

**为什么必须诚实说明这是 `Iff.rfl`**：
  源文件明确标注这一层**「完全没有内容」** —— 它只是定义展开。

  本文件把它单列，正是为了**不让读者误以为这里有数学内容**。
  真正的归约在下一条。

  **「诚实登记无内容的部分」本身就是有价值的**：
  若把定义展开与实质定理混在一起陈述，读者会高估这一层的分量。 -/
theorem dsep_set_is_pairwise (G : CausalDirection.CausalGraph V) (Z X Y : Set V) :
    (∀ x ∈ X, ∀ y ∈ Y, DSeparatedStd G Z x y)
      ↔ (∀ x ∈ X, ∀ y ∈ Y, ¬ DConnectedStd G Z x y) :=
  dsep_set_iff_pairwise G Z X Y

/-- ⭐⭐⭐ **实质归约：从「不存在路径」到「所有 walk 被阻断」**。

`(∀ x ∈ X, ∀ y ∈ Y, DSeparatedStd G Z x y)` **⟺**
`(∀ x ∈ X, ∀ y ∈ Y, ∀ w : DWalk G x y, ¬ DOpen' G Z w)`。

**为什么这条**有**内容（与上一条对比）**：
  左边是「不存在 d-连接路径」（**存在性否定**）；
  右边是「所有 walk 都不 open」（**全称可验证**）。

  两者在经典逻辑下等价，但**在使用中不同**：
  右边给出**逐条验证**的方法 —— 给定任意 `w`，都能判定 `¬ DOpen' G Z w`。
  左边只说「不存在」，不提供验证手段。

  **这是「抽象断言 → 可操作判据」的转化**，与第 42 轮
  `sigma_of_split`（分解存在 → 开方公式）是同一类型。 -/
theorem dsep_reduced_to_walks (G : CausalDirection.CausalGraph V) (Z X Y : Set V) :
    (∀ x ∈ X, ∀ y ∈ Y, DSeparatedStd G Z x y)
      ↔ (∀ x ∈ X, ∀ y ∈ Y, ∀ w : DWalk G x y, ¬ DOpen' G Z w) :=
  dsep_set_reduced_to_paths G Z X Y

/-! ---------------------------------------------------------------------------
  §2  门槛判定：充要条件与两个方向的否定
  --------------------------------------------------------------------------- -/

/-- ⭐⭐⭐ **门槛判定的充要形式，与两个方向的否定**。

1. **充要**（`0 < σ₂` 时）：`gateOK ↔ σ₂/2 ≤ ε ≤ 2σ₂`；
2. **低于下界 ⟹ 不合格**：`ε < σ₂/2 ⟹ ¬ gateOK`；
3. **高于上界 ⟹ 不合格**：`2σ₂ < ε ⟹ ¬ gateOK`。

**为什么三条必须并置**：
  第 1 条是**充要刻画**（把抽象谓词化成区间条件）；
  第 2、3 条给出**两个方向的否定**。

  只给第 1 条，读者需要自己做「带外 ⟹ 不合格」的推理；
  只给第 2 或第 3 条之一，会以为**只有**那一侧会失败。

  三条合起来才是「**带内合格、带外必不合格**」的完整逻辑。 -/
theorem gate_iff_and_two_negations {e : E2E} (h : 0 < e.sigma2) :
    ((e.gateOK ↔ e.sigma2 / 2 ≤ e.eps ∧ e.eps ≤ 2 * e.sigma2)
      ∧ (e.eps < e.sigma2 / 2 → ¬ e.gateOK)
      ∧ (2 * e.sigma2 < e.eps → ¬ e.gateOK)) :=
  ⟨E2E.gateOK_iff h, fun hu => E2E.not_gateOK_of_undershoot hu,
   fun ho => E2E.not_gateOK_of_overshoot ho⟩

/-- ⭐⭐⭐ **两条判据共用同一个损失函数，只是尺度不同**。

`(gateOK ↔ bandLoss σ₂ ε = 0) ∧ (gapOK ↔ bandLoss σ₁ ε = 0)`。

**为什么这条解释了一个可能的困惑**：
  `gateOK` 与 `gapOK` 是**两个不同的合格判定**，但它们**不冲突** ——
  因为它们用的是**同一个 `bandLoss` 函数**，只是代入**不同的尺度**
  （端到端用 `σ₂`，间隙用 `σ₁`）。

  只看到「两个判定并存」会以为它们互相矛盾或需要协调；
  看到这条才知道它们是**同一个判据在两个尺度上的实例化**。 -/
theorem two_criteria_same_loss (e : E2E) :
    (e.gateOK ↔ ScoreK.bandLoss e.sigma2 e.eps = 0)
      ∧ (e.gapOK ↔ ScoreK.bandLoss e.sigma1 e.eps = 0) :=
  criterion_pair e

/-- ⭐⭐⭐ **局部合格与整体合格完全等价（iff，不只是蕴含）**。

`G.OK toReal ↔ G.e2e.gateOK ∧ ∀ L, LayerOK (G.layers L) (toReal L)`。

**为什么这个 `iff` 比单向蕴含强得多**：
  单向「端到端 + 逐层 ⟹ 整体」只说明**充分**条件；
  反向「整体 ⟹ 端到端 且 逐层」说明**整体合格不会遗漏任何一层**。

  合起来才是「**整体合格 = 各部分合格之和**」这一精确陈述 ——
  没有隐藏的、未被检查的合格性来源。

  **这是「组合性」的最强形式**：
  若只有单向，读者会怀疑「整体合格是否还要求别的」；
  `iff` 排除了这种可能。 -/
theorem graph_ok_decomposes (G : ErrorGraph) (toReal : ∀ L, (G.layers L).space → ℝ) :
    (G.OK toReal ↔ G.e2e.gateOK ∧ ∀ L, LayerOK (G.layers L) (toReal L)) :=
  ErrorGraph.ok_iff G toReal

end SepGateCapstone

end FateV2.Integration