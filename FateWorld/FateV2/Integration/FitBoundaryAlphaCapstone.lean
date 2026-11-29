import FateWorld.FateV2.Error.FitBoundaryLowerBoundConsumer
import FateWorld.FateV2.Rules.AlphaDataToPartition

/-!
# Integration · Error/Rules · 两条路线的对照证明，alphaCell 的等价关系结构

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.FitBoundaryLowerBoundConsumer` | 15 | 拟合边界下界的**两条路线**及其对照 |
| `Rules.AlphaDataToPartition` | 15 | `alphaCell` 构成等价关系与连通划分 |

## 消费的定理

`Error.FitBoundaryLowerBoundConsumer`（namespace `FateV2.Error.FitBoundaryLowerBoundConsumer`）：
- `fitBoundary_iff_weak_and_isMinOn_consumed`  边界 = 弱边界 ∧ 最小点
- `boundarySet_singleton_consumed`  严格凸 ⟹ 边界集是**单点**
- `minOn_route_works_strictConvex_route_does_not`  **两条路线的成败对照**

`Rules.AlphaDataToPartition`（namespace `FateV2.Rules.AlphaData`）：
- `alphaCell_symm` / `alphaCell_trans`  `alphaCell` 的对称与传递
- `alphaCell_eq_ker`  `alphaCell` 就是 `ker(alpha)` 的类
- `alphaCell_range_isConnectedPartition`  像集构成**连通划分**

## 组合的实质

### 主题 A：两条路线的成败对照 —— 精确的方向性结论

`minOn_route_works_strictConvex_route_does_not` 是一条**合取**：
1. **`IsMinOn` 路线成立**：`IsWeakBoundary` + `IsMinOn` ⟹ `∀ γ', σ ≤ W.err γ'`
   （即 `σ` 是全称下界）；
2. **严格凸路线**不成立：即使 `W.err γ = σ` 且 `σ` 唯一取到，
   **也推不出** `∀ γ', σ ≤ W.err γ'`。

**为什么这是一条特别有价值的定理**：
  它**不是**「某定理成立」或「某定理不成立」，
  而是**在同一陈述里并置两个路线的成败**。

  **这消除了任何歧义**：
  - 若只给第 1 条，读者会以为「下界总可以这样得到」；
  - 若只给第 2 条的否定，读者会以为「下界无法得到」。

  合起来才是精确结论：**下界必须走 `IsMinOn` 路线；
  严格凸只给唯一性，不给下界。**

**`fitBoundary_iff_weak_and_isMinOn_consumed` 揭示了为什么**：
  它是 `iff` —— `IsFitBoundary` **恰好等于**「弱边界 ∧ `IsMinOn`」。
  即：`IsMinOn` 是**定义性**的一部分，而严格凸不是。

**`boundarySet_singleton_consumed` 界定了严格凸的**真实**作用**：
严格凸 + 边界 ⟹ 边界集是**单点**（`{γ}`）。
即：**严格凸给"唯一性"，但不给"下界"** ——
这两件事被清楚地分开了。

### 主题 B：`alphaCell` 是一个等价关系，其像集是**连通划分**

`alphaCell_symm` / `alphaCell_trans`：对称与传递。
（自反由 `alphaCell_mem_self` 给出，同文件。）

`alphaCell_eq_ker`：`e' ∈ alphaCell D e ↔ (Setoid.ker D.alpha).r e' e`。
**这是语义刻画**：块**就是** `alpha` 的核等价类。

`alphaCell_range_isConnectedPartition`：像集构成 `IsConnectedPartition`
（非空、两两不交、覆盖）。

**为什么这几条必须并置**：
  - 前三者（自反/对称/传递）说明 `alphaCell` 是**等价关系**；
  - 第 4 条（`eq_ker`）说明它是**哪个**等价关系（`ker alpha`）；
  - 第 5 条（`isConnectedPartition`）说明它的像集是**合法划分**。

  **三者缺一不可**：
  - 只知是等价关系 ⟹ 不知道它是哪个；
  - 只知是 `ker alpha` ⟹ 不知道它能给出划分；
  - 只知是划分 ⟹ 不知道它的代数来源。

  **«等价关系 → 具体刻画 → 划分» 这条链是「商结构」的标准三段式。**

**这与第 172 轮 `LawRuleIR` 的「往返保真」形成对照**：
  那里问「编码是否无损」；
  这里问「块结构是否合法」。
  **两者都是「表示层」的核心性质，但方向不同** ——
  一个是「能否恢复原对象」，一个是「是否构成合法商」。

### 两个模块的共同点

**都在做「两条路线/两个层次的精确对照」**：

| 模块 | 对照 |
|---|---|
| `FitBoundaryLowerBoundConsumer` | `IsMinOn` 路线**成功** vs 严格凸路线**失败** |
| `AlphaDataToPartition` | 等价关系 / 核刻画 / 划分 —— **同一结构的三个层次** |

**前者是"成败对照"，后者是"层次对照"。**

**两者都拒绝模糊表述**：
不写「严格凸有助于确定下界」这类含糊话，
而是**精确到「它能给唯一性，不能给下界」**。

**这是本项目证明工程最重要的品质：宁可给出带限定的精确陈述，
也不给听起来更好但含糊的断言。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FitBoundaryAlphaCapstone

/-! ---------------------------------------------------------------------------
  §1  两条路线的成败对照
  --------------------------------------------------------------------------- -/

namespace FitNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Error.Core
open Set
open FateV2.Error.FitBoundaryLowerBoundConsumer

/-- ⭐⭐⭐ **边界的两分量刻画，与严格凸的**真实**作用（只给唯一性）**。

1. **定义性刻画**：`IsFitBoundary W σ γ ↔
   (IsWeakBoundary W σ γ ∧ IsMinOn (fun x => W.err x) univ γ)`
   —— 边界**恰好**是「弱边界 ∧ 最小点」；
2. **严格凸的作用**：严格凸 + 边界 ⟹ `FitBoundarySet W σ = {γ}`
   —— 峰值集是**单点**。

**为什么这两条并置才看清严格凸的地位**：
  第 1 条说明 `IsMinOn` 是**定义性**的一部分 ——
  它**必然**参与边界。
  第 2 条说明严格凸的作用是**唯一性**（峰值集单点），
  而**不是**下界。

  **即：严格凸给「在哪里」，`IsMinOn` 给「有多低」。**
  这两件事被定义结构清楚地分开了。

  若只看到「严格凸很有用」，会误以为它能替代 `IsMinOn` 路线 ——
  下一条定理证明它**不能**。 -/
theorem boundary_components_and_convex_role (W : ErrProfileWeak) (sigma gamma : ℝ)
    (hcvx : StrictConvexOn ℝ (univ : Set ℝ) (fun x => W.err x))
    (hb : IsFitBoundary W sigma gamma) :
    ((IsFitBoundary W sigma gamma ↔
        (FitBoundaryLowerBound.IsWeakBoundary W sigma gamma
          ∧ IsMinOn (fun x => W.err x) univ gamma))
      ∧ (FitBoundarySet W sigma = {gamma})) :=
  ⟨fitBoundary_iff_weak_and_isMinOn_consumed W sigma gamma,
   boundarySet_singleton_consumed W sigma gamma hcvx hb⟩

/-- ⭐⭐⭐ **两条路线的成败在同一陈述里并置（本模块最有价值的一条）**。

1. **`IsMinOn` 路线成立**：
   `IsWeakBoundary W σ γ` 与 `IsMinOn (fun x => W.err x) univ γ`
   一起**推出** `∀ γ', σ ≤ W.err γ'`（`σ` 是全称下界）；
2. **严格凸路线**不成立：
   即使 `W.err γ = σ` 且 `σ` 唯一取到，
   **也推不出** `∀ γ', σ ≤ W.err γ'`。

**为什么这种「成败并置」比单条定理更有价值**：
  若只给第 1 条 ⟹ 读者会以为「下界总可以这样得到」；
  若只给第 2 条的否定 ⟹ 读者会以为「下界无法得到」。

  **合起来才是精确结论**：
  **下界必须走 `IsMinOn` 路线；严格凸只给唯一性，不给下界。**

  这消除了任何歧义 —— 读者不必猜测「严格凸是否有帮助」，
  答案在**同一条定理**里：有帮助（唯一性），但**不解决**这个问题（下界）。 -/
theorem two_routes_contrasted :
    (∀ (W : ErrProfileWeak) (sigma gamma : ℝ),
        FitBoundaryLowerBound.IsWeakBoundary W sigma gamma
          → IsMinOn (fun x => W.err x) univ gamma
          → ∀ gamma', sigma ≤ W.err gamma')
      ∧ (¬ (∀ (W : ErrProfileWeak) (sigma gamma : ℝ),
            StrictConvexOn ℝ (univ : Set ℝ) (fun x => W.err x)
              → W.err gamma = sigma
              → (∀ gamma', W.err gamma' = sigma → gamma' = gamma)
              → ∀ gamma', sigma ≤ W.err gamma')) :=
  minOn_route_works_strictConvex_route_does_not

end FitNS

/-! ---------------------------------------------------------------------------
  §2  alphaCell：等价关系 → 核刻画 → 连通划分
  --------------------------------------------------------------------------- -/

namespace AlphaNS

open FateV2.Model
open FateV2.Modeling
open Set
open FateV2.Rules
open FateV2.Rules.AlphaData

universe u

/-- ⭐⭐⭐ **`alphaCell` 是等价关系，且恰是 `ker alpha` 的类**。

1. **对称**：`e' ∈ alphaCell D e ⟹ e ∈ alphaCell D e'`；
2. **传递**：`e'' ∈ alphaCell D e'` 与 `e' ∈ alphaCell D e`
   ⟹ `e'' ∈ alphaCell D e`；
3. **语义刻画**：`e' ∈ alphaCell D e ↔ (Setoid.ker D.alpha).r e' e`。

**为什么这三条必须并置 —— 「等价关系 → 具体刻画」这条链**：
  第 1、2 条（配合同文件的自反）说明 `alphaCell` 是**等价关系**；
  第 3 条说明它是**哪个**等价关系 —— `alpha` 的核。

  **只知是等价关系 ⟹ 不知道它是哪个**（可能是任意的）；
  **只知是 `ker alpha` ⟹ 不知道块结构是否合法**（需要下一条）。
  **两者合起来**才能说「块就是 `alpha` 的不可区分类」。

  第 3 条的结论是 `Iff.rfl` —— 说明这不是「碰巧相等」，
  而是**定义上就是**核关系。 -/
theorem alphacell_equivalence_and_kernel (D : AlphaData E M) {e e' e'' : E.Carrier}
    (h : e' ∈ alphaCell D e) (h₁ : e'' ∈ alphaCell D e') (h₂ : e' ∈ alphaCell D e) :
    ((e ∈ alphaCell D e') ∧ (e'' ∈ alphaCell D e)
      ∧ (e' ∈ alphaCell D e ↔ (Setoid.ker D.alpha).r e' e)) :=
  ⟨alphaCell_symm D h, alphaCell_trans D h₁ h₂, alphaCell_eq_ker D e e'⟩

/-- ⭐⭐⭐ **像集构成连通划分 —— 商结构的标准三段式收尾**。

`KNNComponents.IsConnectedPartition (Set.range (alphaCell D))`
（非空、两两不交、覆盖）。

**为什么这条是「三段式」的最后一环**：
  前一条给出「等价关系 + 核刻画」；
  本条给出「像集是**合法划分**」。

  **三者缺一不可**：
  - 只知是等价关系 ⟹ 不知道它是哪个（可能是任意的）；
  - 只知是 `ker alpha` ⟹ 不知道它能给出划分；
  - 只知是划分 ⟹ 不知道它的代数来源（`alpha` 的核）。

  **«等价关系 → 具体刻画 → 划分» 是「商结构」的标准三段式。**

  与第 172 轮 `LawRuleIR` 的「往返保真」形成对照：
  那里问「编码是否无损」；这里问「块结构是否合法」。
  **两者都是「表示层」的核心性质，方向不同**。 -/
theorem alphacell_gives_partition (D : AlphaData E M) :
    KNNComponents.IsConnectedPartition
      (Set.range (alphaCell (E := E) (M := M) D)) :=
  alphaCell_range_isConnectedPartition D

end AlphaNS

end FitBoundaryAlphaCapstone

end FateV2.Integration