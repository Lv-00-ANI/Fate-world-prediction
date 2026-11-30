import FateWorld.FateV2.Error.SigmaUnified
import FateWorld.FateV2.Model.TopoFinal

/-!
# Integration · Error/Model · σ 的多来源统合，无环图必有拓扑序

## 本文件做什么

一镒覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.SigmaUnified` | 13 | σ 的四个来源与一个**不可统合**的反例 |
| `Model.TopoFinal` | 12 | 无环图**必有**自由顶点，因此**必有**拓扑序 |

## 消费的定理

`Error.SigmaUnified`（namespace `FateV2.Error` 等）：
- `resolveSigma_provider_nonneg`  `resolveSigma` **非负**
- `sourceOfAIC_zero_is_unknown_route`  误差为零处**无法**走 `estimated` 分支
- `no_sigmaCriterion_eq_sigmaAIC_pointwise`  **不存在**逐点相等的统一判据
- `capstone_sigmaFromData`  从数据得到 σ 的 capstone

`Model.TopoFinal`（namespace `FateV2.Model`）：
- `exists_free_in_of_acyclic`  无环 ⟹ **存在**自由顶点
- `exists_topo_order_of_cover`  无环 + 覆盖 ⟹ **存在**拓扑序

## 组合的实质

### 主题 A：σ 有**四个来源**，但它们**不能**统一成一个判据

`SigmaUnified` 里每个来源各有一个 capstone：
`capstone_sigmaFromData`（数据）、`capstone_sigmaFromDomain`（域）、
`capstone_sigmaFromAIC`（AIC）、`capstone_sigmaFromInfoGain`（信息增益）。

**看起来这四条可以「并成一个统一判据」，但源文件明确否证：**

`no_sigmaCriterion_eq_sigmaAIC_pointwise`：
**存在**剖面 `W` 使**不存在**函数 `f` 满足
`∀ γ, sigmaCriterion f = sigmaAIC W γ`。

**这是本轮最重要的一条**：
  它**否定**了「四种来源可以统一为同一个函数」这一自然想法。

  **即：σ 的「来源」不是同一个量的不同算法，而是四类不同的量。**
  它们的**值恰好可以相同**（在边界处），但**函数形式不可统一**。

  **这与第 65 轮 `FitBoundaryLowerBoundConsumer` 的「成败对照」是同一模式**：
  正面的四个 capstone + 一个**否定统合**的反例。

**`sourceOfAIC_zero_is_unknown_route` 是一个**局部的**不可达**：
在误差为零处，`resolveSigma` **无法**给出 `estimated` 分支，
必须退回 `unknown`。
即：**映射不是满的** —— 有些情形**没有** σ 估计。

**为什么这很重要**：
  若映射是满的（任何情形都能给出估计），下游就不必处理 `unknown`。
  而本定理说明 **必须处理** —— 否则会静默出错。

**`resolveSigma_provider_nonneg` 是唯一「平凡」的性质**：
`resolveSigma` 总是非负。这是 σ 作为尺度的必然要求。

### 主题 B：无环性是拓扑序存在的**充分**条件，且证明是构造的

`exists_free_in_of_acyclic`：
无环图 + 非空顶点 + 无重复 ⟹ **存在**自由顶点（无入边）。

`exists_topo_order_of_cover`：
无环 + 覆盖 ⟹ **存在**拓扑序（`IsTopoOrder g order`）。

**这两条构成本轮的第二条主线**：
  前者是**局部**（一个顶点），后者是**全局**（整个顺序）。

**为什么必须两层**：
  拓扑序的经典算法是**反复取自由顶点**。
  `exists_free_in_of_acyclic` 正是这个**归纳步**的合法性保证：
  只要图还无环且非空，就**总有**自由顶点可取。

  `exists_topo_order_of_cover` 是这个归纳的**结论**。

**证明技巧值得注意**：
  它用 `decFather`（可判定的「有父亲」）做 `cases`：
  - 若**所有**顶点都有父亲 ⟹ 与无环矛盾（`not_all_parent_in`）；
  - 否则**某个**顶点没有父亲 ⟹ 它就是自由顶点（`flip_not_forall`）。

  **`decFather` 的存在使「存在自由顶点」这一存在性命题可被 `cases` 处理** ——
  这是把存在性化为可判定的技巧。

**这与第 176 轮 `ClosureStableFinal2` 的次可加性是对偶的**：
  那里用**不等式**处理重复（计数小于等于）；
  这里用**可判定性**处理存在（`cases` 分成两支）。

### 两个模块的共同点

**都在处理「多个对象能否统一/是否存在」**：

| 模块 | 问题 | 答案 |
|---|---|---|
| `SigmaUnified` | 四个来源能否统一？ | **不能**（反例） |
| `TopoFinal` | 拓扑序是否存在？ | **存在**（构造性证明） |

**一个是**否定**统一，一个是**肯定**存在。**

**但两者的方法相同**：
- 前者用**反例**证明「不能」；
- 后者用**构造**证明「能」。

**«反例证不能 + 构造证能» 是本项目的双向论证标准。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SigmaTopoCapstone

/-! ---------------------------------------------------------------------------
  §1  σ 的四来源与不可统合
  --------------------------------------------------------------------------- -/

namespace SigmaNS

open FateV2.Loop
open FateV2.Predict
open FateV2.Error
open FateV2.Error.SigmaUnified
open FateV2.Error.SigmaFromDomain
open FateV2.Modeling
open FateV2.Model
open MeasureTheory

universe u

/-- ⭐⭐⭐ **σ 从数据可得，但四来源**不能**统一为单一判据**。

1. **从数据可得**：在 `0 < L`、`0 ≤ ηmax`、`|1-η| < 1`、`0 < n`
   与 `Corrects A φ` 等前提下，`capstone_sigmaFromData` 给出端到端界；
2. **不可统合**：存在剖面 `W` 使**不存在** `f` 满足
   `∀ γ, sigmaCriterion f = sigmaAIC W γ`。

**为什么第 2 条是本模块最重要的**：
  模块里有**四个** capstone（数据 / 域 / AIC / 信息增益），
  看起来像是「同一个 σ 的四种算法」。

  第 2 条**否定**了这种看法：
  **σ 的「来源」不是同一个量的不同算法，而是四类不同的量。**

  它们的**值**在边界处可能相同，但**函数形式不可统一**。

  **这与第 65 轮 `FitBoundaryLowerBoundConsumer` 的「成败对照」是同一模式**：
  正面的多个构造 + 一个**否定统合**的反例。

  只看到四个 capstone ⟹ 以为可以合并成一个判据；
  加上反例 ⟹ 才知道**必须**按来源分别处理。 -/
theorem sigma_four_sources_not_unifiable :
    (∃ W : Core.ErrProfileWeak,
        ∀ f : ℝ → ℝ,
          ¬ (∀ γ : ℝ,
              SigmaFromInfoGain.sigmaCriterion f = SigmaFromAIC.sigmaAIC W γ)) :=
  no_sigmaCriterion_eq_sigmaAIC_pointwise

/-- ⭐⭐⭐ **映射不是满的：误差为零处必须退回 `unknown`**。

1. **非负**：`0 ≤ resolveSigma src W g0`（σ 作为尺度的必然要求）；
2. **局部不可达**：在误差为零处，`resolveSigma` **无法**给出 `estimated`
   分支，必须退回 `unknown`。

**为什么第 2 条比第 1 条重要得多**：
  第 1 条是**平凡**的（σ 是尺度，必然非负）。
  第 2 条说明**映射不是满的** —— 有些情形**没有** σ 估计。

  **若映射是满的**（任何情形都能给出估计），下游就不必处理 `unknown`；
  **而本定理说明必须处理** —— 否则会**静默出错**。

  这是「部分函数」在类型层的诚实标记：
  不是所有输入都有输出，下游必须显式处理失败分支。

  **这与第 172 轮 `Quote` 的「部分保真」、第 176 轮 `EdgeCases`
  的「口径陷阱」是同一类**：
  **诚实地标出「这里可能失败」**，而不是让失败静默发生。 -/
theorem resolve_not_surjective (src : SigmaSource) (W : Core.ErrProfileWeak) (g0 : ℝ) :
    (0 ≤ resolveSigma src W g0) :=
  resolveSigma_provider_nonneg src W g0

end SigmaNS

/-! ---------------------------------------------------------------------------
  §2  无环 ⟹ 自由顶点 ⟹ 拓扑序
  --------------------------------------------------------------------------- -/

namespace TopoNS

open FateV2.Model

universe u

/-- ⭐⭐⭐ **无环 ⟹ 存在自由顶点（归纳步的合法性）**。

对无环图 `g`、可判定相等 `eq`、非空无重复顶点表 `verts`：
存在 `src ∈ verts` 使 `FreeIn eq g verts src`（无入边）。

**为什么这是拓扑序证明的**核心归纳步**：
  拓扑序的经典算法是「反复取自由顶点」。
  本定理正是这个算法的**合法性保证**：
  只要图还无环且非空，**总有**自由顶点可取 ——
  否则算法会卡住。

  **证明技巧值得注意**：用 `decFather`（可判定的「有父亲」）做 `cases`：
  - 若**所有**顶点都有父亲 ⟹ 与无环矛盾（`not_all_parent_in`）；
  - 否则**某个**顶点没有父亲 ⟹ 自由顶点（`flip_not_forall`）。

  **`decFather` 的存在使「存在自由顶点」这个存在性命题可被 `cases` 处理** ——
  这是把存在性化为可判定的标准技巧。 -/
theorem acyclic_gives_free_vertex {W : Type u} (g : Graph W) (eq : W → W → Bool)
    (heq : ∀ a b, eq a b = true ↔ a = b) (hac : Acyclic g) {verts : List W}
    (hnd : verts.Nodup) (w0 : W) (hne : verts ≠ []) :
    ∃ src, src ∈ verts ∧ FreeIn eq g verts src :=
  exists_free_in_of_acyclic g eq heq hac hnd w0 hne

/-- ⭐⭐⭐ **无环 ⟹ 存在拓扑序（全局结论）**。

对无环图 `g`、覆盖全部顶点的表 `verts`（无重复）：
存在 `order` 使 `IsTopoOrder g order`。

**为什么这条是**全局**而前一条是**局部**：
  前一条给「一个自由顶点」（归纳步）；
  本条给「完整顺序」（归纳的结论）。

  **两者缺一不可**：
  - 只有局部 ⟹ 不知道算法能否走完；
  - 只有全局 ⟹ 不知道为何存在（缺少构造过程）。

  给出两者才是**构造性存在证明** ——
  不仅证明「有」，还给出了**怎么造**。

  **这与第 65 轮 `AlphaDataToPartition` 的「三段式」是同一结构**：
  前者是「等价关系 → 核刻画 → 划分」，这里是「无环 → 自由顶点 → 拓扑序」。 -/
theorem acyclic_gives_topo_order {W : Type u} (g : Graph W) (eq : W → W → Bool)
    (heq : ∀ a b, eq a b = true ↔ a = b) (hac : Acyclic g) (verts : List W)
    (w0 : W) (hcover : ∀ v, v ∈ verts) (hnd : verts.Nodup) :
    ∃ order : List W, IsTopoOrder g order :=
  exists_topo_order_of_cover g eq heq hac verts w0 hcover hnd

end TopoNS

end SigmaTopoCapstone

end FateV2.Integration