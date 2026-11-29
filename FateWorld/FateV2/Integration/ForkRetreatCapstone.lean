import FateWorld.FateV2.Predict.T1A2CI3
import FateWorld.FateV2.Predict.RetreatPlan

/-!
# Integration · Predict · 因子分解的完整包，与「退守方案」的等价性

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.T1A2CI3` | 10 | 三元 fork 图的**因子分解完整包** |
| `Predict.RetreatPlan` | 8 | 「退守方案」与「中间地带为空」的等价 |

## 消费的定理

`Predict.T1A2CI3`（namespace `FateV2.Predict.T1A2CI3`）：
- `fork_full_package`  **完整包**：分解 + 读集 + 正性 + 乘积式 + `p > 0`
- `fork_product_and_readsets`  乘积式 + 三条**具体读集**

`Predict.RetreatPlan`（namespace `FateV2.Predict.RetreatPlan`）：
- `middleZone_empty_iff_injective`  `MiddleZoneEmpty ↔ Injective`
- `lost_coordinate_breaks_retreat`  有折叠 ⟹ 中间地带非空
- `q33_retreat_plan`  中间地带为空 ⟹ `FibersSingleton ∧ Injective`（两项并置）
- `q33_retreat_iff_empty`  `MiddleZoneEmpty ↔ FibersSingleton`

## 组合的实质

### 主题 A：因子分解的「完整包」

`fork_full_package` 一次给出**四件事**：
1. 存在可分解的因子 `π`；
2. 每个因子**只读**自己所需的坐标（`ReadsOnlyOn`）；
3. 每个因子在每点**严格正**；
4. 乘积式 `p x = (π 0 · π 2) · π 1`，且由此 `p x > 0`。

**为什么这是「包」而不是单条定理**：
  下游若要使用因子分解，通常需要**同时**拿到
  因子存在、读集受限、正性（用于除法/对数）、乘积式。
  源文件把它们打成一个合取，正是为了避免下游分四次引用。

**`fork_product_and_readsets` 把 `ReadsOnlyOn` 具体化**：
把抽象的「只读自己所需的坐标」变成三条**具体集合**：
`π 0` 只读 `{0,1}`、`π 1` 只读 `{1,2}`、`π 2` 只读 `{2}`。
**这三条恰好对应 fork 图的边结构** —— 是因子分解的**结构证据**。

### 主题 B：「退守方案」是前件的重述（不是额外假设）

`middleZone_empty_iff_injective` 把领域概念 `MiddleZoneEmpty`
翻译成分析概念 `Function.Injective`。

`q33_retreat_iff_empty` 则给出 `MiddleZoneEmpty ↔ FibersSingleton`。

**源文件的自我披露非常关键**：
> 「退守方案的有效性**精确等价于**前件，**故它不是额外假设，是前件的重述**」

**这是「诚实登记」的又一例**（前几轮已见：`Construction` 的 `combine_no_faith`、
`PearlGlobalMarkov` 的 `Iff.rfl` 层）：
作者明确声明某条定理**不提供新信息**，只是把已有前提换个说法。

**为什么这种披露有价值**：
  若不加说明，读者会以为「退守方案」是一个**新的假设**，
  进而误以为它需要额外论证或额外证据。
  实际它等价于前件，因此**不增加任何承诺**。

**`lost_coordinate_breaks_retreat` 给出反方向的具体机制**：
若存在两个不同 `s t` 使 `Phi s = Phi t`（**坐标丢失**），
则中间地带**非空**，退守方案**不成立**。
这把「等价」具体化为「什么会破坏它」。

## 两个模块的共同点

**它们都在「打包」**：
- A：把因子分解的四项性质打成一个合取；
- B：把「退守方案」与前件的关系明确为等价，从而**不必**重新论证。

**这是本项目证明工程的两种「减少下游负担」的做法**：
1. 把常一起用的结论打成包（A）；
2. 明确声明某结论等价于已有前提，不必当成新假设（B）。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ForkRetreatCapstone

/-! ---------------------------------------------------------------------------
  §1  三元 fork：因子分解的完整包与具体读集
  --------------------------------------------------------------------------- -/

namespace ForkNS

open FateV2.Modeling
open Finset
open FateV2.Predict.T1A2
open FateV2.Predict.T1A2CI
open FateV2.Predict.T1A2Substance
open FateV2.Predict.T1A2CI3

/-- ⭐⭐⭐ **因子分解的完整包**。

若 `p` 沿 `forkDAG` 因子化，则对任意 `x` 存在 `π` 使：
1. **读集受限**：`∀ v, ReadsOnlyOn (insert v (forkDAG.parents v)) (π v)`；
2. **严格正**：`∀ v x, 0 < π v x`；
3. **乘积式**：`p x = (π 0 x * π 2 x) * π 1 x`；
4. **整体正**：`0 < p x`（由 2、3 推出）。

**为什么必须打包 —— 下游的典型需求**：
  使用因子分解时，通常**同时**需要：
  - 因子存在（不然无从下手）；
  - 正性（用于除法、对数、概率论证）；
  - 乘积式（用于代入计算）。

  若分四次引用，下游每处都要重新 `obtain` 并处理局部性；
  打包后一次引用即可。

  ⚠ 注意第 4 项是第 2+3 项的**推论**（源文件用 `positivity` 得到），
  但它的形式（`0 < p x`）比「三因子皆正」更直接可用。 -/
theorem fork_package (p : (Fin 3 → Bool) → ℝ)
    (h : FactorizesOn forkDAG p) (x : Fin 3 → Bool) :
    ∃ π : Fin 3 → (Fin 3 → Bool) → ℝ,
      (∀ v, ReadsOnlyOn (insert v (forkDAG.parents v)) (π v))
        ∧ (∀ v x', 0 < π v x')
        ∧ (p x = (π 0 x * π 2 x) * π 1 x)
        ∧ (0 < p x) :=
  fork_full_package p h x

/-- ⭐⭐⭐ **读集的具体化：三条集合恰对应 fork 图的边结构**。

若 `p` 沿 `forkDAG` 因子化，则存在 `π` 使：
1. `ReadsOnlyOn {0,1} (π 0)`；
2. `ReadsOnlyOn {1,2} (π 1)`；
3. `ReadsOnlyOn {2} (π 2)`；
4. 各因子严格正；
5. 乘积式成立。

**为什么这条比上一条更有用**：
  上一条的读集形式是 `insert v (forkDAG.parents v)` —— 需要展开
  `forkDAG.parents` 才知道具体是哪些坐标。

  本条给出**字面集合** `{0,1}`、`{1,2}`、`{2}`，可以直接用于
  「某个因子不依赖某个坐标」的推理 —— 这正是**结构证据**：
  `π 0` 不读 `2`、`π 2` 不读 `0,1`。

  **「抽象形式 → 具体集合」是常见的实用化步骤**
  （第 42 轮 `sigma_of_split`、第 160 轮 `dsep_reduced_to_walks` 同类型）。 -/
theorem fork_readsets_concrete (p : (Fin 3 → Bool) → ℝ)
    (h : FactorizesOn forkDAG p) (x : Fin 3 → Bool) :
    ∃ π : Fin 3 → (Fin 3 → Bool) → ℝ,
      (ReadsOnlyOn {0, 1} (π 0) ∧ ReadsOnlyOn {1, 2} (π 1) ∧ ReadsOnlyOn {2} (π 2))
        ∧ (∀ v x', 0 < π v x')
        ∧ (p x = (π 0 x * π 2 x) * π 1 x) :=
  fork_product_and_readsets p h x

end ForkNS

/-! ---------------------------------------------------------------------------
  §2  退守方案：与前件的精确等价
  --------------------------------------------------------------------------- -/

namespace RetreatNS

open FateV2.Predict
open FateV2.Predict.RetreatPlan

variable {SCM : Type u} {CF : Type v}

/-- ⭐⭐⭐ **「中间地带为空」= 映射单射**。

`MiddleZoneEmpty Phi ↔ Function.Injective Phi`。

**为什么这条是退守方案的翻译器**：
  `MiddleZoneEmpty`（中间地带为空）是**领域概念**
  （「没有未被覆盖的中间区域」）；
  `Function.Injective` 是**分析概念**。

  本定理把前者翻译成后者，于是所有关于单射性的既有结论都可以
  搬到中间地带语言里用。 -/
theorem middle_zone_is_injectivity (Phi : PhiFun SCM CF) :
    (MiddleZoneEmpty Phi ↔ Function.Injective Phi) :=
  middleZone_empty_iff_injective Phi

/-- ⭐⭐⭐ **坐标丢失会破坏退守方案（具体机制）**。

若存在 `s ≠ t` 使 `Phi s = Phi t`，则 `¬ MiddleZoneEmpty Phi`。

**为什么这条把「等价」具体化**：
  上一条说「空 ⟺ 单射」，但它是**抽象的**。
  本条给出**破坏机制**：只要有两个不同输入映到同一点
  （即**丢了一个坐标**），中间地带就非空，退守方案失效。

  这使「什么情况下退守方案不成立」变得**可检查**：
  找一个折叠对即可。

  **「等价 + 破坏机制」是完整的**：
  等价说明两个概念相同；破坏机制说明它在实践中如何被违反。 -/
theorem lost_coordinate_kills_plan (Phi : PhiFun SCM CF)
    (h : ∃ s t : SCM, s ≠ t ∧ Phi s = Phi t) :
    ¬ MiddleZoneEmpty Phi :=
  lost_coordinate_breaks_retreat Phi h

/-- ⭐⭐⭐ **退守方案 = 前件的重述（不是额外假设）**。

在 `MiddleZoneEmpty Phi` 下：
1. `FibersSingleton Phi`（纤维都是单点）；
2. `Function.Injective Phi`（单射）。

并且：`MiddleZoneEmpty Phi ↔ FibersSingleton Phi`。

**为什么必须并置 —— 这是本文件最重要的诚实披露**：
  源文件明确写道：
  > 「退守方案的有效性**精确等价于**前件，
  > 故它**不是额外假设，是前件的重述**。」

  这意味着：**引入"退守方案"不增加任何新承诺** ——
  它只是把「中间地带为空」换个说法。

  若不加这条声明，读者会以为「退守方案」是一个**独立的假设**，
  进而误以为它需要额外论证或额外证据支持。
  而实际它与前件**完全等价**，因此**没有增加任何内容**。

  第 1、2 项是这个等价的两个**具体投影**：
  纤维单点（集合层面）与单射（函数层面）——
  它们都是同一个前件的不同表述。 -/
theorem retreat_plan_is_restated_premise (Phi : PhiFun SCM CF)
    (hZ : MiddleZoneEmpty Phi) :
    (FibersSingleton Phi ∧ Function.Injective Phi)
      ∧ (MiddleZoneEmpty Phi ↔ FibersSingleton Phi) :=
  ⟨q33_retreat_plan Phi hZ, q33_retreat_iff_empty Phi⟩

end RetreatNS

end ForkRetreatCapstone

end FateV2.Integration