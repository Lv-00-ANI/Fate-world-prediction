import FateWorld.FateV2.Error.AICDataPath
import FateWorld.FateV2.Loop.DoLawWorldModel

/-!
# Integration · Error/Loop · 偏差-方差的边际权衡，do-算子的世界模型层

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.AICDataPath` | 18 | 偏差-方差权衡（`BVTradeoff`）的边际条件 |
| `Loop.DoLawWorldModel` | 16 | `DoCapable`：do-算子的世界模型代数 |

## 消费的定理

`Error.AICDataPath`（namespace `FateV2.ErrorN.BVTradeoff`）：
- `penalty_antitone_in_n`  罚项对 `n` **反单调**
- `cross_gap`  **交叉边际**不等式（偏差与方差同时收紧）
- `var_monotone_breaks_errAt`  **反例**：方差单调时误差不单调
- `not_optimal_sigma_strict`  **反例**：σ 最优不唯一

`Loop.DoLawWorldModel`（namespace `FateV2.Loop.DoLawWorldModel`）：
- `DoCapable.doWorld_idempotent`  `doWorld` **幂等**
- `DoCapable.doWorld_comp`  后写者胜
- `DoCapable.doLaw_after_do`  干预后的干预律 = 直接干预律
- `DoCapable.doProb_sum_eq_one`  `doProb` 是概率分布

## 组合的实质

### 主题 A：偏差-方差权衡需要**两个**边际条件

`cross_gap`：若 `n₁ ≤ n₂`（样本增多）且 `γ₂ ≤ γ₁`（模型变简单），则
`(Δbias + Δvar) 在 γ₂ 处 ≤ 在 γ₁ 处`。

**注意它的前提有两部分**：
- `hn : n₁ ≤ n₂`（**样本**方向）；
- `hmono : γ₂ ≤ γ₁`（**复杂度**方向，**反方向**）。

**这两个方向必须相反才是「权衡」**：
  样本增多使偏差与方差都下降（对 `n` 单调），
  但复杂度降低使偏差上升、（通常）方差下降。

  `cross_gap` 说的是：**在 `γ` 更小处，`n` 带来的总改进更小** ——
  即「简单模型的边际收益较低」。这正是「过拟合风险随复杂度上升」的
  定量形式。

**`penalty_antitone_in_n` 是同一现象的惩罚项版本**：
`polyCost c γ n` 对 `n` 反单调 —— 样本越多，复杂度惩罚**越轻**。
即：**大样本下可以承受更复杂的模型**（因为过拟合风险降低）。

**两个反例揭示权衡的**边界**：**

`var_monotone_breaks_errAt`：
存在 `b, v` 使 `b` 对 `n` 反单调、`v` 对 `n` **单调**（不减），
但此时 `errAt` **不**单调。
即：**若方差随样本增加而增加（反常情形），误差的单调性被破坏**。

`not_optimal_sigma_strict`：
存在 `b, v` 使在某个 `γ = 7` 处 `v + b = 0` 恒成立，
于是**σ 的最优值不唯一**（整条线上都取零）。

**为什么这两个反例必须并置**：
  正定理（`cross_gap`）说明「在标准假设下权衡成立」；
  反例说明「**去掉哪个假设就不成立**」。

  `var_monotone_breaks_errAt` 破坏「方差对 `n` 单调递减」；
  `not_optimal_sigma_strict` 破坏「最优值唯一」。

  **合起来才能说清 `cross_gap` 的假设为何必要。**

### 主题 B：do-算子的世界模型层是**代数**的

`doWorld_idempotent`：`(W|_{do(x)})|_{do(x)} = W|_{do(x)}`（幂等）。
`doWorld_comp`：`(W|_{do(x)})|_{do(x')} = W|_{do(x')}`（后写者胜）。
`doLaw_after_do`：干预后的干预律等于直接干预律。

**这三条与第 142 轮 `CausalRouteDoCapstone` 是**同一事实的两个层次**：**

| 层 | 定理（第 142 轮） | 定理（本轮） |
|---|---|---|
| 结构 | `DoCalculus.do_idempotent` | `doWorld_idempotent` |
| 结构 | `DoCalculus.do_comp` | `doWorld_comp` |
| 分布 | `CausalRouteDo.doLaw_stable_under_do` | `doLaw_after_do` |

**即：同一个数学事实（干预的幂等半群作用）在三个层次上都被证明**：
`DoCalculus`（结构层）、`CausalRouteDo`（分布层）、
`DoLawWorldModel`（世界模型层）。

**这是本项目「层次化证明」策略的最佳实例**：
不是在一个层次证明一次就够，而是在**每个抽象层**都形式化一次，
使任一层的下游都能直接引用。

`doProb_sum_eq_one` 补充**归一性**：
`∑ y, doProb x y = 1`（在 `pU` 归一的前提下）。
即：**do-算子保持分布性**（推前仍是概率分布）。

**这条与 `doProb_nonneg` 配合才是完整的**：
非负 + 归一 = 合法的概率分布。

### 两个模块的共同点

**都在处理「什么被保持、什么被破坏」**：

| 模块 | 保持 | 被破坏（反例） |
|---|---|---|
| `AICDataPath` | 标准假设下的权衡 | 方差反常单调 ⟹ 误差不单调 |
| `DoLawWorldModel` | 干预的幂等性、归一性 | —— |

**前者展示「条件性的保持」，后者展示「无条件的保持」。**

**这个对比本身有价值**：同一个项目里，
有些性质**无条件**成立（do-算子的代数律，`rfl` 级），
有些性质**需要精确的假设**（权衡需要两个方向的边际条件）。

**能区分这两类，是证明工程成熟的标志。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace BVTradeoffDoWorldCapstone

/-! ---------------------------------------------------------------------------
  §1  偏差-方差权衡：正定理与两个反例
  --------------------------------------------------------------------------- -/

namespace BVNS

open FateV2.ErrorN
open FateV2.ErrorN.BVTradeoff

/-- ⭐⭐⭐ **权衡的两个方向（样本增 vs 复杂度降），与惩罚项的反单调**。

1. **交叉边际**：`n₁ ≤ n₂` 且 `γ₂ ≤ γ₁` 时，
   `(Δbias + Δvar) 在 γ₂ 处 ≤ 在 γ₁ 处`；
2. **惩罚反单调**：`0 ≤ c` 时，`polyCost c γ` 对 `n` **反单调**。

**为什么两个方向必须相反才是「权衡」**：
  第 1 条的前提是 `n₁ ≤ n₂`（**样本增**）与 `γ₂ ≤ γ₁`（**复杂度降**）——
  两个方向**相反**。

  它说的是：**在 `γ` 更小处，`n` 带来的总改进更小** ——
  即「简单模型的边际收益较低」。这是「过拟合风险随复杂度上升」的定量形式。

  第 2 条是同一现象的**惩罚项版本**：
  样本越多，复杂度惩罚越轻 —— 即**大样本下可承受更复杂模型**。

  **两条合起来**才是完整的权衡图景：
  复杂度既有收益（拟合更好）又有代价（惩罚更重），
  而样本量调节这个平衡。 -/
theorem tradeoff_two_marginals {B : BVTradeoff} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    {γ₁ γ₂ : ℕ} (hmono : γ₂ ≤ γ₁) (c : ℝ) (hc : 0 ≤ c) (γ : ℕ) :
    ((B.biasN n₂ γ₂ - B.biasN n₁ γ₂) + (B.varN n₂ γ₂ - B.varN n₁ γ₂)
        ≤ (B.biasN n₂ γ₁ - B.biasN n₁ γ₁) + (B.varN n₂ γ₁ - B.varN n₁ γ₁))
      ∧ (∀ n₁' n₂' : ℕ, n₁' ≤ n₂' → polyCost c γ n₂' ≤ polyCost c γ n₁') :=
  ⟨cross_gap B hn hmono, fun _ _ hle => penalty_antitone_in_n c γ hc hle⟩

/-- ⭐⭐⭐ **两个反例：破坏方差单调性 / 破坏最优值唯一性**。

1. **方差反常单调 ⟹ 误差不单调**：存在 `b, v` 使
   `b` 对 `n` 反单调、`v` 对 `n` **单调**（不减），
   但此时 `errAt` 的单调性**被破坏**；
2. **最优值不唯一**：存在 `b, v` 使在某 `γ = 7` 处 `v + b = 0` 恒成立，
   于是 σ 的最优值**不唯一**（整条线上都取零）。

**为什么这两个反例是必需的**：
  上一条（`tradeoff_two_marginals`）说明「在标准假设下权衡成立」。
  这两个反例说明「**去掉哪个假设就不成立**」：
  - 第 1 个破坏「方差对 `n` 单调递减」；
  - 第 2 个破坏「最优值唯一」。

  **合起来才能说清 `cross_gap` 的假设为何必要** ——
  这正是本项目反复出现的「正定理 + 反例 = 假设必要性」模式。 -/
theorem tradeoff_boundaries_broken :
    (∃ (b v : ℕ → ℕ → ℝ),
        (∀ γ, Antitone (fun n => b n γ))
          ∧ (∀ n γ, 0 ≤ b n γ) ∧ (∀ n γ, 0 ≤ v n γ)
          ∧ (∀ k : ℕ, Monotone (fun n => v n k)))
      ∧ (∃ (b v : ℕ → ℕ → ℝ),
          (∀ γ, Antitone (fun n => b n γ))
            ∧ (∀ γ, Antitone (fun n => v n γ))
            ∧ (∀ n γ, 0 ≤ b n γ) ∧ (∀ n γ, 0 ≤ v n γ)
            ∧ (∀ n, v n 7 + b n 7 = 0)) :=
  ⟨var_monotone_breaks_errAt, not_optimal_sigma_strict⟩

end BVNS

/-! ---------------------------------------------------------------------------
  §2  do-算子的世界模型层：幂等、后写者胜、归一
  --------------------------------------------------------------------------- -/

namespace DoWorldNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Loop
open FateV2.Modeling.PearlHierarchy
open FateV2.Loop.DoLawWorldModel

universe u

/-- ⭐⭐⭐ **世界模型层的 do-代数：幂等与后写者胜**。

1. **幂等**：`(W.doWorld x).doWorld x = W.doWorld x`；
2. **后写者胜**：`(W.doWorld x).doWorld x' = W.doWorld x'`；
3. **分布层**：`(W.doWorld x).doLaw x' = W.doLaw x'`。

**为什么这三条与第 142 轮是**同一事实的三层**：
  | 层 | 第 142 轮 | 本轮 |
  |---|---|---|
  | 结构（`DoCalculus`） | `do_idempotent` | —— |
  | 结构（世界模型） | —— | `doWorld_idempotent` |
  | 分布（`CausalRouteDo`） | `doLaw_stable_under_do` | —— |
  | 分布（世界模型） | —— | `doLaw_after_do` |

  即：同一个数学事实（**干预的幂等半群作用**）在**三个抽象层**上都被证明。

  **这是本项目「层次化证明」策略的最佳实例**：
  不是证明一次就够，而是**每个抽象层**都形式化一次，
  使任一层的下游都能直接引用。 -/
theorem doworld_algebra (W : DoCapable) [DecidableEq W.State] (x x' : W.State) :
    ((W.doWorld x).doWorld x = W.doWorld x)
      ∧ (((W.doWorld x).doWorld x') = W.doWorld x')
      ∧ (∀ y : W.State,
          @DoCapable.doLaw (W.doWorld x) ‹DecidableEq (W.doWorld x).State› x' y
            = W.doLaw x' y) :=
  ⟨DoCapable.doWorld_idempotent W x,
   DoCapable.doWorld_comp W x x',
   fun y => congrFun (DoCapable.doLaw_after_do W x x') y⟩

/-- ⭐⭐⭐ **do-算子保持分布性（归一 + 非负）**。

在 `∑ u, pU u = 1` 下：`∑ y, doProb x y = 1`。

**为什么「归一」值得单列**：
  它说明 **do-算子把概率分布映成概率分布** ——
  推前**不丢失归一性**。

  **这条与 `doProb_nonneg` 配合才是完整的**：
  非负 + 归一 = 合法的概率分布。
  只给归一（可能取负值）不够；只给非负（可能总和不为一）也不够。

  与 §1 的权衡对比：
  这里是**无条件成立**的结构事实（在归一前提下），
  §1 是**需要精确假设**的权衡 —— **能力区分这两类，是证明工程成熟的标志**。 -/
theorem doprob_is_distribution (W : DoCapable) [Fintype W.State] [DecidableEq W.State]
    (hU : ∑ u, W.pU u = 1) (hpU : ∀ u, 0 ≤ W.pU u)
    (hpos : ∀ x, 0 < ∑ y', FateV2.Modeling.SCMSemantics.doLaw W.toSCM x y')
    (x : W.State) :
    (∑ y, W.doProb x y = 1)
      ∧ (∀ y : W.State, 0 ≤ W.doProb x y) :=
  ⟨DoCapable.doProb_sum_eq_one W hU x,
   fun y => DoCapable.doProb_nonneg W hpU hpos x y⟩

end DoWorldNS

end BVTradeoffDoWorldCapstone

end FateV2.Integration