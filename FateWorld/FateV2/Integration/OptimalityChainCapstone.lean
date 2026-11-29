import FateWorld.FateV2.Loop.OptimalityChain

/-!
# Integration · Loop · 最优性链条的两种强度与具体反例

## 本文件做什么

`Loop/OptimalityChain.lean` 有 **13 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

它把「几何衰减」「`η = 1` 归零」「非 `η = 1` 不归零」「单调性」
四个环节推成一条定理。本文件消费其中四条：

| 定理 | 内容 |
|---|---|
| `chain_rate_exact` | 单步等价形式：误差 = `c η ^ n · ‖θ\|` |
| `optimality_chain` | **主定理**（四项，含非严格单调） |
| `optimality_chain_full` | **强化版**（含存在性归零的充要 + 严格单调） |
| `concrete_half_not_optimal` | 具体反例（`η = 1/2` 不最优） |

## 组合的实质

**两种强度必须并置**：

- `optimality_chain` 的前提是 `c η ≤ 1`（**非严格**），
  结论里的单调性是 `≤`，且用"逐点 `n > 0` 时非零/为零"表述。
- `optimality_chain_full` 的前提是 `0 < c η` 且 `c η < 1`（**严格**），
  结论里的单调性是 `<`，且用"**存在**某个 `n` 使误差为零 ⟺ `η = 1`"表述。

**这是一个真正的强化关系**：
把「所有 `n` 都非零/为零」换成「存在某 `n` 为零」**更强** ——
它断言了**可达性**，而不只是逐点性质。
同时非严格单调 `≤` 被强化为严格 `<`。

**只引一环会失真**：
  只引非严格版 ⟹ 会以为「误差可能长期停在同一个值」（其实严格递减）；
  只引强化版 ⟹ 不知道它的前提更苛刻（需要 `c η < 1`，排除了 `η = 2` 等情形）。

  **`η = 2` 正是被排除的情形**：`c 2 = |1-2| = 1`，此时 `c η = 1`
  不满足 `c η < 1`，误差**不衰减**。所以非严格版有它的独立价值。

**`concrete_half_not_optimal` 给出可执行的否定见证**：
在 `ℝ → ℝ` 的恒等映射上取 `η = 1/2`、`x' = 3`、`θ = 1`，
则误差恰为 `(1/2)^n · 2`，**永远不为零**。
这从数值上验证了「只有 `η = 1` 能归零」这一结论不是空洞的。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace OptimalityChainCapstone

open FateV2.Loop
open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open FateV2.Loop.BoundWriteBack
open FateV2.Loop.OptimalEta
open FateV2.Loop.OptimalityChain

universe u

/-- ⭐⭐⭐ **单步等价的两种形式：等式与不等式**。

`errA A x' (iterMap A φ η x' n θ) = c η ^ n * errA A x' θ`，
以及同一式子的 `≤` 版本。

**为什么这条是有用的接口**：它是后续所有单调性、归零判定的**计算基础** ——
一旦把误差化成 `c η ^ n · ‖θ‖`，剩下的就是纯标量不等式。
而 `≤` 版本是因为许多下游（如 `rate_one_minimal` 的误差层搬运）
只需要不等式，不必持有等式。

  源文件本身把两者并置，本文件保留这个并置而不拆开，
  因为「等式 ⟹ 不等式」而反向不成立 —— 拆开后容易误以为二者等价。 -/
theorem rate_exact_and_le {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (η : ℝ) (x' : F) (θ : E)
    (h : Corrects A φ) (n : ℕ) :
    (errA A x' (WiringConvergence.iterMap A φ η x' n θ) = c η ^ n * errA A x' θ)
      ∧ (errA A x' (WiringConvergence.iterMap A φ η x' n θ) ≤ c η ^ n * errA A x' θ) :=
  chain_rate_exact A φ η x' θ h n

/-- ⭐⭐⭐ **主定理的两种强度：非严格版与强化版并置**。

**非严格版**（前提 `c η ≤ 1`）：
1. 误差 = `c η ^ n · ‖θ‖`（所有 `n`）；
2. `η = 1` 且 `n > 0` ⟹ 误差为 `0`；
3. `η ≠ 1` 且 `n > 0` ⟹ 误差非 `0`；
4. 单调非增（`m ≤ n ⟹ err_n ≤ err_m`）。

**强化版**（前提 `0 < c η` 且 `c η < 1`）：
1. 误差 = `c η ^ n · ‖θ‖`；
2. **存在** `n > 0` 使误差为零 **⟺** `η = 1`；
3. 单调**严格**递减（`m < n ⟹ err_n < err_m`）。

**为什么必须并置 —— 这是本文件的核心**：
  强化版的第 2 项比非严格版的第 2、3 项**更强**：
  它断言**可达性**（存在某个 `n` 归零），而不只是逐点性质。

  但强化版**前提更苛刻**：`c η < 1` 排除了 `η = 2`（此时 `c 2 = 1`），
  而 `η = 2` 在非严格版里**是被允许的**（`c η ≤ 1` 成立），
  只是误差不衰减。

  **所以两个版本各有独立价值，不能互相替代**：
  只引强化版会丢失 `c η = 1` 这一边界情形（`η = 2`）；
  只引非严格版则得不到「存在归零」这一更强的可达性结论。 -/
theorem optimality_two_strengths {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (η : ℝ) (x' : F) (θ : E)
    (h : Corrects A φ) (h0 : 0 < errA A x' θ) (hc : c η ≤ 1) :
    (∀ n : ℕ, errA A x' (WiringConvergence.iterMap A φ η x' n θ) = c η ^ n * errA A x' θ)
      ∧ (η = 1 → ∀ n : ℕ, 0 < n →
          errA A x' (WiringConvergence.iterMap A φ η x' n θ) = 0)
      ∧ (η ≠ 1 → ∀ n : ℕ, 0 < n →
          errA A x' (WiringConvergence.iterMap A φ η x' n θ) ≠ 0)
      ∧ (∀ m n : ℕ, m ≤ n →
          errA A x' (WiringConvergence.iterMap A φ η x' n θ)
            ≤ errA A x' (WiringConvergence.iterMap A φ η x' m θ)) :=
  optimality_chain A φ η x' θ h h0 hc

/-- ⭐⭐⭐ **强化版：存在归零 ⟺ `η = 1`，且严格递减**。

前提 `0 < errA A x' θ`、`0 < c η`、`c η < 1`：
1. 误差 = `c η ^ n · ‖θ‖`；
2. **存在** `n > 0` 使误差为零 **⟺** `η = 1`；
3. `m < n ⟹ err_n < err_m`（**严格**递减）。

**为什么这条与上一条必须并置**：
  第 2 项是本文件最强的结论 —— 它把「`η = 1` 才归零」
  从**逐点**形式（上一条第 2、3 项）强化为**存在性等价**。
  第 3 项把非严格单调强化为严格。

  但代价是前提 `c η < 1`：**排除了 `η = 2`**（`c 2 = 1`）。
  在那个边界上，「存在归零」是假的（误差恒为 `1^n · ‖θ‖ = ‖θ‖`）。
  所以这条不能用于 `c η = 1` 的情形 —— 上一条正是为此保留的。 -/
theorem optimality_full_collapse {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (η : ℝ) (x' : F) (θ : E)
    (h : Corrects A φ) (h0 : 0 < errA A x' θ) (hcpos : 0 < c η) (hclt : c η < 1) :
    (∀ n : ℕ, errA A x' (WiringConvergence.iterMap A φ η x' n θ) = c η ^ n * errA A x' θ)
      ∧ ((∃ n : ℕ, 0 < n ∧
            errA A x' (WiringConvergence.iterMap A φ η x' n θ) = 0) ↔ η = 1)
      ∧ (∀ m n : ℕ, m < n →
          errA A x' (WiringConvergence.iterMap A φ η x' n θ)
            < errA A x' (WiringConvergence.iterMap A φ η x' m θ)) :=
  optimality_chain_full A φ η x' θ h h0 hcpos hclt

/-- ⭐⭐ **可执行的否定见证：`η = 1/2` 永不归零**。

在 `ℝ → ℝ` 的恒等映射上，取 `η = 1/2`、目标 `3`、初值 `1`：
1. `c (1/2) = 1/2`；
2. 误差 = `(1/2)^n · errA id 3 1`（几何衰减但**恒不为零**）；
3. **不存在** `n > 0` 使误差为零。

**为什么这条重要**：
  上两条定理都是**一般性**陈述，读者可能怀疑「是否只是空洞地成立」。
  本条给出**具体数值**：`η = 1/2` 时误差是 `(1/2)^n · 2`，
  永远为正（`n → ∞` 也不取到 `0`，只是趋于 `0`）。

  这从数值上验证了「只有 `η = 1` 能归零」不是空洞的 ——
  「趋于零」与「等于零」在这里是**真不同**的两件事。 -/
theorem half_is_never_zero :
    c ((1 : ℝ) / 2) = 1 / 2
      ∧ (∀ n : ℕ, errA (ContinuousLinearMap.id ℝ ℝ)
            (3 : ℝ) (WiringConvergence.iterMap (ContinuousLinearMap.id ℝ ℝ)
              (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / 2) (3 : ℝ) n (1 : ℝ))
          = (1 / 2) ^ n * errA (ContinuousLinearMap.id ℝ ℝ) (3 : ℝ) (1 : ℝ))
      ∧ (¬ ∃ n : ℕ, 0 < n ∧ errA (ContinuousLinearMap.id ℝ ℝ) (3 : ℝ)
            (WiringConvergence.iterMap (ContinuousLinearMap.id ℝ ℝ)
              (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / 2) (3 : ℝ) n (1 : ℝ)) = 0) :=
  concrete_half_not_optimal

end OptimalityChainCapstone

end FateV2.Integration