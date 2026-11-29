import FateWorld.FateV2.Loop.ConvergenceOptimal

/-!
# Integration · Loop · `η = 1` 的收敛速率最优性

## 本文件做什么

`Loop/ConvergenceOptimal.lean` 有 **13 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中五条，围绕「`η = 1` 是最优学习率」这一结论：

| 定理 | 内容 |
|---|---|
| `rate_eq_c_pow` | 速率 `\|1-η\|^n = c η ^ n`（两种写法同值） |
| `rate_one_minimal` | `η = 1` 的速率 **≤** 任何 `η` 的速率 |
| `rate_strict_others` | `η ≠ 1` 且 `n ≥ 1` 时**严格**小于 |
| `converges_fastest` | 抽象层：`η = 1` 的误差 **≤** 任何 `η₀` 的误差 |
| `convergence_optimal_summary` | 三合一总结（速率 / 归零 / 最快） |

## 组合的实质

**这条链有两层**：

- **速率层**（`rate_*`）：纯粹讨论 `|1-η|^n` 这个标量序列。
  `rate_one_minimal` 给**非严格**不等式，`rate_strict_others` 在其上
  补上「`η ≠ 1` 且 `n ≥ 1` 时**严格**」。**两条合起来才是完整的比较**：
  只给非严格不知道何时取等，只给严格则漏掉 `η = 1` 这一支。
- **误差层**（`converges_fastest`）：把速率层搬进
  `errA A x' (iterMap …)` 这个**抽象误差**里。
  它的证明**正是**把两边的 `errA` 用 `err_eq_c_pow` 展开成
  `c η ^ n · ‖θ‖`，再用速率层的单调性 —— **速率层是误差层的引擎**。

**`convergence_optimal_summary` 是官方的三合一**：
它把「速率最小」「一步归零」「误差最小」并成一条。
本文件**直接使用它**（而不是手工重组），因为源定理本身已是合取 ——
这正是第 144 轮学到的做法：**源定理已是合取时不拆开重组**。

**`rate_eq_c_pow` 是两层的接点**：它说明 `|1-η|^n` 与 `c η ^ n`
是**同一个量**。没有它，速率层的 `c`-语言与误差层的 `|1-η|`-语言无法翻译。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ConvergenceOptimalCapstone

open FateV2.Loop
open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open FateV2.Loop.BoundWriteBack
open FateV2.Loop.ConvergenceOptimal

universe u

/-- ⭐⭐⭐ **速率最优的两种强度：非严格与严格**。

1. **非严格**：`|1-1|^n ≤ |1-η|^n`（对**所有** `η`、`n`）；
2. **严格**：`η ≠ 1` 且 `n ≥ 1` 时 `|1-1|^n < |1-η|^n`。

**为什么必须并置**：
  第 1 条对 `η = 1` 也成立（此时两边相等）；
  第 2 条则**排除** `η = 1`，给出严格性。

  只引第 1 条会以为「`η = 1` 只是并列最优之一」（其实它严格优于其它）；
  只引第 2 条则不知道 `η = 1` 自身的情形。

  **注意第 2 条需要 `hn : 0 < n`** —— `n = 0` 时两边都是 `1`，
  严格性不成立。这个前提在分开引用时容易漏掉。 -/
theorem rate_optimal_two_strengths (η : ℝ) (n : ℕ) :
    (|1 - (1 : ℝ)| ^ n ≤ |1 - η| ^ n)
      ∧ (η ≠ 1 → 0 < n → |1 - (1 : ℝ)| ^ n < |1 - η| ^ n) :=
  ⟨rate_one_minimal η n,
   fun hne hn => rate_strict_others hne hn⟩

/-- ⭐⭐⭐ **速率层与误差层的接点**。

`|1-η|^n = c η ^ n`（两种记法同一个量）。

**为什么这条是关键接点**：
  速率层（`rate_*`）用 `c η` 表达，误差层（`errA` 的展开）用 `|1-η|`
  表达。**没有这条等式，两层无法互相翻译** ——
  它是 `converges_fastest` 证明的第一步（`rw [rate_eq_c_pow …]`）。

  单看任一层都看不出它们说的是同一个量；本定理把这个翻译显式化。 -/
theorem rate_bridge (η : ℝ) (n : ℕ) : |1 - η| ^ n = OptimalEta.c η ^ n :=
  rate_eq_c_pow η n

/-- ⭐⭐⭐ **误差层的最优性：`η = 1` 的误差不超过任何其它学习率**。

在 `Corrects A φ`（写回正确）前提下，对任意 `η₀` 与 `n`：
`errA A x' (iterMap A φ 1 x' n θ) ≤ errA A x' (iterMap A φ η₀ x' n θ)`。

**为什么这条是**误差层**的核心**：
  它把速率层的标量比较**搬到**了 `E` 空间里的误差量上。
  证明路径是：把两边误差用 `err_eq_c_pow` 展开成 `c η ^ n · ‖θ‖`，
  再用速率层的单调性 `c_pow_mono` 与 `mul_le_mul_of_nonneg_right`。

  **所以这条依赖前一条接点**（`rate_bridge`）：没有 `|1-η| = c η`，
  展开式与速率层就对不上。 -/
theorem error_optimal_fastest {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (x' : F) (θ : E)
    (h : Corrects A φ) (η₀ : ℝ) (n : ℕ) :
    errA A x' (WiringConvergence.iterMap A φ 1 x' n θ)
      ≤ errA A x' (WiringConvergence.iterMap A φ η₀ x' n θ) :=
  converges_fastest A φ x' θ h η₀ n

/-- ⭐⭐⭐ **官方的三合一总结（直接引用，不重组）**。

在 `Corrects A φ` 与 `n ≥ 1` 下，同时成立：
1. 速率最小：`|1-1|^n ≤ |1-η₀|^n`；
2. 一步归零：`errA A x' (iterMap A φ 1 x' n θ) = 0`；
3. 误差最小：`η = 1` 的误差 **≤** `η₀` 的误差。

**为什么直接引用而不重组**：
  源定理本身**已经**是一 个三合一合取。第 144 轮的经验是：
  **当源定理已是合取时，直接引用比手工拆开重组更安全** ——
  手工重组容易漏掉某一项（我第 144 轮就把六项错拆成四项）。

  而且这三项**互相支撑**：第 1 条是标量层、第 2 条是「最快归零」
  这一极端情形、第 3 条是误差层的比较。
  只给第 3 条不知道速率关系；只给第 1 条不知道它在 `E` 空间里意味着什么；
  第 2 条则给出「不止最快，而且一步到位」这一更强的结论。 -/
theorem convergence_summary_official {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (x' : F) (θ : E)
    (h : Corrects A φ) (η₀ : ℝ) {n : ℕ} (hn : 0 < n) :
    (|1 - (1 : ℝ)| ^ n ≤ |1 - η₀| ^ n)
      ∧ errA A x' (WiringConvergence.iterMap A φ 1 x' n θ) = 0
      ∧ errA A x' (WiringConvergence.iterMap A φ 1 x' n θ)
          ≤ errA A x' (WiringConvergence.iterMap A φ η₀ x' n θ) :=
  convergence_optimal_summary A φ x' θ h η₀ hn

end ConvergenceOptimalCapstone

end FateV2.Integration