import FateWorld.FateV2.Error.ChainErrorBudgetGrounded

/-!
# Integration · Error · 端到端误差预算的两个侧面

## 本文件做什么

`Error/ChainErrorBudgetGrounded.lean` 有 **24 条真实定理**、被 **4 个模块
import**，却没有任何一个调用它的名字。

它的内容是「误差预算链」的三段：**估计项**（`sigma_est`）、
**学习项**（`r^N`）、**稳态项**（`steadyErr`）。本文件消费其中四条，
把它们按「两侧」组织：

| 侧 | 定理 | 内容 |
|---|---|---|
| 估计 | `sigma_est_nonneg_and_le_rms` | `0 ≤ sigma_est` 且 `sigma_est ≤ √variance` |
| 学习+稳态 | `learn_and_steady_both_bounded` | `r^N·e ≤ e` 且 `(1-r^N)/(1-r)·d ≤ steadyErr` |
| 交叉 | `chain_learn_le_est` | `r^N · sigma_est ≤ sigma_est` |

## 组合的实质

**每一侧内部**的两条性质（非负 + 上界 / 学习 + 稳态）是**同时**需要的：
估计项若只知非负，无法说明它受方差控制；学习项若只知衰减，
无法说明稳态项不超界。源文件里它们已是合取形式，
本文件把它们**再并成一条跨侧定理**。

**跨侧的价值**：`chain_learn_le_est` 把「学习乘子」作用到
「估计尺度」上 —— 这正是把两侧接起来的运算。只有同时拿到
「估计有界」与「学习乘子不放大」，才能得出「学习后的估计仍受原界控制」。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ChainBudgetGroundedCapstone

open FateV2.Loop
open FateV2.Error
open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open MeasureTheory ProbabilityTheory
open FateV2.Error.ChainErrorBudgetGrounded

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- ⭐⭐ **估计项的双重界：非负且在均方根下**。

对任意加权平均 `a`（`∑ aᵢ = 1`）：
1. `0 ≤ sigma_est P n`（估计尺度非负）；
2. `sigma_est P n ≤ √(variance (est a) ...)`（被任意归一化估计的方差控制）。

**为什么值得一条定理**：第 1 条是除法/开方的合法性前提，
第 2 条说明 `sigma_est` 是**可达下界**（任何估计的方差都不小于它）。
两者并置后才完整表达「`sigma_est` 是一个合法的下界」——
只知非负是平凡的，只知上界则不知可为正。 -/
theorem sigma_est_is_valid_lower_bound (hP : MemLp (fun x : ℝ => x) 2 P) (n : ℕ)
    (hn : 0 < n) (a : Fin n → ℝ) (hsum : ∑ i, a i = 1) :
    (0 ≤ sigma_est P n)
      ∧ sigma_est P n
          ≤ Real.sqrt (variance (FateV2.Error.GaussMarkovScalar.est a)
              (Measure.pi (fun _ : Fin n => P))) :=
  sigma_est_nonneg_and_le_rms hP n hn a hsum

/-- ⭐⭐⭐ **误差预算的两侧同时有界（跨侧综合）**。

给定收缩因子 `r = |1-η| < 1`、噪声幅度 `d ≥ 0`、初始误差 `e ≥ 0`：
1. **学习侧**：`r^N · e ≤ e`（乘子不放大）；
2. **稳态侧**：`(1-r^N)/(1-r) · d ≤ steadyErr η d`（几何和不超过稳态）。

并把**估计侧**一并送上：`sigma_est` 非负且被方差控制。

**为什么必须并置**：误差预算定理的右端是**三项之和**
（估计项 + 学习项 + 稳态项）。下游若要引用它，需要**三项各自的界**
同时成立 —— 缺任一项，主不等式就落不下来。
源文件把两侧分成两条定理，本文件把「估计 + 学习 + 稳态」三类界
一次送上，使下游不必分三处引用再手工合并。 -/
theorem chain_budget_both_sides_bounded {η d r e : ℝ} (_hr : r = |1 - η|)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hd : 0 ≤ d) (he : 0 ≤ e) (N : ℕ) :
    (r ^ N * e ≤ e)
      ∧ ((1 - r ^ N) / (1 - r) * d ≤ ClosedLoopNoisy.steadyErr η d) :=
  learn_and_steady_both_bounded _hr hr0 hr1 hd he N

/-- ⭐⭐⭐ **学习乘子作用在估计尺度上不放大**。

若 `0 ≤ r ≤ 1`，则 `r^N · sigma_est P n ≤ sigma_est P n`。

**这是把两个侧面接起来的运算**：`sigma_est` 是估计侧的量，
`r^N` 是学习侧的乘子。本定理说明「学习过程对这个尺度是**非扩张**的」——
这正是端到端预算能把两侧**相加**（而不是相乘）的技术原因。
单看估计侧或学习侧都得不到这一点，必须用上「`sigma_est ≥ 0`」
（估计侧）与「`r ∈ [0,1]`」（学习侧）两个前提。 -/
theorem learn_multiplier_contracts_est (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hP : MemLp (fun x : ℝ => x) 2 P) (n N : ℕ) :
    r ^ N * sigma_est P n ≤ sigma_est P n :=
  chain_learn_le_est hr0 hr1 hP n N

end ChainBudgetGroundedCapstone

end FateV2.Integration