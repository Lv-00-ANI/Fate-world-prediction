import FateWorld.FateV2.Error.LipschitzTransfer

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Bound/ResolutionBudget.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# ResolutionBudget —— 达到噪声尺度所需档数的精确刻画与取到

## 内容

`LipschitzTransfer.needed_bins` 把 Lipschitz 档数条件写成**单向蕴含**：
$L(s/n) \le \sigma$ 且 $\sigma > 0$、$n > 0$ 时推出 $Ls/\sigma \le n$。
本模块把该蕴含升级为**精确等价**，并说明界何时被取到。

设 $L > 0$、$s > 0$、$\sigma > 0$。判据是 $L(s/n) \le \sigma$，即每维跨度 $s$ 被等分为 $n$
档后，单元内的误差预算不超过噪声尺度。本模块给出：

1. `budget_iff`：$L(s/n) \le \sigma \iff Ls/\sigma \le n$。方向 $\Leftarrow$ 是原有的蕴含，
   方向 $\Rightarrow$ 原先缺失，正是「必要」与「充分」之间的缺口；
2. `budget_exact_threshold`：同一等价在实数档数 $x > 0$ 上的形式，
   说明阈值的精确值是 $x^\* = Ls/\sigma$；
3. `budget_at_ceil`：$n$ 取整数 $\lceil Ls/\sigma \rceil$ 时判据成立（取整后的充分性）；
4. `budget_sharp`：$n < Ls/\sigma$ 时判据失败，故阈值是**精确**的，不能取下整。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `budget_iff` | $L(s/n)\le\sigma$ 与 $Ls/\sigma\le n$ 互为等价 | 除以正数保序 |
| `budget_exact_threshold` | 实数档数下判据成立当且仅当 $x \ge Ls/\sigma$ | 同上 |
| `budget_at_ceil` | 整数档数 $n = \lceil Ls/\sigma\rceil$ 时判据成立 | `Nat.le_ceil` |
| `budget_below` | $n < Ls/\sigma$ 时判据失败 | `budget_iff` |
| `budget_sharp` | 精确阈值与取到（下界 + 最小整数） | 上两条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Bound.LipschitzTransfer`。原模块 §3 只给「档数必须不少于 $Ls/\sigma$」
这一必要条件，读者无法由此判断取值是否可达；本模块补上反方向与取整后的取到，
把「必要条件」升级为「精确阈值 + 可达性」。

## 口径与约定

档数 $n$ 为自然数且要求 $0 < n$；$L \ge 0$、$s > 0$、$\sigma > 0$ 是标准参数范围。
$Ls/\sigma$ 一般不是整数，故整数档数下的精确阈值是上取整 $\lceil Ls/\sigma\rceil$：
判据在 $n = \lceil Ls/\sigma\rceil$ 处成立，在所有更小的 $n$ 处失败。
本模块只讨论阈值本身，不再引入 `WidthCell`，因为判据 $L(s/n)\le\sigma$ 已经是全部内容。
-/


namespace FateV2.Error.ResolutionBudget

/-- **判据的等价形式**：$L(s/n) \le \sigma$ 当且仅当 $Ls/\sigma \le n$。

    方向 $\Rightarrow$ 即 `needed_bins`；方向 $\Leftarrow$ 是原先缺失的充分性。 -/
theorem budget_iff {L s σ : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hn : 0 < n) :
    L * (s / (n : ℝ)) ≤ σ ↔ L * s / σ ≤ n := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLs : L * (s / (n : ℝ)) = L * s / n := by
    rw [mul_div_assoc]
  have h1 : L * s / (n : ℝ) ≤ σ ↔ L * s ≤ σ * n := div_le_iff₀ hn'
  have h2 : L * s / σ ≤ (n : ℝ) ↔ L * s ≤ (n : ℝ) * σ := div_le_iff₀ hσ
  rw [hLs, h1, h2, mul_comm σ (n : ℝ)]

/-- **实数档数下的精确阈值**：$x > 0$ 时 $L(s/x) \le \sigma \iff Ls/\sigma \le x$。

    这说明档数阈值恰为 $x^\* = Ls/\sigma$，且判定是精确的，不是放缩。 -/
theorem budget_exact_threshold {L s σ : ℝ} (hσ : 0 < σ) :
    ∀ x : ℝ, 0 < x → (L * (s / x) ≤ σ ↔ L * s / σ ≤ x) := by
  intro x hx
  have h1 : L * (s / x) = L * s / x := (mul_div_assoc L s x).symm
  have hc : L * s / σ ≤ x ↔ L * s ≤ x * σ := div_le_iff₀ hσ
  have hd : L * s / x ≤ σ ↔ L * s ≤ σ * x := div_le_iff₀ hx
  rw [h1, hc, hd, mul_comm x σ]

/-- **取整后的取到**：$n = \lceil Ls/\sigma \rceil$ 时判据成立。 -/
theorem budget_at_ceil {L s σ : ℝ} (hL : 0 < L) (hs : 0 < s) (hσ : 0 < σ) :
    L * (s / ((⌈L * s / σ⌉₊ : ℕ) : ℝ)) ≤ σ := by
  have hpos : (0 : ℝ) < L * s / σ := div_pos (mul_pos hL hs) hσ
  refine (budget_iff hσ (Nat.ceil_pos.mpr hpos)).mpr ?_
  exact_mod_cast Nat.le_ceil (L * s / σ)

/-- **阈值的精确性（下界一侧）**：若 $n < Ls/\sigma$ 则判据失败。 -/
theorem budget_below {L s σ : ℝ} {n : ℕ} (hσ : 0 < σ) (hn : 0 < n)
    (h : (n : ℝ) < L * s / σ) : ¬ (L * (s / (n : ℝ)) ≤ σ) := by
  intro hc
  have h' : L * s / σ ≤ (n : ℝ) := by exact_mod_cast (budget_iff hσ hn).mp hc
  linarith

/-- **主定理：精确阈值与取到**。

    设 $s > 0$、$\sigma > 0$，令 $n_0 = \lceil Ls/\sigma \rceil$。则
    (1) 判据在 $n_0$ 处成立；(2) 对每个 $0 < n$ 且 $n < Ls/\sigma$，判据失败。
    故 $n_0$ 是使判据成立的最小整数，界被取到。 -/
theorem budget_sharp {L s σ : ℝ} (hL : 0 < L) (hs : 0 < s) (hσ : 0 < σ) :
    (L * (s / ((⌈L * s / σ⌉₊ : ℕ) : ℝ)) ≤ σ) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) < L * s / σ →
        ¬ (L * (s / (n : ℝ)) ≤ σ)) :=
  ⟨budget_at_ceil hL hs hσ, fun n hn h => budget_below hσ hn h⟩

/-- **与 `needed_bins` 的一致性**：本模块的 `budget_iff` 在 $\Rightarrow$ 方向就是原定理。 -/
theorem budget_iff_extends_needed_bins {L s σ : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hn : 0 < n)
    (h : L * (s / (n : ℝ)) ≤ σ) : L * s / σ ≤ n :=
  (budget_iff hσ hn).mp h

end FateV2.Error.ResolutionBudget
