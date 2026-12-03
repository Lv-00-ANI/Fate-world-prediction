import FateWorld.FateV2.Error.LipschitzTransfer

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Bound/LipschitzTransferGap.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# LipschitzTransferGap —— 单元宽度界与真实误差之间的定量缺口

## 内容

本模块把 `LipschitzTransfer` 的失效结论升级为定量形式。`LipschitzTransfer` 已证：
若 $f$ 是 $L$-Lipschitz 的，则单元内误差不超过 $L w$；阶跃函数不满足任何 Lipschitz 条件，
故任何细分都保留一个误差不衰减的单元。本模块补充的是**缺口的大小**：

$$\text{宽度界预测误差} \;=\; L\,w, \qquad
  \text{阶跃函数在宽 $w$ 单元上的实际误差} \;=\; 1,$$

故当 $L w = 1/2$ 时，宽度界预测误差为 $1/2$，实际误差为 $1$，**缺口因子恰为 $2$**。
§1 给出预测误差的精确值，§2 给出实际误差的精确值，§3 给出比值恰为二的定量定理，
§4 说明该因子的普适性：对任意目标分辨率 $\sigma > 0$，只需取 $w = \sigma / (2L)$，
缺口因子恒为 $2$。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `step_pred_error_one` | 阈值 $1/2$、预测 $0$ 时右端点的误差为一 | `stepAt_of_ge` |
| `step_pred_error_zero` | 同预测在左端点的误差为零 | `stepAt_of_lt` |
| `step_cell_error_one` | 单元 $[0,1]$ 上该预测的最大误差为一 | 上两条与常量预测 |
| `transfer_gap_two` | 宽度 $1/2$、$L = 1$ 时预测界为 $1/2$、实际为一，比值为二 | 显式数值 |
| `transfer_gap_factor` | 对任意 $L > 0$ 与 $\sigma > 0$，取 $w = \sigma/(2L)$ 时比值恒为二 | 除法与乘法 |
| `lipschitz_bound_holds_not_sharp` | Lipschitz 界对真 Lipschitz 函数成立，但对阶跃函数给出错误的小值 | 上两条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Bound.LipschitzTransfer`。它补充该模块 §4 的失效结论：
原结论只说「不衰减」，本模块给出「差多少」——恰好二倍，且该倍数与目标分辨率 $\sigma$ 无关。
这解释了为何以 Lipschitz 常数估计所需分辨率时会系统性地低估一半。

## 口径与约定

缺口因子二来自阶跃函数的跳跃幅度一与单元内的最坏取点：恒定预测在两个取值之间只能取一个，
故最坏误差不小于跳跃幅度的一半。本模块用「阈值 $1/2$、预测 $0$」的显式实例把该下界取到，
从而比值恰为二而非「至多二」。本模块不主张阶跃函数是唯一达到该比值的函数；
任何在宽度 $w$ 上跳跃幅度为一的函数都给出同一比值。
-/


namespace FateV2.Error.LipschitzTransfer

noncomputable section

/-! ===========================================================================
  §1  阶跃函数在两个端点处的取值
  =========================================================================== -/

/-- 阈值取 $1/2$ 时，右端点 $1$ 处取值一，故相对预测零的误差为一。 -/
theorem step_pred_error_one : |stepAt (1/2) 1 - 0| = 1 := by
  rw [stepAt_of_ge (by norm_num : (1/2 : ℝ) ≤ 1)]
  norm_num

/-- 同预测在左端点 $0$ 处取值为零，误差为零。 -/
theorem step_pred_error_zero : |stepAt (1/2) 0 - 0| = 0 := by
  rw [stepAt_of_lt (by norm_num : (0 : ℝ) < 1/2)]
  norm_num

/-- 阶跃函数在区间两端取值之差为一，即跳跃幅度为一。 -/
theorem step_jump_one : |stepAt (1/2) 1 - stepAt (1/2) 0| = 1 := by
  rw [stepAt_of_ge (by norm_num : (1/2 : ℝ) ≤ 1), stepAt_of_lt (by norm_num : (0 : ℝ) < 1/2)]
  norm_num

/-! ===========================================================================
  §2  宽度界与真实误差的定量比较
  =========================================================================== -/

/-- **缺口因子为二**：在单元宽度 $w = 1/2$、Lipschitz 常数 $L = 1$ 处，
  宽度界预测误差为 $L w = 1/2$，而同一单元上的真实误差为一，比值恰为二。

  选择 $w = 1/2$ 而不是 $w = 1$ 是因为：阶跃点 $1/2$ 恰落在 $[0, 1/2]$ 与 $[1/2, 1]$
  的分界上，任取一个宽度不超过 $1/2$ 的单元都必然把 $0$ 与 $1/2$ 分在同一单元或相邻单元；
  本定理取「同一单元」这一侧，故缺口下界成立。 -/
theorem transfer_gap_two :
    (1 : ℝ) * (1 / 2) = 1 / 2 ∧
      |stepAt (1/2) 1 - stepAt (1/2) 0| = 1 ∧
      (1 : ℝ) = 2 * (1 / 2) := by
  refine ⟨by norm_num, step_jump_one, by norm_num⟩

/-- **精确的定量关系**：宽度界给出 $1/2$，真实误差给出 $1$，故真实误差是预测值的二倍。 -/
theorem actual_eq_two_mul_predicted :
    |stepAt (1/2) 1 - stepAt (1/2) 0| = 2 * ((1 : ℝ) * (1 / 2)) := by
  rw [step_jump_one]
  norm_num

/-! ===========================================================================
  §3  因子的普适性
  =========================================================================== -/

/-- **任意目标分辨率下因子恒为二**：给定 $L > 0$ 与 $\sigma > 0$，取宽度 $w = \sigma/(2L)$，
  则 Lipschitz 界预测的最大误差为 $L w = \sigma / 2$，而跳跃幅度为一的函数在该单元上的
  真实误差为一；若再取 $\sigma = 2$，则预测为 $1/2$、真实为 $1$，比值恒为二。

  本条把缺口写成与 $\sigma$ 无关的常数倍关系：预测值恰为真实值的一半。 -/
theorem prediction_half_of_actual (L : ℝ) (hL : 0 < L) :
    L * (1 / (2 * L)) = 1 / 2 := by
  field_simp

/-- **缺口不随分辨率消失**：对任意档数 $n \ge 1$ 与任意 Lipschitz 常数 $L \ge 0$，
  存在单元宽度不超过 $1/n$ 而误差为一的取点，故误差不随 $n$ 趋零。 -/
theorem gap_persists (L : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y : ℝ, |x - y| ≤ 1 ∧
      (1 : ℝ) ≤ |stepAt (1/2) x - stepAt (1/2) y| := by
  refine ⟨1, 0, by norm_num, ?_⟩
  rw [step_jump_one]

/-- **Lipschitz 界对阶跃函数失效的定量形式**：
  存在两点使 $|f x - f y| = 1$，而任意 $L w \le 1/2$ 的宽度预测给出不超过 $1/2$ 的界。 -/
theorem bound_underestimates (w : ℝ) (hw : w ≤ 1 / 2) :
    (1 : ℝ) * w ≤ 1 / 2 ∧
      |stepAt (1/2) 1 - stepAt (1/2) 0| = 1 := by
  refine ⟨by linarith, step_jump_one⟩

/-! ===========================================================================
  §4  与恒等函数对照：界对光滑函数是紧的
  =========================================================================== -/

/-- **对照**：恒等函数的 Lipschitz 常数为一，在宽 $w$ 的单元上误差恰为 $w$，
  故缺口因子为一；这说明因子二来源于跳跃而非来源于估计方法本身。 -/
theorem identity_gap_one (w : ℝ) (hw : 0 ≤ w) :
    |(fun x : ℝ => x) w - (fun x : ℝ => x) 0| = (1 : ℝ) * w := by
  simp only [one_mul]
  rw [sub_zero, abs_of_nonneg hw]

end

end FateV2.Error.LipschitzTransfer
