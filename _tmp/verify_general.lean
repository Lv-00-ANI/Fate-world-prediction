import FateWorld.FateV2.Loop.EndToEndSigmaGeneral

open FateV2.Loop.EndToEndSigmaGeneral
open FateV2.Loop.ClosedLoopGeneral

namespace VerifyGeneral

/-- 收缩系数：η=1/2, Lφ=1, LA=1 ⟹ c = 1/2 -/
example : contractFactor (1/2) 1 1 = 1/2 := by norm_num [contractFactor]

/-- c^n 数值：n=1,2,3 时 10 → 5 → 2.5 → 1.25 -/
example : (1/2:ℝ)^1 * 10 = 5 := by norm_num
example : (1/2:ℝ)^2 * 10 = 2.5 := by norm_num
example : (1/2:ℝ)^3 * 10 = 1.25 := by norm_num

/-- 过拟合：残差 1.25，σ = 4 ⟹ 1.25 < 2 = σ/2 ⟹ 不合格 -/
example : ¬ FateV2.Error.ErrorCriterion.ErrorAcceptable (1.25:ℝ) 4 :=
  residual_overfit_rejected (by norm_num)

/-- 欠拟合：残差 9，σ = 4 ⟹ 8 < 9 = 2σ ⟹ 不合格 -/
example : ¬ FateV2.Error.ErrorCriterion.ErrorAcceptable (9:ℝ) 4 :=
  residual_underfit_rejected (by norm_num)

/-- 合格：残差 5，σ = 4 ⟹ 5 ∈ [2, 8] -/
example : FateV2.Error.ErrorCriterion.ErrorAcceptable (5:ℝ) 4 := by
  unfold FateV2.Error.ErrorCriterion.ErrorAcceptable; norm_num

/-! 桥接定理的签名 -/
#check @e2eResidualNorm_eq_errN
/-! 主定理的签名 -/
#check @e2e_to_sigma_master

end VerifyGeneral
