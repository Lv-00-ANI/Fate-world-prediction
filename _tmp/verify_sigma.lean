import FateWorld.FateV2.Loop.EndToEndSigma
open FateV2.Loop.EndToEndSigma
open FateV2.Error.ErrorCriterion

def o1 : NoisyObs :=
  { xTrue := 100, noise := -1.5, pred := 100, sigma := 2,
    sigma_nonneg := by norm_num, noise_bound := by norm_num }

-- 残差 = -1.5
example : o1.residual = -1.5 := by
  unfold NoisyObs.residual NoisyObs.obs o1
  norm_num

-- ① 残差被噪声锁死：|-1.5| = 1.5 ≤ 2
example : |o1.residual| ≤ o1.sigma := perfect_model_residual_bound o1 rfl

-- ② 残差诱导 σ 恰为 |r|
example : FateV2.Error.Core.IsFitBoundary (profileOfResidual o1.residual) |o1.residual| 0 :=
  profileOfResidual_isFitBoundary _

-- ③ 反过拟合：r = 1.5，σ = 4 ⟹ σ/2 = 2 > 1.5 ⟹ 不合格
example : ¬ ErrorAcceptable |(1.5:ℝ)| 4 := overfit_rejected (by norm_num)

-- ④ 反欠拟合：r = 1.5，σ = 0.5 ⟹ 2σ = 1 < 1.5 ⟹ 不合格
example : ¬ ErrorAcceptable |(1.5:ℝ)| 0.5 := underfit_rejected (by norm_num)

-- ⑤ 合格：1.5 ∈ [2/2, 2*2] = [1,4]
example : ErrorAcceptable |(1.5:ℝ)| 2 := by
  unfold ErrorAcceptable; norm_num

-- ⑥ 回写收缩：η=1/2, r=-1.5 ⟹ |-0.75| < 1.5
example : |(1 - (1/2:ℝ)) * (-1.5)| < |(-1.5:ℝ)| :=
  writeback_strictly_shrinks (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- ⑦ 主定理在具体实例上生效
example : |o1.residual| ≤ o1.sigma
    ∧ FateV2.Error.Core.IsFitBoundary (profileOfResidual o1.residual) |o1.residual| 0 := by
  obtain ⟨h1, h2, _⟩ := e2e_residual_to_sigma_criterion o1 rfl
  exact ⟨h1, h2⟩