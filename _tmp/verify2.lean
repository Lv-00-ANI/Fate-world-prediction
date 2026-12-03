import FateWorld.FateV2.Loop.EndToEndSigma
open FateV2.Loop.EndToEndSigma

-- 停止条件：σ=2，残差恰为 1（下界 σ/2），任何回写都掉出
example (η : ℝ) (h1 : 0 < η) (h2 : η < 2) (h3 : η ≠ 1) :
    |(1 - η) * (1:ℝ)| < 2 / 2 :=
  writeback_leaves_band_at_boundary (by norm_num) h1 h2 h3 1 (by norm_num)

-- 具体：η=1/2 时 |0.5*1| = 0.5 < 1 ✔
example : |(1 - (1/2:ℝ)) * (1:ℝ)| < 1 := by norm_num