#### 表 A：FateV2/Error 现有 115 模块 → v3 子目录归类（逐文件）

| # | 现文件（flat） | 目标子目录 | 现命名空间 | 定理 | 文档标题 | 归类依据 |
|---|---|---|---|---:|---|---|
| 1 | `Error/OptimalFit.lean.lean` | `Error/Basic/` | `FateV2.Error.Core` | 10 | # 迁移登记 | 判据最简/拟合最优，对应 v3 Basic/OptimalFit |
| 2 | `Error/BridgeNW.lean.lean` | `Error/Bound/` | `FateV2.ErrorN` | 34 | Error · BridgeNW —— 离散剖面 `ErrProfileN` ↔ 连续剖 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 3 | `Error/ErrorBound.lean.lean` | `Error/Bound/` | `FateV2.Error` | 32 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 4 | `Error/ErrorBoundChain.lean.lean` | `Error/Bound/` | `FateV2.Error` | 32 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 5 | `Error/ErrorBoundChainConsumer.lean.lean` | `Error/Bound/` | `FateV2.Error` | 5 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 6 | `Error/LipschitzFromFinite.lean.lean` | `Error/Bound/` | `FateV2.Error` | 3 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 7 | `Error/LipschitzTransfer.lean.lean` | `Error/Bound/` | `FateV2.Error.LipschitzTransfer` | 8 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 8 | `Error/Loss.lean.lean` | `Error/Bound/` | `FateV2.ErrorN` | 4 | Error · Loss —— 三层损失，都按裁决 K 判 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 9 | `Error/MonoConvReal.lean.lean` | `Error/Bound/` | `FateV2.Error.MonoConvReal` | 3 | Error · **单调收敛的 `Real` 上界版**（专项 T51，从 `Core/ | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 10 | `Error/OptimalityGapTheory.lean.lean` | `Error/Bound/` | `FateV2.Error` | 12 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 11 | `Error/OptimalityPattern.lean.lean` | `Error/Bound/` | `FateV2.Error` | 19 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 12 | `Error/OptimalityThirdInstance.lean.lean` | `Error/Bound/` | `FateV2.Error` | 15 | Error · OptimalityThirdInstance | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 13 | `Error/PipelineLipschitz.lean.lean` | `Error/Bound/` | `FateV2.Error` | 8 | # 目的 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 14 | `Error/Resolution.lean.lean` | `Error/Bound/` | `FateV2.Error` | 5 | Error · Resolution — 分辨率预算 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 15 | `Error/ScoreBound.lean.lean` | `Error/Bound/` | `FateV2.Error` | 2 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 16 | `Error/ScoreK.lean.lean` | `Error/Bound/` | `FateV2.Error` | 5 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 17 | `Error/ShellEscrow.lean.lean` | `Error/Bound/` | `FateV2.Error.Stage2.Escrow` | 9 | Error · ShellEscrow | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 18 | `Error/SteadyErrEstimate.lean.lean` | `Error/Bound/` | `FateV2.Error.SteadyErrEstimate` | 14 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 19 | `Error/SupportBound.lean.lean` | `Error/Bound/` | `FateV2.Error` | 13 | # 迁移登记 | 上界/评分/Lipschitz/支撑界，对应 v3 Bound/ |
| 20 | `Error/ChainBudgetBound.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 22 | # 迁移登记 | 链式误差预算（族内细分 Bound/Chain/） |
| 21 | `Error/ChainErrorBudget.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 19 | # 迁移登记 | 链式误差预算（族内细分 Bound/Chain/） |
| 22 | `Error/ChainErrorBudgetBound.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 18 | # ⚠ 第 214 轮修复登记（编译 4 个 error 的处置，读前必看） | 链式误差预算（族内细分 Bound/Chain/） |
| 23 | `Error/ChainErrorBudgetGrounded.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 24 | # 迁移登记 | 链式误差预算（族内细分 Bound/Chain/） |
| 24 | `Error/ChainErrorBudgetPredN.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 8 | # 任务 G5：把 `ChainErrorBudgetBound` 的 `Measure | 链式误差预算（族内细分 Bound/Chain/） |
| 25 | `Error/ChainErrorBudgetPredNGen.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 8 | # 任务 T2.3 / D：G5 `n` 步误差界 **`ℝ` → 任意范数空间** | 链式误差预算（族内细分 Bound/Chain/） |
| 26 | `Error/ChainErrorBudgetPredNTight.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 3 | # ⚠⚠ 任务 B 结论：原「学习项消去」目标**是假命题**（相关定理已删除） | 链式误差预算（族内细分 Bound/Chain/） |
| 27 | `Error/ChainErrorBudgetTightWiring.lean.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 3 | # ⚠ 五次失败的教训（第 679 / 680 轮） | 链式误差预算（族内细分 Bound/Chain/） |
| 28 | `Error/ErrorBoundE1.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE1` | 7 | print axioms`）。 | 误差界 E 系列（族内细分 Bound/E/） |
| 29 | `Error/ErrorBoundE1Euler.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE1Euler` | 6 | Error · ErrorBoundE1Euler | 误差界 E 系列（族内细分 Bound/E/） |
| 30 | `Error/ErrorBoundE2.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2` | 8 | Error · ErrorBoundE2 | 误差界 E 系列（族内细分 Bound/E/） |
| 31 | `Error/ErrorBoundE2b.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2b` | 5 | print axioms 验证无 sorryAx）： | 误差界 E 系列（族内细分 Bound/E/） |
| 32 | `Error/ErrorBoundE2cFull.lean.lean` | `Error/Bound/E/` | `FateV2.Predict.Stage2.ErrorBoundE2cFull` | 10 | # 与 `ErrorBoundE2c` 的关系 | 误差界 E 系列（族内细分 Bound/E/） |
| 33 | `Error/ErrorBoundE2d.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2d` | 3 | # 证明思路 | 误差界 E 系列（族内细分 Bound/E/） |
| 34 | `Error/ErrorBoundE2f.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2f` | 3 | Error · ErrorBoundE2f | 误差界 E 系列（族内细分 Bound/E/） |
| 35 | `Error/ErrorBoundE3.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE3` | 4 | Error · ErrorBoundE3 | 误差界 E 系列（族内细分 Bound/E/） |
| 36 | `Error/ErrorBoundE4.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE4` | 4 | Error · ErrorBoundE4 | 误差界 E 系列（族内细分 Bound/E/） |
| 37 | `Error/ErrorBoundE4Full.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE4Full` | 5 | Error · ErrorBoundE4Full | 误差界 E 系列（族内细分 Bound/E/） |
| 38 | `Error/ErrorBoundE5.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE5` | 3 | Error · ErrorBoundE5 | 误差界 E 系列（族内细分 Bound/E/） |
| 39 | `Error/ErrorBoundE6.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage0.ErrorBoundE6` | 21 | Error · ErrorBoundE6 | 误差界 E 系列（族内细分 Bound/E/） |
| 40 | `Error/ErrorBoundE78.lean.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE78` | 5 | Error · ErrorBoundE78 | 误差界 E 系列（族内细分 Bound/E/） |
| 41 | `Error/FirstLayerBound.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 21 | # 0  本文件要解决的问题（审计 R249） | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 42 | `Error/FirstLayerCapstone.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 23 | eval` 之外的可复核实例） | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 43 | `Error/FirstLayerExpectation.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 9 | Error · FirstLayerExpectation | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 44 | `Error/FirstLayerExpected.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 10 | # 0  本文件要解决的问题 | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 45 | `Error/FirstLayerExpectedFinal.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | Error · FirstLayerExpectedFinal | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 46 | `Error/FirstLayerExpectedFinalRedundant.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | Error · FirstLayerExpectedFinalRedundant | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 47 | `Error/FirstLayerExpectedGeneral.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | Error · FirstLayerExpectedGeneral | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 48 | `Error/FirstLayerUnified.lean.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 4 | Error · FirstLayerUnified | 第一层误差界（族内细分 Bound/FirstLayer/） |
| 49 | `Error/AdjudicationKUnified.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 17 | Error · AdjudicationKUnified | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 50 | `Error/AudUnivLayer2.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 11 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 51 | `Error/AudUnivLayer2b.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 3 | Error · AudUnivLayer2b | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 52 | `Error/BlockLayerLowerBound.lean.lean` | `Error/Boundary/` | `FateV2.Error.BlockLayerLowerBound` | 6 | Error · BlockLayerLowerBound | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 53 | `Error/Decomposition.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 13 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 54 | `Error/FitBoundary.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 42 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 55 | `Error/FitBoundaryLowerBound.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 23 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 56 | `Error/FitBoundaryLowerBoundConsumer.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 15 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 57 | `Error/FitBoundaryN.lean.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 8 | Error · FitBoundaryN —— 裁决 K 的离散落点 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 58 | `Error/H3LowerBound.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 12 | # 一句话答案 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 59 | `Error/H5AdjudicationK.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 13 | Error · H5AdjudicationK | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 60 | `Error/InfoCompleteness.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 17 | # 迁移登记 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 61 | `Error/UnattainedInfeasible.lean.lean` | `Error/Boundary/` | `FateV2.Error` | 1 | # 迁移登记（自 `误差-拟合过拟合界/lib/ProperFit/Boundary/U | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 62 | `Error/VerdictFull.lean.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 41 | Error · VerdictFull —— 把 `accepts` 补全为**完整裁决 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 63 | `Error/VerdictGeneral.lean.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 38 | Error · VerdictGeneral —— 把裁决 K **推广 / 泛化 /  | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 64 | `Error/VerdictTheory.lean.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 33 | Error · VerdictTheory —— 把裁决 K 从「判据定义」推进到「可用 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 65 | `Error/VerdictUniversal.lean.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 69 | Error · VerdictUniversal —— 把裁决 K 从「误差」推广到任意 | 边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/ |
| 66 | `Error/AcceptsGeneral.lean.lean` | `Error/Composition/` | `FateV2.Error.AcceptsGeneral` | 24 | Error · AcceptsGeneral —— 把裁决 K 的**带宽判据** `a | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 67 | `Error/AttrAcceptable.lean.lean` | `Error/Composition/` | `FateV2.Error` | 17 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 68 | `Error/EndToEndError.lean.lean` | `Error/Composition/` | `FateV2.Error` | 13 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 69 | `Error/ErrBandLink.lean.lean` | `Error/Composition/` | `FateV2.Error` | 27 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 70 | `Error/ErrBandLinkConsumer.lean.lean` | `Error/Composition/` | `FateV2.Error` | 13 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 71 | `Error/ErrDefinitions.lean.lean` | `Error/Composition/` | `FateV2.Error` | 21 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 72 | `Error/ErrProfile.lean.lean` | `Error/Composition/` | `FateV2.Error` | 0 | Error · ErrProfile —— 指向 `ErrProfileN` | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 73 | `Error/ErrProfileFromData.lean.lean` | `Error/Composition/` | `FateV2.Error.ErrProfileFromData` | 14 | Error · ErrProfileFromData —— 把**样本数 `n`** 接 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 74 | `Error/ErrProfileN.lean.lean` | `Error/Composition/` | `FateV2.ErrorN` | 3 | Error · ErrProfileN —— 离散误差剖面 `E_W(γ) = b(γ) | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 75 | `Error/ErrorBand.lean.lean` | `Error/Composition/` | `FateV2.Error` | 5 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 76 | `Error/ErrorCriterion.lean.lean` | `Error/Composition/` | `FateV2.Error` | 19 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 77 | `Error/ErrorCriterionImpliesBound.lean.lean` | `Error/Composition/` | `FateV2.Error` | 32 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 78 | `Error/ErrorCriterionUnified.lean.lean` | `Error/Composition/` | `FateV2.Error` | 38 | # 迁移登记 | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 79 | `Error/ErrorQuadruple.lean.lean` | `Error/Composition/` | `FateV2.Error.Stage2` | 17 | 1 执行： | 误差剖面/判据/端到端组合，对应 v3 Composition/ |
| 80 | `Error/ErrorGraph.lean.lean` | `Error/Dimension/` | `FateV2.Error` | 18 | # 迁移登记 | 误差图/量级维度，对应 v3 Dimension/ |
| 81 | `Error/ErrorMagnitude.lean.lean` | `Error/Dimension/` | `FateV2.Error` | 29 | # 迁移登记 | 误差图/量级维度，对应 v3 Dimension/ |
| 82 | `Error/EstimateErrorBound.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 10 | # 0  本文件要回答的问题（审计 R249 第 2 件） | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 83 | `Error/FinCondIndepSymm.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 5 | Error · FinCondIndepSymm | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 84 | `Error/GaussMarkovScalar.lean.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovScalar` | 9 | # 迁移登记 | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 85 | `Error/GaussMarkovScalarSymm.lean.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovScalarSymm` | 5 | print axioms` 只出 `[propext, Classical.choice | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 86 | `Error/GaussMarkovVector.lean.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovVector` | 12 | # 迁移登记 | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 87 | `Error/ObsErrorRandom.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 5 | # 0. 先说清楚「确定性版」到底是哪一条 | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 88 | `Error/ObsEstSharp.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 8 | # 0. 先说结论（对 H1 的裁决） | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 89 | `Error/ObsEstimationStrongG4Link.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 3 | # 0. 为什么是「新模块 + 新增定理」而不是改 `ObsEstimationStro | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 90 | `Error/ObsEstimationWeakConsumer.lean.lean` | `Error/Estimation/` | `FateV2.Error` | 5 | Error · ObsEstimationWeakConsumer | Gauss-Markov/观测估计，对应 v3 Estimation/ |
| 91 | `Error/GridGeometry.lean.lean` | `Error/Geometry/` | `FateV2.Error.GridGeometry` | 6 | # 迁移登记 | 网格几何/紧单元，对应 v3 Geometry/ |
| 92 | `Error/TightCells.lean.lean` | `Error/Geometry/` | `FateV2.Error.TightCells` | 14 | # 迁移登记 | 网格几何/紧单元，对应 v3 Geometry/ |
| 93 | `Error/CfNecessity.lean.lean` | `Error/Identifiability/` | `FateV2.Error` | 31 | # 0 问题 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 94 | `Error/Dimensions.lean.lean` | `Error/Identifiability/` | `FateV2.Error.Dimensions` | 9 | # 迁移登记 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 95 | `Error/ErrorDimUnified.lean.lean` | `Error/Identifiability/` | `FateV2.Error` | 8 | # 迁移登记 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 96 | `Error/NoiseIdentifiability.lean.lean` | `Error/Identifiability/` | `FateV2.Error` | 7 | # 0. 缺口原文 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 97 | `Error/SigmaDataDependence.lean.lean` | `Error/Identifiability/` | `FateV2.Error` | 6 | # 迁移登记 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 98 | `Error/SigmaFeasible.lean.lean` | `Error/Identifiability/` | `FateV2.Error.SigmaFeasible` | 8 | # 迁移登记 | 可辨识性/维度/反事实必要性，对应 v3 Identifiability/ |
| 99 | `Error/ContinuousEvalQ.lean.lean` | `Error/Loop/` | `FateV2.Error` | 7 | Error · ContinuousEvalQ | 闭环/主循环支撑/噪声链，对应 v3 Loop/ |
| 100 | `Error/Layer1NoisyChain.lean.lean` | `Error/Loop/` | `FateV2.Error` | 20 | Error · Layer1NoisyChain | 闭环/主循环支撑/噪声链，对应 v3 Loop/ |
| 101 | `Error/LoopBound.lean.lean` | `Error/Loop/` | `FateV2.Error` | 6 | Error · LoopBound | 闭环/主循环支撑/噪声链，对应 v3 Loop/ |
| 102 | `Error/LoopBoundReal.lean.lean` | `Error/Loop/` | `FateV2.Error.MainLoop` | 20 | Error · LoopBoundReal | 闭环/主循环支撑/噪声链，对应 v3 Loop/ |
| 103 | `Error/MainLoopSupportBridge.lean.lean` | `Error/Loop/` | `FateV2.Error` | 11 | # 迁移登记 | 闭环/主循环支撑/噪声链，对应 v3 Loop/ |
| 104 | `Error/AICDataPath.lean.lean` | `Error/Sigma/` | `FateV2.ErrorN` | 18 | Error · AICDataPath —— 从 AIC 的**偏差-方差权衡**推出  | σ 的各类来源与收口，对应 v3 Sigma/ |
| 105 | `Error/EtaMaxFromData.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 4 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 106 | `Error/R44SigmaAssembly.lean.lean` | `Error/Sigma/` | `FateV2.Error.R44SigmaAssembly` | 6 | R-44 · 组合层 2：`SigmaLandscape` × `AssemblyGai | σ 的各类来源与收口，对应 v3 Sigma/ |
| 107 | `Error/SigmaEstimation.lean.lean` | `Error/Sigma/` | `FateV2.Error.SigmaEstimation` | 13 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 108 | `Error/SigmaFromAIC.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 26 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 109 | `Error/SigmaFromDomain.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 13 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 110 | `Error/SigmaFromInfoGain.lean.lean` | `Error/Sigma/` | `FateV2.Error.SigmaFromInfoGain` | 13 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 111 | `Error/SigmaGammaFromData.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 12 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 112 | `Error/SigmaLandscape.lean.lean` | `Error/Sigma/` | `FateV2.Error.SigmaLandscape` | 27 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 113 | `Error/SigmaProvider.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 1 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 114 | `Error/SigmaToVerdict.lean.lean` | `Error/Sigma/` | `FateV2.Error.SigmaToVerdict` | 20 | Error · SigmaToVerdict —— 把**样本量 `n`** 接到**裁 | σ 的各类来源与收口，对应 v3 Sigma/ |
| 115 | `Error/SigmaUnified.lean.lean` | `Error/Sigma/` | `FateV2.Error` | 13 | # 迁移登记 | σ 的各类来源与收口，对应 v3 Sigma/ |