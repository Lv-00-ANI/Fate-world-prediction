#### 表 A：留在 Error 的模块 → v3 子目录（跨域的 4 个见 §3.5）

| # | 现文件 | 目标子目录 | 现命名空间 | 定理 | 归类依据 |
|---|---|---|---:|---:|---|
| 1 | `Error/OptimalFit.lean` | `Error/Basic/` | `FateV2.Error.Core` | 10 | v3 实际归类 |
| 2 | `Error/BlockLayerLowerBound.lean` | `Error/Bound/` | `FateV2.Error.BlockLayerLowerBound` | 6 | lead: Bound |
| 3 | `Error/BridgeNW.lean` | `Error/Bound/` | `FateV2.ErrorN` | 34 | v3 实际归类 |
| 4 | `Error/ChainBudgetBound.lean` | `Error/Bound/` | `FateV2.Error` | 21 | v3 实际归类 |
| 5 | `Error/ChainErrorBudget.lean` | `Error/Bound/` | `FateV2.Error` | 19 | v3 实际归类 |
| 6 | `Error/ChainErrorBudgetGrounded.lean` | `Error/Bound/` | `FateV2.Error` | 24 | v3 实际归类 |
| 7 | `Error/ContinuousEvalQ.lean` | `Error/Bound/` | `FateV2.Error` | 7 | **偏离 lead**：ℚ 值 thetaN 递推求值，属上界计算 |
| 8 | `Error/ErrorBound.lean` | `Error/Bound/` | `FateV2.Error` | 32 | v3 实际归类 |
| 9 | `Error/ErrorBoundChain.lean` | `Error/Bound/` | `FateV2.Error` | 31 | v3 实际归类 |
| 10 | `Error/ErrorBoundChainConsumer.lean` | `Error/Bound/` | `FateV2.Error` | 5 | v3 实际归类 |
| 11 | `Error/ErrorQuadruple.lean` | `Error/Bound/` | `FateV2.Error.Stage2` | 16 | lea: Bound |
| 12 | `Error/FitBoundaryN.lean` | `Error/Bound/` | `FateV2.ErrorN` | 8 | v3 实际归类 |
| 13 | `Error/H3LowerBound.lean` | `Error/Bound/` | `FateV2.Error` | 12 | lead: Bound |
| 14 | `Error/H5AdjudicationK.lean` | `Error/Bound/` | `FateV2.Error` | 13 | lead: Bound |
| 15 | `Error/LipschitzFromFinite.lean` | `Error/Bound/` | `FateV2.Error` | 3 | v3 实际归类 |
| 16 | `Error/LipschitzTransfer.lean` | `Error/Bound/` | `FateV2.Error.LipschitzTransfer` | 8 | v3 实际归类 |
| 17 | `Error/LoopBound.lean` | `Error/Bound/` | `FateV2.Error` | 6 | 跨域 Rules，lead: Bound |
| 18 | `Error/LoopBoundReal.lean` | `Error/Bound/` | `FateV2.Error.MainLoop` | 19 | 跨域 Loop，lead: Bound |
| 19 | `Error/Loss.lean` | `Error/Bound/` | `FateV2.ErrorN` | 4 | v3 实际归类 |
| 20 | `Error/MonoConvReal.lean` | `Error/Bound/` | `FateV2.Error.MonoConvReal` | 3 | v3 实际归类 |
| 21 | `Error/OptimalityGapTheory.lean` | `Error/Bound/` | `FateV2.Error` | 12 | v3 实际归类 |
| 22 | `Error/OptimalityPattern.lean` | `Error/Bound/` | `FateV2.Error` | 19 | v3 实际归类 |
| 23 | `Error/OptimalityThirdInstance.lean` | `Error/Bound/` | `FateV2.Error` | 15 | 跨域 Predict，lead: Bound |
| 24 | `Error/PipelineLipschitz.lean` | `Error/Bound/` | `FateV2.Error` | 8 | lead: Bound |
| 25 | `Error/Resolution.lean` | `Error/Bound/` | `FateV2.Error` | 5 | v3 实际归类 |
| 26 | `Error/ScoreBound.lean` | `Error/Bound/` | `FateV2.Error` | 1 | v3 实际归类 |
| 27 | `Error/ScoreK.lean` | `Error/Bound/` | `FateV2.Error` | 5 | v3 实际归类 |
| 28 | `Error/SteadyErrEstimate.lean` | `Error/Bound/` | `FateV2.Error.SteadyErrEstimate` | 14 | v3 实际归类 |
| 29 | `Error/SupportBound.lean` | `Error/Bound/` | `FateV2.Error` | 13 | v3 实际归类 |
| 30 | `Error/ChainErrorBudgetBound.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 18 | 链式误差预算 |
| 31 | `Error/ChainErrorBudgetPredN.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 8 | 链式误差预算 |
| 32 | `Error/ChainErrorBudgetPredNGen.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 8 | 链式误差预算 |
| 33 | `Error/ChainErrorBudgetPredNTight.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 3 | 链式误差预算 |
| 34 | `Error/ChainErrorBudgetTightWiring.lean` | `Error/Bound/Chain/` | `FateV2.Error` | 3 | 链式误差预算 |
| 35 | `Error/ErrorBoundE1.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE1` | 7 | 误差界 E 系列 |
| 36 | `Error/ErrorBoundE1Euler.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE1Euler` | 6 | 误差界 E 系列 |
| 37 | `Error/ErrorBoundE2.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2` | 8 | 误差界 E 系列 |
| 38 | `Error/ErrorBoundE2b.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2b` | 5 | 误差界 E 系列 |
| 39 | `Error/ErrorBoundE2cFull.lean` | `Error/Bound/E/` | `FateV2.Predict.Stage2.ErrorBoundE2cFull` | 10 | 误差界 E 系列 |
| 40 | `Error/ErrorBoundE2d.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2d` | 3 | 误差界 E 系列 |
| 41 | `Error/ErrorBoundE2f.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE2f` | 3 | 误差界 E 系列 |
| 42 | `Error/ErrorBoundE3.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE3` | 4 | 误差界 E 系列 |
| 43 | `Error/ErrorBoundE4.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE4` | 4 | 误差界 E 系列 |
| 44 | `Error/ErrorBoundE4Full.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE4Full` | 5 | 误差界 E 系列 |
| 45 | `Error/ErrorBoundE5.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE5` | 3 | 误差界 E 系列 |
| 46 | `Error/ErrorBoundE6.lean` | `Error/Bound/E/` | `FateV2.Error.Stage0.ErrorBoundE6` | 21 | 误差界 E 系列 |
| 47 | `Error/ErrorBoundE78.lean` | `Error/Bound/E/` | `FateV2.Error.Stage2.ErrorBoundE78` | 5 | 误差界 E 系列 |
| 48 | `Error/FirstLayerBound.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 20 | 第一层误差界 |
| 49 | `Error/FirstLayerCapstone.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 23 | 第一层误差界 |
| 50 | `Error/FirstLayerExpectation.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 9 | 第一层误差界 |
| 51 | `Error/FirstLayerExpected.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 10 | 第一层误差界 |
| 52 | `Error/FirstLayerExpectedFinal.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | 第一层误差界 |
| 53 | `Error/FirstLayerExpectedFinalRedundant.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | 第一层误差界 |
| 54 | `Error/FirstLayerExpectedGeneral.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 3 | 第一层误差界 |
| 55 | `Error/FirstLayerUnified.lean` | `Error/Bound/FirstLayer/` | `FateV2.Error` | 4 | 第一层误差界 |
| 56 | `Error/AdjudicationKUnified.lean` | `Error/Boundary/` | `FateV2.Error` | 17 | lead: Boundary（裁决层谱） |
| 57 | `Error/AudUnivLayer2.lean` | `Error/Boundary/` | `FateV2.Error` | 11 | **偏离 lead**：内容为 univ_* 边界定理，比照 v3 UniversalBoundary 归 Boundary |
| 58 | `Error/AudUnivLayer2b.lean` | `Error/Boundary/` | `FateV2.Error` | 3 | **偏离 lead**：同上 |
| 59 | `Error/Decomposition.lean` | `Error/Boundary/` | `FateV2.Error` | 13 | v3 实际归类 |
| 60 | `Error/FitBoundary.lean` | `Error/Boundary/` | `FateV2.Error` | 42 | v3 实际归类 |
| 61 | `Error/FitBoundaryLowerBound.lean` | `Error/Boundary/` | `FateV2.Error` | 23 | v3 实际归类 |
| 62 | `Error/FitBoundaryLowerBoundConsumer.lean` | `Error/Boundary/` | `FateV2.Error` | 15 | v3 实际归类 |
| 63 | `Error/InfoCompleteness.lean` | `Error/Boundary/` | `FateV2.Error` | 17 | v3 实际归类 |
| 64 | `Error/UnattainedInfeasible.lean` | `Error/Boundary/` | `FateV2.Error` | 1 | v3 实际归类 |
| 65 | `Error/VerdictFull.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 41 | v3 实际归类 |
| 66 | `Error/VerdictGeneral.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 38 | v3 实际归类 |
| 67 | `Error/VerdictTheory.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 33 | v3 实际归类 |
| 68 | `Error/VerdictUniversal.lean` | `Error/Boundary/` | `FateV2.ErrorN` | 69 | v3 实际归类 |
| 69 | `Error/AcceptsGeneral.lean` | `Error/Composition/` | `FateV2.Error.AcceptsGeneral` | 24 | v3 实际归类 |
| 70 | `Error/AttrAcceptable.lean` | `Error/Composition/` | `FateV2.Error` | 17 | v3 实际归类 |
| 71 | `Error/EndToEndError.lean` | `Error/Composition/` | `FateV2.Error` | 13 | v3 实际归类 |
| 72 | `Error/ErrBandLink.lean` | `Error/Composition/` | `FateV2.Error` | 27 | v3 实际归类 |
| 73 | `Error/ErrBandLinkConsumer.lean` | `Error/Composition/` | `FateV2.Error` | 13 | v3 实际归类 |
| 74 | `Error/ErrDefinitions.lean` | `Error/Composition/` | `FateV2.Error` | 21 | v3 实际归类 |
| 75 | `Error/ErrProfile.lean` | `Error/Composition/` | `FateV2.Error` | 0 | v3 实际归类 |
| 76 | `Error/ErrProfileFromData.lean` | `Error/Composition/` | `FateV2.Error.ErrProfileFromData` | 14 | v3 实际归类 |
| 77 | `Error/ErrProfileN.lean` | `Error/Composition/` | `FateV2.ErrorN` | 3 | v3 实际归类 |
| 78 | `Error/ErrorBand.lean` | `Error/Composition/` | `FateV2.Error` | 5 | v3 实际归类 |
| 79 | `Error/ErrorCriterion.lean` | `Error/Composition/` | `FateV2.Error` | 19 | v3 实际归类 |
| 80 | `Error/ErrorCriterionImpliesBound.lean` | `Error/Composition/` | `FateV2.Error` | 32 | v3 实际归类 |
| 81 | `Error/ErrorCriterionUnified.lean` | `Error/Composition/` | `FateV2.Error` | 38 | v3 实际归类 |
| 82 | `Error/FinCondIndepSymm.lean` | `Error/Composition/` | `FateV2.Error` | 5 | 自含；lead: Composition/顶层 |
| 83 | `Error/ShellEscrow.lean` | `Error/Composition/` | `FateV2.Error.Stage2.Escrow` | 9 | 预算托管组合，lead: Composition |
| 84 | `Error/ErrorGraph.lean` | `Error/Dimension/` | `FateV2.Error` | 18 | v3 实际归类 |
| 85 | `Error/ErrorMagnitude.lean` | `Error/Dimension/` | `FateV2.Error` | 29 | v3 实际归类 |
| 86 | `Error/EstimateErrorBound.lean` | `Error/Estimation/` | `FateV2.Error` | 10 | 估计侧误差界 |
| 87 | `Error/GaussMarkovScalar.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovScalar` | 9 | v3 实际归类 |
| 88 | `Error/GaussMarkovScalarSymm.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovScalarSymm` | 5 | Gauss-Markov 对称 |
| 89 | `Error/GaussMarkovVector.lean` | `Error/Estimation/` | `FateV2.Error.GaussMarkovVector` | 12 | v3 实际归类 |
| 90 | `Error/ObsErrorRandom.lean` | `Error/Estimation/` | `FateV2.Error` | 4 | 估计 |
| 91 | `Error/ObsEstSharp.lean` | `Error/Estimation/` | `FateV2.Error` | 7 | 估计 |
| 92 | `Error/ObsEstimationStrongG4Link.lean` | `Error/Estimation/` | `FateV2.Error` | 1 | 估计 |
| 93 | `Error/ObsEstimationWeakConsumer.lean` | `Error/Estimation/` | `FateV2.Error` | 5 | 估计 |
| 94 | `Error/CfNecessity.lean` | `Error/Identifiability/` | `FateV2.Error` | 31 | **偏离 lead**：反事实必要性=因果可辨识，且跨 Predict |
| 95 | `Error/Dimensions.lean` | `Error/Identifiability/` | `FateV2.Error.Dimensions` | 9 | v3 实际归类 |
| 96 | `Error/ErrorDimUnified.lean` | `Error/Identifiability/` | `FateV2.Error` | 8 | v3 实际归类 |
| 97 | `Error/NoiseIdentifiability.lean` | `Error/Identifiability/` | `FateV2.Error` | 7 | 噪声可辨识 |
| 98 | `Error/SigmaDataDependence.lean` | `Error/Identifiability/` | `FateV2.Error` | 6 | v3 实际归类 |
| 99 | `Error/SigmaFeasible.lean` | `Error/Identifiability/` | `FateV2.Error.SigmaFeasible` | 8 | v3 实际归类 |
| 100 | `Error/SigmaProvider.lean` | `Error/Identifiability/` | `FateV2.Error` | 1 | v3 实际归类 |
| 101 | `Error/AICDataPath.lean` | `Error/Sigma/` | `FateV2.ErrorN` | 18 | v3 实际归类 |
| 102 | `Error/EtaMaxFromData.lean` | `Error/Sigma/` | `FateV2.Error` | 4 | v3 实际归类 |
| 103 | `Error/R44SigmaAssembly.lean` | `Error/Sigma/` | `FateV2.Error.R44SigmaAssembly` | 6 | σ 组合装配 |
| 104 | `Error/SigmaEstimation.lean` | `Error/Sigma/` | `FateV2.Error.SigmaEstimation` | 13 | v3 实际归类 |
| 105 | `Error/SigmaFromAIC.lean` | `Error/Sigma/` | `FateV2.Error` | 26 | v3 实际归类 |
| 106 | `Error/SigmaFromDomain.lean` | `Error/Sigma/` | `FateV2.Error` | 13 | v3 实际归类 |
| 107 | `Error/SigmaFromInfoGain.lean` | `Error/Sigma/` | `FateV2.Error.SigmaFromInfoGain` | 13 | v3 实际归类 |
| 108 | `Error/SigmaGammaFromData.lean` | `Error/Sigma/` | `FateV2.Error` | 12 | v3 实际归类 |
| 109 | `Error/SigmaLandscape.lean` | `Error/Sigma/` | `FateV2.Error.SigmaLandscape` | 27 | v3 实际归类 |
| 110 | `Error/SigmaToVerdict.lean` | `Error/Sigma/` | `FateV2.Error.SigmaToVerdict` | 20 | v3 实际归类 |
| 111 | `Error/SigmaUnified.lean` | `Error/Sigma/` | `FateV2.Error` | 13 | v3 实际归类 |