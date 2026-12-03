#### 表 1-2a：全部 113 个 ProperFit 模块 ↔ FateV2 对应（逐模块）

| # | A 模块 (ProperFit/) | B 对应 (FateV2/) | 状态 | A定理 | B定理 | A行 | B行 | 定理集一致 | Legacy有祖先 |
|---|---|---|---|---:|---:|---:|---:|:--:|:--:|
| 1 | Basic/Basic.lean | Modeling/Basic.lean | 改名/跨域(同名) | 0 | 0 | 234 | 368 | 是 | 有 |
| 2 | Basic/CoreBasics.lean | Modeling/CoreBasics.lean | 改名/跨域(同名) | 0 | 0 | 79 | 76 | 是 | — |
| 3 | Basic/OptimalFit.lean | Error/OptimalFit.lean | 同名对应 | 10 | 10 | 161 | 160 | 是 | — |
| 4 | Bound/BridgeNW.lean | Error/BridgeNW.lean | 同名对应 | 35 | 34 | 521 | 604 | 否 | — |
| 5 | Bound/ChainBudgetBound.lean | Error/ChainBudgetBound.lean | 同名对应 | 25 | 23 | 392 | 575 | 否 | 有 |
| 6 | Bound/ChainErrorBudget.lean | Error/ChainErrorBudget.lean | 同名对应 | 19 | 19 | 340 | 434 | 是 | 有 |
| 7 | Bound/ChainErrorBudgetGrounded.lean | Error/ChainErrorBudgetGrounded.lean | 同名对应 | 24 | 24 | 443 | 595 | 是 | 有 |
| 8 | Bound/ErrorBound.lean | Error/ErrorBound.lean | 同名对应 | 32 | 32 | 653 | 779 | 是 | 有 |
| 9 | Bound/ErrorBoundChain.lean | Error/ErrorBoundChain.lean | 同名对应 | 31 | 32 | 548 | 656 | 是 | 有 |
| 10 | Bound/ErrorBoundChainConsumer.lean | Error/ErrorBoundChainConsumer.lean | 同名对应 | 5 | 5 | 131 | 152 | 是 | 有 |
| 11 | Bound/FitBoundaryN.lean | Error/FitBoundaryN.lean | 同名对应 | 8 | 8 | 159 | 156 | 是 | — |
| 12 | Bound/LipschitzFromFinite.lean | Error/LipschitzFromFinite.lean | 同名对应 | 3 | 3 | 163 | 218 | 是 | 有 |
| 13 | Bound/LipschitzTransfer.lean | Error/LipschitzTransfer.lean | 同名对应 | 15 | 9 | 337 | 196 | 否 | — |
| 14 | Bound/LipschitzTransferGap.lean | **（全 FateV2 均无同名）** | **仅A有** | 9 | - | 132 | - | - | — |
| 15 | Bound/LipschitzTransferSup.lean | **（全 FateV2 均无同名）** | **仅A有** | 16 | - | 302 | - | - | — |
| 16 | Bound/Loss.lean | Error/Loss.lean | 同名对应 | 4 | 4 | 118 | 111 | 是 | — |
| 17 | Bound/MonoConvReal.lean | Error/MonoConvReal.lean | 同名对应 | 3 | 3 | 102 | 156 | 是 | — |
| 18 | Bound/MultiClass.lean | **（全 FateV2 均无同名）** | **仅A有** | 27 | - | 499 | - | - | — |
| 19 | Bound/OptimalityGapTheory.lean | Error/OptimalityGapTheory.lean | 同名对应 | 13 | 12 | 239 | 251 | 否 | 有 |
| 20 | Bound/OptimalityPattern.lean | Error/OptimalityPattern.lean | 同名对应 | 19 | 19 | 393 | 510 | 是 | 有 |
| 21 | Bound/Resolution.lean | Error/Resolution.lean | 同名对应 | 0 | 5 | 32 | 161 | 否 | — |
| 22 | Bound/ResolutionBudget.lean | **（全 FateV2 均无同名）** | **仅A有** | 6 | - | 104 | - | - | — |
| 23 | Bound/ScoreBound.lean | Error/ScoreBound.lean | 同名对应 | 1 | 2 | 65 | 103 | 否 | 有 |
| 24 | Bound/ScoreK.lean | Error/ScoreK.lean | 同名对应 | 5 | 5 | 152 | 125 | 是 | 有 |
| 25 | Bound/SteadyErrEstimate.lean | Error/SteadyErrEstimate.lean | 同名对应 | 14 | 14 | 284 | 394 | 是 | 有 |
| 26 | Bound/SupportBound.lean | Error/SupportBound.lean | 同名对应 | 13 | 13 | 376 | 408 | 是 | 有 |
| 27 | Boundary/BoundaryStrictBoth.lean | **（全 FateV2 均无同名）** | **仅A有** | 9 | - | 157 | - | - | — |
| 28 | Boundary/CarrierBridge.lean | **（全 FateV2 均无同名）** | **仅A有** | 25 | - | 410 | - | - | — |
| 29 | Boundary/ConstraintMonotone.lean | **（全 FateV2 均无同名）** | **仅A有** | 1 | - | 23 | - | - | — |
| 30 | Boundary/Decidability.lean | **（全 FateV2 均无同名）** | **仅A有** | 22 | - | 334 | - | - | — |
| 31 | Boundary/Decomposition.lean | Error/Decomposition.lean | 同名对应 | 13 | 13 | 274 | 311 | 是 | — |
| 32 | Boundary/FitBoundary.lean | Error/FitBoundary.lean | 同名对应 | 42 | 42 | 885 | 1018 | 是 | 有 |
| 33 | Boundary/FitBoundaryLowerBound.lean | Error/FitBoundaryLowerBound.lean | 同名对应 | 23 | 23 | 593 | 790 | 是 | 有 |
| 34 | Boundary/FitBoundaryLowerBoundConsumer.lean | Error/FitBoundaryLowerBoundConsumer.lean | 同名对应 | 15 | 15 | 224 | 273 | 是 | 有 |
| 35 | Boundary/InfoCompleteness.lean | Error/InfoCompleteness.lean | 同名对应 | 17 | 17 | 275 | 336 | 是 | — |
| 36 | Boundary/ProfileDetermined.lean | **（全 FateV2 均无同名）** | **仅A有** | 2 | - | 26 | - | - | — |
| 37 | Boundary/ScaleTheory.lean | **（全 FateV2 均无同名）** | **仅A有** | 37 | - | 634 | - | - | — |
| 38 | Boundary/ScaleTheoryImage.lean | **（全 FateV2 均无同名）** | **仅A有** | 10 | - | 185 | - | - | — |
| 39 | Boundary/Spectrum.lean | **（全 FateV2 均无同名）** | **仅A有** | 47 | - | 600 | - | - | — |
| 40 | Boundary/Stability.lean | **（全 FateV2 均无同名）** | **仅A有** | 33 | - | 611 | - | - | — |
| 41 | Boundary/UnattainedInfeasible.lean | Error/UnattainedInfeasible.lean | 同名对应 | 1 | 1 | 34 | 40 | 是 | — |
| 42 | Boundary/UniversalBoundary.lean | **（全 FateV2 均无同名）** | **仅A有** | 2 | - | 78 | - | - | — |
| 43 | Boundary/VerdictFull.lean | Error/VerdictFull.lean | 同名对应 | 41 | 41 | 533 | 794 | 是 | — |
| 44 | Boundary/VerdictGeneral.lean | Error/VerdictGeneral.lean | 同名对应 | 38 | 38 | 664 | 711 | 是 | — |
| 45 | Boundary/VerdictTheory.lean | Error/VerdictTheory.lean | 同名对应 | 33 | 33 | 536 | 748 | 是 | — |
| 46 | Boundary/VerdictUniversal.lean | Error/VerdictUniversal.lean | 同名对应 | 69 | 69 | 724 | 756 | 是 | — |
| 47 | Composition/AcceptsGeneral.lean | Error/AcceptsGeneral.lean | 同名对应 | 24 | 24 | 526 | 635 | 是 | — |
| 48 | Composition/AttrAcceptable.lean | Error/AttrAcceptable.lean | 同名对应 | 17 | 17 | 146 | 136 | 是 | 有 |
| 49 | Composition/BandComposition.lean | **（全 FateV2 均无同名）** | **仅A有** | 9 | - | 165 | - | - | — |
| 50 | Composition/BandCompositionGeneral.lean | **（全 FateV2 均无同名）** | **仅A有** | 7 | - | 158 | - | - | — |
| 51 | Composition/BandCompositionIndexed.lean | **（全 FateV2 均无同名）** | **仅A有** | 7 | - | 149 | - | - | — |
| 52 | Composition/BandMinimalHypotheses.lean | **（全 FateV2 均无同名）** | **仅A有** | 10 | - | 212 | - | - | — |
| 53 | Composition/BandScale.lean | **（全 FateV2 均无同名）** | **仅A有** | 6 | - | 127 | - | - | — |
| 54 | Composition/BandToleranceSharp.lean | **（全 FateV2 均无同名）** | **仅A有** | 5 | - | 146 | - | - | — |
| 55 | Composition/BoundWriteBack.lean | Loop/BoundWriteBack.lean | 改名/跨域(同名) | 40 | 40 | 813 | 898 | 是 | 有 |
| 56 | Composition/EndToEnd.lean | Loop/EndToEnd.lean | 改名/跨域(同名) | 15 | 15 | 485 | 564 | 是 | 有 |
| 57 | Composition/EndToEndBoundFixed.lean | Loop/EndToEndBoundFixed.lean | 改名/跨域(同名) | 26 | 26 | 638 | 705 | 是 | 有 |
| 58 | Composition/EndToEndError.lean | Error/EndToEndError.lean | 同名对应 | 13 | 13 | 276 | 321 | 是 | 有 |
| 59 | Composition/ErrBandLink.lean | Error/ErrBandLink.lean | 同名对应 | 27 | 27 | 359 | 392 | 是 | 有 |
| 60 | Composition/ErrBandLinkConsumer.lean | Error/ErrBandLinkConsumer.lean | 同名对应 | 15 | 14 | 384 | 456 | 否 | 有 |
| 61 | Composition/ErrDefinitions.lean | Error/ErrDefinitions.lean | 同名对应 | 21 | 21 | 316 | 332 | 是 | 有 |
| 62 | Composition/ErrProfile.lean | Error/ErrProfile.lean | 同名对应 | 0 | 0 | 31 | 35 | 是 | — |
| 63 | Composition/ErrProfileFromData.lean | Error/ErrProfileFromData.lean | 同名对应 | 14 | 14 | 281 | 428 | 是 | — |
| 64 | Composition/ErrProfileN.lean | Error/ErrProfileN.lean | 同名对应 | 3 | 3 | 84 | 87 | 是 | — |
| 65 | Composition/ErrorBand.lean | Error/ErrorBand.lean | 同名对应 | 5 | 5 | 109 | 132 | 是 | 有 |
| 66 | Composition/ErrorCriterion.lean | Error/ErrorCriterion.lean | 同名对应 | 19 | 19 | 221 | 217 | 是 | 有 |
| 67 | Composition/ErrorCriterionImpliesBound.lean | Error/ErrorCriterionImpliesBound.lean | 同名对应 | 32 | 32 | 520 | 606 | 是 | 有 |
| 68 | Composition/ErrorCriterionUnified.lean | Error/ErrorCriterionUnified.lean | 同名对应 | 38 | 38 | 462 | 454 | 是 | 有 |
| 69 | Constructive.lean | **（全 FateV2 均无同名）** | **仅A有** | 13 | - | 203 | - | - | — |
| 70 | Dimension/ErrorGraph.lean | Error/ErrorGraph.lean | 同名对应 | 18 | 18 | 363 | 408 | 是 | 有 |
| 71 | Dimension/ErrorMagnitude.lean | Error/ErrorMagnitude.lean | 同名对应 | 33 | 33 | 537 | 650 | 是 | 有 |
| 72 | Estimation/GaussMarkovScalar.lean | Error/GaussMarkovScalar.lean | 同名对应 | 9 | 9 | 289 | 393 | 是 | 有 |
| 73 | Estimation/GaussMarkovVector.lean | Error/GaussMarkovVector.lean | 同名对应 | 12 | 12 | 361 | 443 | 是 | 有 |
| 74 | Estimation/ObsEstimationStrong.lean | Modeling/ObsEstimationStrong.lean | 改名/跨域(同名) | 27 | 27 | 551 | 711 | 是 | 有 |
| 75 | Estimation/ObsEstimationWeak.lean | Modeling/ObsEstimationWeak.lean | 改名/跨域(同名) | 25 | 25 | 373 | 458 | 是 | 有 |
| 76 | Founding/Frame.lean | Model/Frame.lean | 改名/跨域(同名) | 15 | 15 | 537 | 916 | 是 | 有 |
| 77 | Founding/TrajGenDeterministic.lean | Model/TrajGenDeterministic.lean | 改名/跨域(同名) | 14 | 14 | 361 | 422 | 是 | 有 |
| 78 | Founding/WiringConvergence.lean | Loop/WiringConvergence.lean | 改名/跨域(同名) | 17 | 17 | 485 | 540 | 是 | 有 |
| 79 | Founding/WorldModel.lean | Predict/WorldModel.lean | 改名/跨域(同名) | 6 | 6 | 371 | 527 | 是 | 有 |
| 80 | Founding/WorldScenario.lean | Predict/WorldScenario.lean | 改名/跨域(同名) | 3 | 3 | 134 | 158 | 是 | 有 |
| 81 | Geometry/FCA.lean | Rules/FCA.lean | 改名/跨域(同名) | 14 | 14 | 210 | 283 | 是 | 有 |
| 82 | Geometry/FormalContext.lean | Rules/FormalContext.lean | 改名/跨域(同名) | 11 | 11 | 220 | 227 | 是 | — |
| 83 | Geometry/GridGeometry.lean | Error/GridGeometry.lean | 同名对应 | 6 | 6 | 171 | 177 | 是 | — |
| 84 | Geometry/TightCells.lean | Error/TightCells.lean | 同名对应 | 14 | 14 | 335 | 326 | 是 | — |
| 85 | Identifiability/Dimensions.lean | Error/Dimensions.lean | 同名对应 | 9 | 9 | 181 | 187 | 是 | — |
| 86 | Identifiability/ErrorDimUnified.lean | Error/ErrorDimUnified.lean | 同名对应 | 8 | 8 | 203 | 234 | 是 | 有 |
| 87 | Identifiability/SigmaDataDependence.lean | Error/SigmaDataDependence.lean | 同名对应 | 6 | 6 | 188 | 226 | 是 | 有 |
| 88 | Identifiability/SigmaFeasible.lean | Error/SigmaFeasible.lean | 同名对应 | 8 | 8 | 190 | 216 | 是 | — |
| 89 | Identifiability/SigmaProvider.lean | Error/SigmaProvider.lean | 同名对应 | 1 | 1 | 46 | 50 | 是 | — |
| 90 | Loop/ClosedLoopNoisy.lean | Loop/ClosedLoopNoisy.lean | 改名/跨域(同名) | 26 | 26 | 589 | 691 | 是 | 有 |
| 91 | Loop/Convergence.lean | Loop/Convergence.lean | 改名/跨域(同名) | 34 | 34 | 597 | 696 | 是 | — |
| 92 | Loop/ConvergenceOptimal.lean | Loop/ConvergenceOptimal.lean | 改名/跨域(同名) | 13 | 13 | 284 | 393 | 是 | 有 |
| 93 | Loop/MainLoop.lean | Loop/MainLoop.lean | 改名/跨域(同名) | 25 | 25 | 457 | 520 | 是 | 有 |
| 94 | Loop/MainLoopSupportBridge.lean | Error/MainLoopSupportBridge.lean | 同名对应 | 11 | 11 | 324 | 400 | 是 | 有 |
| 95 | Loop/OptimalEta.lean | Loop/OptimalEta.lean | 改名/跨域(同名) | 24 | 24 | 427 | 522 | 是 | 有 |
| 96 | Loop/OptimalStop.lean | Loop/OptimalStop.lean | 改名/跨域(同名) | 28 | 24 | 513 | 602 | 否 | — |
| 97 | Loop/OptimalityChain.lean | Loop/OptimalityChain.lean | 改名/跨域(同名) | 13 | 13 | 371 | 495 | 是 | 有 |
| 98 | Loop/Residual.lean | Loop/Residual.lean | 改名/跨域(同名) | 3 | 3 | 76 | 77 | 是 | — |
| 99 | Loop/ResidualLoop.lean | Loop/ResidualLoop.lean | 改名/跨域(同名) | 21 | 21 | 509 | 608 | 是 | 有 |
| 100 | Loop/TauParametric.lean | Loop/TauParametric.lean | 改名/跨域(同名) | 5 | 5 | 143 | 162 | 是 | 有 |
| 101 | Loop/WriteBack.lean | Loop/WriteBack.lean | 改名/跨域(同名) | 6 | 6 | 125 | 132 | 是 | — |
| 102 | Sigma/AICDataPath.lean | Error/AICDataPath.lean | 同名对应 | 18 | 18 | 383 | 477 | 是 | — |
| 103 | Sigma/EtaMaxFromData.lean | Error/EtaMaxFromData.lean | 同名对应 | 4 | 4 | 129 | 260 | 是 | 有 |
| 104 | Sigma/SigmaEstimation.lean | Error/SigmaEstimation.lean | 同名对应 | 13 | 13 | 331 | 423 | 是 | 有 |
| 105 | Sigma/SigmaFromAIC.lean | Error/SigmaFromAIC.lean | 同名对应 | 26 | 26 | 577 | 802 | 是 | 有 |
| 106 | Sigma/SigmaFromDomain.lean | Error/SigmaFromDomain.lean | 同名对应 | 13 | 13 | 275 | 390 | 是 | 有 |
| 107 | Sigma/SigmaFromInfoGain.lean | Error/SigmaFromInfoGain.lean | 同名对应 | 13 | 13 | 252 | 323 | 是 | 有 |
| 108 | Sigma/SigmaFromSequence.lean | **（全 FateV2 均无同名）** | **仅A有** | 11 | - | 235 | - | - | — |
| 109 | Sigma/SigmaGammaFromData.lean | Error/SigmaGammaFromData.lean | 同名对应 | 18 | 12 | 325 | 350 | 否 | 有 |
| 110 | Sigma/SigmaLandscape.lean | Error/SigmaLandscape.lean | 同名对应 | 27 | 27 | 486 | 762 | 是 | 有 |
| 111 | Sigma/SigmaNotEndpointDetermined.lean | **（全 FateV2 均无同名）** | **仅A有** | 8 | - | 135 | - | - | — |
| 112 | Sigma/SigmaToVerdict.lean | Error/SigmaToVerdict.lean | 同名对应 | 20 | 20 | 325 | 509 | 是 | — |
| 113 | Sigma/SigmaUnified.lean | Error/SigmaUnified.lean | 同名对应 | 7 | 13 | 217 | 585 | 否 | 有 |