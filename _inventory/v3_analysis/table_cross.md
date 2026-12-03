#### 表 D：9 个边界模块的最终归属（含跨域）

| 模块 | 现命名空间 | 定理 | 归属判定 | 目标位置 | 新模块 id | 新命名空间 | 需同步改的外部引用 |
|---|---|---:|---|---|---|---|---|
| `GridGeometry` | `FateV2.Error.GridGeometry` | 6 | 必须迁（本质几何） | `FateV2/Rules/` | `FateWorld.FateV2.Rules.GridGeometry` | `FateV2.Rules.GridGeometry` | `GroupA.lean`; `Integration/PlumbingLayerCapstone.lean` |
| `TightCells` | `FateV2.Error.TightCells` | 14 | 必须迁（本质几何） | `FateV2/Rules/` | `FateWorld.FateV2.Rules.TightCells` | `FateV2.Rules.TightCells` | `GroupA.lean`; `Integration/ErrProfileCellsCapstone.lean` |
| `MainLoopSupportBridge` | `FateV2.Error / MainLoopSupport` | 11 | 可留可迁（建议迁：主循环桥） | `FateV2/Loop/` | `FateWorld.FateV2.Loop.MainLoopSupportBridge` | `FateV2.Loop.MainLoopSupport` | `GroupA.lean`; `Integration/SupportInvarianceCapstone.lean` |
| `Layer1NoisyChain` | `FateV2.Error / Layer1NoisyChain` | 20 | 可留可迁（建议迁：重度依赖 Loop） | `FateV2/Loop/` | `FateWorld.FateV2.Loop.Layer1NoisyChain` | `FateV2.Loop.Layer1NoisyChain` | `Integration/Layer1FourOpsCapstone.lean`; `Predict/Layer1NoisyExpected.lean` |
| `OptimalFit` | `FateV2.Error.Core` | 10 | 必须留 Error（v3 Basic） | `Error/Basic/` | `FateWorld.FateV2.Error.OptimalFit` | `FateV2.Error.Core` | `GroupA.lean`; `Integration/FormalContextOptimalCapstone.lean` |
| `OptimalityGapTheory` | `FateV2.Error / OptimalityGapTheory` | 12 | 必须留 Error（本质最优性间隙=误差界） | `Error/Bound/` | `FateWorld.FateV2.Error.OptimalityGapTheory` | `FateV2.Error.OptimalityGapTheory` | `GroupA.lean`; `Loop/WorldModelSynthesis.lean` |
| `OptimalityPattern` | `FateV2.Error / OptimalityPattern / GaussMarkovInstance / OptimalEtaInstance` | 19 | 必须留 Error | `Error/Bound/` | `FateWorld.FateV2.Error.OptimalityPattern` | `FateV2.Error.OptimalityPattern` | `GroupA.lean` |
| `OptimalityThirdInstance` | `FateV2.Error / FitExpThirdInstance / InterventionNegative / FitWNegative` | 15 | 必须留 Error | `Error/Bound/` | `FateWorld.FateV2.Error.OptimalityThirdInstance` | `FateV2.Error.OptimalityThirdInstance` | `Loop/MainChainConsumer.lean` |
| `FinCondIndepSymm` | `FateV2.Error / FinCondIndepSymm` | 6 | 可留可迁（建议留：0 引用，主题=条件独立） | `Error/Composition/` | `FateWorld.FateV2.Error.FinCondIndepSymm` | `FateV2.Error.FinCondIndepSymm` | **无（0 引用）** |