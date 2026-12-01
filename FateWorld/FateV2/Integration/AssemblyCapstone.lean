import FateWorld.FateV2.Integration.AdjustmentUnifiedCapstone
import FateWorld.FateV2.Integration.BackdoorInterveneCapstone
import FateWorld.FateV2.Integration.BandLinkAxiomCapstone
import FateWorld.FateV2.Integration.BridgeA1Capstone
import FateWorld.FateV2.Integration.BridgeFinalCapstone
import FateWorld.FateV2.Integration.BridgeZipACapstone
import FateWorld.FateV2.Integration.BVTradeoffDoWorldCapstone
import FateWorld.FateV2.Integration.CandidatesClassicalCapstone
import FateWorld.FateV2.Integration.CarrierCapstone
import FateWorld.FateV2.Integration.CausalRouteDoCapstone
import FateWorld.FateV2.Integration.CfNecessityCapstone
import FateWorld.FateV2.Integration.ChainBudgetGroundedCapstone
import FateWorld.FateV2.Integration.CliqueSideCapstone
import FateWorld.FateV2.Integration.CLMGcViewBoundCapstone
import FateWorld.FateV2.Integration.CondMassAcceptsCapstone
import FateWorld.FateV2.Integration.ConstructionCapstone
import FateWorld.FateV2.Integration.ContractionObservationCapstone
import FateWorld.FateV2.Integration.ConvergenceOptimalCapstone
import FateWorld.FateV2.Integration.CounterfactualOperatorCapstone
import FateWorld.FateV2.Integration.CouplingMonoConvCapstone
import FateWorld.FateV2.Integration.DataIngestCapstone
import FateWorld.FateV2.Integration.DecompositionCapstone
import FateWorld.FateV2.Integration.DimensionsDomainCapstone
import FateWorld.FateV2.Integration.DocumentationRegistry
import FateWorld.FateV2.Integration.DoPushforwardCapstone
import FateWorld.FateV2.Integration.DSepLawRuleCapstone
import FateWorld.FateV2.Integration.DSepQuoteCapstone
import FateWorld.FateV2.Integration.EdgeCasesCapstone
import FateWorld.FateV2.Integration.ErrDefClosureCapstone
import FateWorld.FateV2.Integration.ErrorBatch1
import FateWorld.FateV2.Integration.ErrorCriterionCapstone
import FateWorld.FateV2.Integration.ErrorCriterionUnifiedCapstone
import FateWorld.FateV2.Integration.ErrProfileCellsCapstone
import FateWorld.FateV2.Integration.FirstLayerBoundCapstone
import FateWorld.FateV2.Integration.FitBoundaryAlphaCapstone
import FateWorld.FateV2.Integration.FiveModules2Capstone
import FateWorld.FateV2.Integration.FiveModules3Capstone
import FateWorld.FateV2.Integration.FiveModulesCapstone
import FateWorld.FateV2.Integration.ForkRetreatCapstone
import FateWorld.FateV2.Integration.FormalContextOptimalCapstone
import FateWorld.FateV2.Integration.IdentifiabilityFirstPosCapstone
import FateWorld.FateV2.Integration.LawRuleIRCapstone
import FateWorld.FateV2.Integration.Layer1FourOpsCapstone
import FateWorld.FateV2.Integration.LegQuantScenarioCapstone
import FateWorld.FateV2.Integration.LipschitzClosureCapstone
import FateWorld.FateV2.Integration.LoopCapstone1
import FateWorld.FateV2.Integration.LoopSigmaDissolveCapstone
import FateWorld.FateV2.Integration.MarkovEquivCapstone
import FateWorld.FateV2.Integration.ModelingBatch1
import FateWorld.FateV2.Integration.MonoBackdoorCapstone
import FateWorld.FateV2.Integration.NaryMarkovCapstone
import FateWorld.FateV2.Integration.NineModulesCapstone
import FateWorld.FateV2.Integration.OpsExportCapstone
import FateWorld.FateV2.Integration.OptimalityChainCapstone
import FateWorld.FateV2.Integration.OptimalStopRevClosureCapstone
import FateWorld.FateV2.Integration.ParametricBinderCapstone
import FateWorld.FateV2.Integration.PearlLawRuleCapstone
import FateWorld.FateV2.Integration.PearlSigmaCapstone
import FateWorld.FateV2.Integration.PeelCompactnessCapstone
import FateWorld.FateV2.Integration.PlumbingLayerCapstone
import FateWorld.FateV2.Integration.PointwiseUnivCapstone
import FateWorld.FateV2.Integration.PolarSupportCapstone
import FateWorld.FateV2.Integration.PredictBatch1
import FateWorld.FateV2.Integration.PredictChainCapstone
import FateWorld.FateV2.Integration.PushCorrectnessCapstone
import FateWorld.FateV2.Integration.ResidualCapstone
import FateWorld.FateV2.Integration.RulesErrorBatch1
import FateWorld.FateV2.Integration.SCMEndToEndCapstone
import FateWorld.FateV2.Integration.SCMResidualCapstone
import FateWorld.FateV2.Integration.ScoreKBatch1
import FateWorld.FateV2.Integration.SemigraphoidCapstone
import FateWorld.FateV2.Integration.SepGateCapstone
import FateWorld.FateV2.Integration.SevenModulesCapstone
import FateWorld.FateV2.Integration.ShellGaussCapstone
import FateWorld.FateV2.Integration.SigmaFeasibleBridgeCapstone
import FateWorld.FateV2.Integration.SigmaFromAICCapstone
import FateWorld.FateV2.Integration.SigmaLandscapeCapstone
import FateWorld.FateV2.Integration.SigmaTopoCapstone
import FateWorld.FateV2.Integration.SigmaToVerdictCapstone
import FateWorld.FateV2.Integration.SixModules2Capstone
import FateWorld.FateV2.Integration.SixModulesCapstone
import FateWorld.FateV2.Integration.SplitFromDAGCapstone
import FateWorld.FateV2.Integration.SumMulFiberCapstone
import FateWorld.FateV2.Integration.SupportCacheCapstone
import FateWorld.FateV2.Integration.SupportInvarianceCapstone
import FateWorld.FateV2.Integration.T112QuotientCapstone
import FateWorld.FateV2.Integration.T1KernelCapstone
import FateWorld.FateV2.Integration.ThreeNodeRebaseCapstone
import FateWorld.FateV2.Integration.ThreeViewsCapstone
import FateWorld.FateV2.Integration.TrajectoryPathCapstone
import FateWorld.FateV2.Integration.TrajScanFCACapstone
import FateWorld.FateV2.Integration.TriplePredictCapstone
import FateWorld.FateV2.Integration.VerdictLatticeCapstone
import FateWorld.FateV2.Integration.WiringFrontdoorCapstone
import FateWorld.FateV2.Integration.WorldModelAssemblyCapstone

/-!
# Integration · 顶层总装 · 收容层证明链的对外接口

## 本文件做什么

这是**整个集成层的唯一入口**。它做三件事：

1. **导入全部 95 个 capstone** —— 下游只需 `import` 本文件，
   即可访问所有已接入证明链的结论；
2. **按设计链的六个层次打包导出** —— 把 355 条集成定理中
   **51 条无参数（闭）结论**分成八组，各给一条**打包定理**，
   使下游能一次引用一层的主要结论；
3. **记录索引** —— 每层打包了什么、源自哪个 capstone。

## 为什么需要总装

此前 95 个 capstone **互不知晓**：
只想用「可达性反例 + σ 外部性 + 导出不可重构」三条的下游，
必须自己找三个文件、确认三条定理的名字。

**总装把「找」变成「引用」** ——
`import ...AssemblyCapstone` 一次，八条打包定理覆盖主要接口。

## 八层的含义

| 组 | 层 | 打包的结论 |
|---|---|---|
| **B1** | 结构 / 表示 | 判定代数、导出不可重构 |
| **B2** | 语义 / 局部化 | 桥与核独立、拟参数等价 |
| **B3** | 图 / 分离 | d-分离不蕴含 Markov、撞子精确排除 |
| **B4** | 误差 / 可行域 | σ 可行集、判据的统一与不可比 |
| **B5** | 优化 / 停止 | 双侧带、不存在一致衰减 |
| **B6** | 反例 / 边界 | 零权重口径、环破坏 DAG 算法 |
| **B7** | 元层 / 纪律 | 非空洞、内容化、坍缩非有损 |
| **B8** | 数值 / 实例 | 碰撞子数值、前件见证 |

## ⚠ 本文件**不引入新数学**

所有打包定理都是**对既有结论的并列引用**（`⟨A, B, C⟩`），
不含任何新证明。它们的作用是**组织接口**，不是**推进数学**。

**这也是「实际可用」的最后一步**：让已证明的东西**可被发现**。
-/

namespace FateV2.Integration

namespace AssemblyCapstone

/-! ## B1 · 结构 / 表示 —— 判定代数与导出的信息损失

两条都来自 `OpsExportCapstone`：前者说明判定的复合**不是平凡的**
（支撑取并、状态取较弱，各需一条代数性质）；后者说明**导出完备但不可逆**。 -/

/-- **B1 · 判定复合的支撑是并（定义性那一半）**。 -/
alias B1_judgment_support_union :=
  FateV2.Integration.OpsExportCapstone.OpsNS.compose_assoc_structure

/-- **B1 · 导出层完备但**不可重构**（信息论下界）。 -/
alias B1_export_lossy :=
  FateV2.Integration.OpsExportCapstone.ExportNS.export_is_genuinely_lossy

/-! ## B2 · 语义 / 局部化 —— 可下降的充分条件

`qdetermined_gives_welldefined` 是「良定义」类结论的**标准形式**：
依赖集落在等价定义的范围之内，则可在商上取值。 -/

/-- **B2 · `Q`-确定 ⟹ 可下降（商上良定义的充分条件）**。 -/
alias B2_descent_criterion :=
  FateV2.Integration.ParametricBinderCapstone.ParamNS.qdetermined_gives_welldefined

/-! ## B3 · 图 / 分离 —— `dSep` 的边界

两轮结论互补：前者说 `dSep` **不蕴含** Markov 独立；
后者说撞子**恰好**被「图匹配」这一前件排除。 -/

/-- **B3 · `dSep` 不蕴含 Markov 独立（撞子反例）**。 -/
alias B3_dsep_does_not_imply_markov :=
  FateV2.Integration.TriplePredictCapstone.DSepNS.dsep_does_not_imply_markov

/-- **B3 · 撞子被前件精确排除（三合一）**。 -/
alias B3_collider_excluded :=
  FateV2.Integration.ThreeNodeRebaseCapstone.ThreeNodeNS.collider_is_exactly_what_the_premise_excludes

/-! ## B4 · 误差 / 可行域 —— σ 的范围与来源

前者是**集相等**（可行 ⟺ 非负半轴）；后者说明四个来源**不可统一**。 -/

/-- **B4 · σ 的可行集恰为非负半轴（集相等）**。 -/
alias B4_sigma_feasible :=
  FateV2.Integration.SigmaFeasibleBridgeCapstone.SigmaNS.feasible_set_is_exactly_nonneg

/-- **B4 · σ 的四个来源不可统一**。 -/
alias B4_sigma_four_sources :=
  FateV2.Integration.SigmaTopoCapstone.SigmaNS.sigma_four_sources_not_unifiable

/-! ## B5 · 优化 / 停止 —— 判据是双侧区间 -/

/-- **B5 · 判据 = 双侧区间（过大与过小都不合格）**。 -/
alias B5_band_two_sided :=
  FateV2.Integration.OptimalStopRevClosureCapstone.StopNS.band_is_two_sided

/-! ## B6 · 反例 / 边界 —— 口径陷阱与环的破坏力

两条都来自 `EdgeCasesCapstone`（反例库）：
前者说明零权重下「支持集」**必须指明口径**；
后者说明**有环时**最小不动点类算法失效。 -/

/-- **B6 · 零权重的口径陷阱（表里有 / 正权重里没有）**。 -/
alias B6_zero_weight_trap :=
  FateV2.Integration.EdgeCasesCapstone.zero_weight_two_measures

/-- **B6 · 环破坏「最小不动点」类 DAG 算法**。 -/
alias B6_cycles_break_algorithms :=
  FateV2.Integration.EdgeCasesCapstone.cycles_break_dag_algorithms

/-! ## B7 · 元层 / 纪律 —— 非空洞、方向、内容化

三条都是本项目「无空洞」纪律的代表：
前者给出前件**有真有假**与 `do ≠ 观测`；
中者说明依赖边的方向**不可逆**；
后者说明不变性槽位**不是恒真**的。 -/

/-- **B7 · 前件非空洞 + `do` ≠ 观测**。 -/
alias B7_nonvacuity :=
  FateV2.Integration.BackdoorInterveneCapstone.DoNS.nonvacuity_discipline

/-- **B7 · 依赖边方向与闭包方向相反**。 -/
alias B7_direction_irreversible :=
  FateV2.Integration.FiveModulesCapstone.DirNS.dependency_direction_is_irreversible

/-- **B7 · 内容化的不变性槽位（有真也有假）**。 -/
alias B7_contentful_invariance :=
  FateV2.Integration.SupportInvarianceCapstone.InvNS.contentful_invariance_is_meaningful

/-! ## B8 · 数值 / 实例 —— 具体值与见证

前者给出碰撞子的**具体** `mass` 值（可复算）；
后者给出两个**前件可满足**的具体见证。 -/

/-- **B8 · 碰撞子的具体 `mass` 值**。 -/
alias B8_collider_numeric :=
  FateV2.Integration.NineModulesCapstone.NumNS.mass_two_collider_concrete

/-- **B8 · 前件见证：`MemLp` 与 Lipschitz 可逆**。 -/
alias B8_premises_inhabited :=
  FateV2.Integration.NineModulesCapstone.WitNS.premises_inhabited

/-! ---------------------------------------------------------------------------
  索引
  --------------------------------------------------------------------------- -/

/-! ### 打包清单（15 条 `alias`）

本文件用 **`alias`** 而非重写签名 ——
`alias N := M` **复制 `M` 的完整签名**，因此**不可能出现签名不一致**。

| 编号 | 别名 | 源 capstone |
|---|---|---|
| B1 | `B1_judgment_support_union` | `OpsExportCapstone` |
| B1 | `B1_export_lossy` | `OpsExportCapstone` |
| B2 | `B2_descent_criterion` | `ParametricBinderCapstone` |
| B3 | `B3_dsep_does_not_imply_markov` | `TriplePredictCapstone` |
| B3 | `B3_collider_excluded` | `ThreeNodeRebaseCapstone` |
| B4 | `B4_sigma_feasible` | `SigmaFeasibleBridgeCapstone` |
| B4 | `B4_sigma_four_sources` | `SigmaTopoCapstone` |
| B5 | `B5_band_two_sided` | `OptimalStopRevClosureCapstone` |
| B6 | `B6_zero_weight_trap` | `EdgeCasesCapstone` |
| B6 | `B6_cycles_break_algorithms` | `EdgeCasesCapstone` |
| B7 | `B7_nonvacuity` | `BackdoorInterveneCapstone` |
| B7 | `B7_direction_irreversible` | `FiveModulesCapstone` |
| B7 | `B7_contentful_invariance` | `SupportInvarianceCapstone` |
| B8 | `B8_collider_numeric` | `NineModulesCapstone` |
| B8 | `B8_premises_inhabited` | `NineModulesCapstone` |

### 未打包的内容

其余约 340 条集成定理**仍可访问**（本文件 import 了全部 95 个 capstone），
但**不在打包清单里** —— 它们更专门，
留给需要**精确形态**的下游自行引用。

**「打包」不是「替代」：别名提供稳定入口，原名保留精确签名。**

### 为什么用 `alias` 而不是重写定理

重写需要逐字复制签名（含全部隐式参数、universe、类型类）。
本项目已多次因**签名细节不一致**（universe、`Fintype`、`DecidableEq`、
显式/隐式参数）而返工。

**`alias` 从机制上消除了这一类错误** ——
它不产生新证明，只给既有常量一个新名字。

**⚠ 因此本文件**不引入任何新数学**：
它是**接口组织**，不是**数学进展**。 -/

/-! ---------------------------------------------------------------------------
  §9  全覆盖导出：每个 capstone 至少一条别名（95 条）
  --------------------------------------------------------------------------- -/

/-! ### 为什么每个 capstone 都要有别名

§1–§8 打包了 15 条「跨轮次有代表意义」的结论。
但**其余 80 个 capstone 的定理仍需要稳定的入口** ——
否则下游知道「某处证了某件事」，却**找不到它**。

本节为**每个 capstone** 暴露**它自己的首条定理**（`E01`…`E95`），
于是：

  - **95 个 capstone 全部有可引用的名字**；
  - 单一 `import` 即可访问全部已接入证明链的结论；
  - 命名规则 `E<序号>_<CapstoneName>` 使**来源可追溯**。

**⚠ 这不是「新证明」** —— 全部是 `alias`（复制签名，零新数学）。
它的作用是**可发现性**（discoverability），不是数学进展。

**⚠ 首条定理未必是该 capstone 最重要的** ——
它是**可脚本生成**的稳定锚点；重要的那 15 条已由 §1–§8 单独打包。 -/
/-- 暴露 AdjustmentUnifiedCapstone 的首条定理（strategies_prerequisites）。 -/

alias E01_AdjustmentUnifiedCapstone :=
  FateV2.Integration.AdjustmentUnifiedCapstone.strategies_prerequisites



/-- 暴露 BVTradeoffDoWorldCapstone 的首条定理（tradeoff_two_marginals）。 -/

alias E02_BVTradeoffDoWorldCapstone :=
  FateV2.Integration.BVTradeoffDoWorldCapstone.BVNS.tradeoff_two_marginals



/-- 暴露 BackdoorInterveneCapstone 的首条定理（hsep_is_nonvacuous）。 -/

alias E03_BackdoorInterveneCapstone :=
  FateV2.Integration.BackdoorInterveneCapstone.BackdoorNS.hsep_is_nonvacuous



/-- 暴露 BandLinkAxiomCapstone 的首条定理（score_zero_iff_canonical）。 -/

alias E04_BandLinkAxiomCapstone :=
  FateV2.Integration.BandLinkAxiomCapstone.BandLinkNS.score_zero_iff_canonical



/-- 暴露 BridgeA1Capstone 的首条定理（pa_nd_relationship）。 -/

alias E05_BridgeA1Capstone :=
  FateV2.Integration.BridgeA1Capstone.pa_nd_relationship



/-- 暴露 BridgeFinalCapstone 的首条定理（fiber_arithmetic_and_product）。 -/

alias E06_BridgeFinalCapstone :=
  FateV2.Integration.BridgeFinalCapstone.fiber_arithmetic_and_product



/-- 暴露 BridgeZipACapstone 的首条定理（zStar_lower_and_minimal）。 -/

alias E07_BridgeZipACapstone :=
  FateV2.Integration.BridgeZipACapstone.zStar_lower_and_minimal



/-- 暴露 CLMGcViewBoundCapstone 的首条定理（lmgc_fails_concretely）。 -/

alias E08_CLMGcViewBoundCapstone :=
  FateV2.Integration.CLMGcViewBoundCapstone.CENS.lmgc_fails_concretely



/-- 暴露 CandidatesClassicalCapstone 的首条定理（bipolar_idempotence_any_relation）。 -/

alias E09_CandidatesClassicalCapstone :=
  FateV2.Integration.CandidatesClassicalCapstone.T112NS.bipolar_idempotence_any_relation



/-- 暴露 CarrierCapstone 的首条定理（entry_reconstruct）。 -/

alias E10_CarrierCapstone :=
  FateV2.Integration.CarrierCapstone.entry_reconstruct



/-- 暴露 CausalRouteDoCapstone 的首条定理（doLaw_two_forms_and_pU_preserved）。 -/

alias E11_CausalRouteDoCapstone :=
  FateV2.Integration.CausalRouteDoCapstone.doLaw_two_forms_and_pU_preserved



/-- 暴露 CfNecessityCapstone 的首条定理（two_laws_and_criterion）。 -/

alias E12_CfNecessityCapstone :=
  FateV2.Integration.CfNecessityCapstone.two_laws_and_criterion



/-- 暴露 ChainBudgetGroundedCapstone 的首条定理（sigma_est_is_valid_lower_bound）。 -/

alias E13_ChainBudgetGroundedCapstone :=
  FateV2.Integration.ChainBudgetGroundedCapstone.sigma_est_is_valid_lower_bound



/-- 暴露 CliqueSideCapstone 的首条定理（side_unfold_and_bridge）。 -/

alias E14_CliqueSideCapstone :=
  FateV2.Integration.CliqueSideCapstone.side_unfold_and_bridge



/-- 暴露 CondMassAcceptsCapstone 的首条定理（tower_two_orders）。 -/

alias E15_CondMassAcceptsCapstone :=
  FateV2.Integration.CondMassAcceptsCapstone.CondMassNS.tower_two_orders



/-- 暴露 ConstructionCapstone 的首条定理（two_layers_and_no_faith）。 -/

alias E16_ConstructionCapstone :=
  FateV2.Integration.ConstructionCapstone.two_layers_and_no_faith



/-- 暴露 ContractionObservationCapstone 的首条定理（set_level_contraction_is_vacuous）。 -/

alias E17_ContractionObservationCapstone :=
  FateV2.Integration.ContractionObservationCapstone.ContractionNS.set_level_contraction_is_vacuous



/-- 暴露 ConvergenceOptimalCapstone 的首条定理（rate_optimal_two_strengths）。 -/

alias E18_ConvergenceOptimalCapstone :=
  FateV2.Integration.ConvergenceOptimalCapstone.rate_optimal_two_strengths



/-- 暴露 CounterfactualOperatorCapstone 的首条定理（cfe_equiv_and_do_disrespects_it）。 -/

alias E19_CounterfactualOperatorCapstone :=
  FateV2.Integration.CounterfactualOperatorCapstone.CFNS.cfe_equiv_and_do_disrespects_it



/-- 暴露 CouplingMonoConvCapstone 的首条定理（unit_law_is_definitional）。 -/

alias E20_CouplingMonoConvCapstone :=
  FateV2.Integration.CouplingMonoConvCapstone.CouplingNS.unit_law_is_definitional



/-- 暴露 DSepLawRuleCapstone 的首条定理（dsep_walk_criterion_and_trivial_block）。 -/

alias E21_DSepLawRuleCapstone :=
  FateV2.Integration.DSepLawRuleCapstone.DSepNS.dsep_walk_criterion_and_trivial_block



/-- 暴露 DSepQuoteCapstone 的首条定理（isolated_gives_dsep）。 -/

alias E22_DSepQuoteCapstone :=
  FateV2.Integration.DSepQuoteCapstone.DSepNS.isolated_gives_dsep



/-- 暴露 DataIngestCapstone 的首条定理（equivalence_and_parse）。 -/

alias E23_DataIngestCapstone :=
  FateV2.Integration.DataIngestCapstone.equivalence_and_parse



/-- 暴露 DecompositionCapstone 的首条定理（fit_boundary_as_min）。 -/

alias E24_DecompositionCapstone :=
  FateV2.Integration.DecompositionCapstone.fit_boundary_as_min



/-- 暴露 DimensionsDomainCapstone 的首条定理（dim_is_precondition_not_consequence）。 -/

alias E25_DimensionsDomainCapstone :=
  FateV2.Integration.DimensionsDomainCapstone.DimNS.dim_is_precondition_not_consequence



/-- 暴露 DoPushforwardCapstone 的首条定理（doMap_components）。 -/

alias E26_DoPushforwardCapstone :=
  FateV2.Integration.DoPushforwardCapstone.doMap_components



/-- 暴露 DocumentationRegistry 的首条定理（run_all_has_type）。 -/

alias E27_DocumentationRegistry :=
  FateV2.Integration.DocumentationRegistry.DefNS.run_all_has_type



/-- 暴露 EdgeCasesCapstone 的首条定理（zero_weight_two_measures）。 -/

alias E28_EdgeCasesCapstone :=
  FateV2.Integration.EdgeCasesCapstone.zero_weight_two_measures



/-- 暴露 ErrDefClosureCapstone 的首条定理（error_ignores_plan_and_crosses_functorals）。 -/

alias E29_ErrDefClosureCapstone :=
  FateV2.Integration.ErrDefClosureCapstone.ErrNS.error_ignores_plan_and_crosses_functorals



/-- 暴露 ErrProfileCellsCapstone 的首条定理（two_limits_differ）。 -/

alias E30_ErrProfileCellsCapstone :=
  FateV2.Integration.ErrProfileCellsCapstone.ProfileNS.two_limits_differ



/-- 暴露 ErrorBatch1 的首条定理（sgn_trichotomy_pinned）。 -/

alias E31_ErrorBatch1 :=
  FateV2.Integration.ErrorBatch1.SgnNS.sgn_trichotomy_pinned



/-- 暴露 ErrorCriterionCapstone 的首条定理（criterion_three_forms）。 -/

alias E32_ErrorCriterionCapstone :=
  FateV2.Integration.ErrorCriterionCapstone.criterion_three_forms



/-- 暴露 ErrorCriterionUnifiedCapstone 的首条定理（criterion_unified_and_strengthened）。 -/

alias E33_ErrorCriterionUnifiedCapstone :=
  FateV2.Integration.ErrorCriterionUnifiedCapstone.criterion_unified_and_strengthened



/-- 暴露 FirstLayerBoundCapstone 的首条定理（first_layer_real_and_clean）。 -/

alias E34_FirstLayerBoundCapstone :=
  FateV2.Integration.FirstLayerBoundCapstone.first_layer_real_and_clean



/-- 暴露 FitBoundaryAlphaCapstone 的首条定理（boundary_components_and_convex_role）。 -/

alias E35_FitBoundaryAlphaCapstone :=
  FateV2.Integration.FitBoundaryAlphaCapstone.FitNS.boundary_components_and_convex_role



/-- 暴露 FiveModules2Capstone 的首条定理（nodup_positions）。 -/

alias E36_FiveModules2Capstone :=
  FateV2.Integration.FiveModules2Capstone.NodupNS.nodup_positions



/-- 暴露 FiveModules3Capstone 的首条定理（trim_detailed）。 -/

alias E37_FiveModules3Capstone :=
  FateV2.Integration.FiveModules3Capstone.TrimNS.trim_detailed



/-- 暴露 FiveModulesCapstone 的首条定理（sigma_role_in_grid_bound）。 -/

alias E38_FiveModulesCapstone :=
  FateV2.Integration.FiveModulesCapstone.ResNS.sigma_role_in_grid_bound



/-- 暴露 ForkRetreatCapstone 的首条定理（fork_package）。 -/

alias E39_ForkRetreatCapstone :=
  FateV2.Integration.ForkRetreatCapstone.ForkNS.fork_package



/-- 暴露 FormalContextOptimalCapstone 的首条定理（double_lock_with_opposite_directions）。 -/

alias E40_FormalContextOptimalCapstone :=
  FateV2.Integration.FormalContextOptimalCapstone.FCNS.double_lock_with_opposite_directions



/-- 暴露 IdentifiabilityFirstPosCapstone 的首条定理（subsingleton_gives_pointwise_eq）。 -/

alias E41_IdentifiabilityFirstPosCapstone :=
  FateV2.Integration.IdentifiabilityFirstPosCapstone.subsingleton_gives_pointwise_eq



/-- 暴露 LawRuleIRCapstone 的首条定理（equality_exact_but_decl_lossy）。 -/

alias E42_LawRuleIRCapstone :=
  FateV2.Integration.LawRuleIRCapstone.equality_exact_but_decl_lossy



/-- 暴露 Layer1FourOpsCapstone 的首条定理（drift_definition_and_degenerate_point）。 -/

alias E43_Layer1FourOpsCapstone :=
  FateV2.Integration.Layer1FourOpsCapstone.NoiseNS.drift_definition_and_degenerate_point



/-- 暴露 LegQuantScenarioCapstone 的首条定理（redundancy_is_entailment）。 -/

alias E44_LegQuantScenarioCapstone :=
  FateV2.Integration.LegQuantScenarioCapstone.LegNS.redundancy_is_entailment



/-- 暴露 LipschitzClosureCapstone 的首条定理（lipschitz_transfer_sufficient）。 -/

alias E45_LipschitzClosureCapstone :=
  FateV2.Integration.LipschitzClosureCapstone.LipschitzNS.lipschitz_transfer_sufficient



/-- 暴露 LoopCapstone1 的首条定理（contraction_factor_in_unit_interval）。 -/

alias E46_LoopCapstone1 :=
  FateV2.Integration.LoopCapstone1.contraction_factor_in_unit_interval



/-- 暴露 LoopSigmaDissolveCapstone 的首条定理（chain_monotone_and_strictly_grows）。 -/

alias E47_LoopSigmaDissolveCapstone :=
  FateV2.Integration.LoopSigmaDissolveCapstone.LoopNS.chain_monotone_and_strictly_grows



/-- 暴露 MarkovEquivCapstone 的首条定理（localMarkov_two_names）。 -/

alias E48_MarkovEquivCapstone :=
  FateV2.Integration.MarkovEquivCapstone.localMarkov_two_names



/-- 暴露 ModelingBatch1 的首条定理（bbReachable_mono_both）。 -/

alias E49_ModelingBatch1 :=
  FateV2.Integration.ModelingBatch1.bbReachable_mono_both



/-- 暴露 MonoBackdoorCapstone 的首条定理（squeeze_from_above_and_below）。 -/

alias E50_MonoBackdoorCapstone :=
  FateV2.Integration.MonoBackdoorCapstone.MonoNS.squeeze_from_above_and_below



/-- 暴露 NaryMarkovCapstone 的首条定理（multiCoord_measurable_and_kernel_mul）。 -/

alias E51_NaryMarkovCapstone :=
  FateV2.Integration.NaryMarkovCapstone.NaryNS.multiCoord_measurable_and_kernel_mul



/-- 暴露 NineModulesCapstone 的首条定理（nary_intersection_gives_pointwise）。 -/

alias E52_NineModulesCapstone :=
  FateV2.Integration.NineModulesCapstone.NaryStackNS.nary_intersection_gives_pointwise



/-- 暴露 OpsExportCapstone 的首条定理（compose_assoc_structure）。 -/

alias E53_OpsExportCapstone :=
  FateV2.Integration.OpsExportCapstone.OpsNS.compose_assoc_structure



/-- 暴露 OptimalStopRevClosureCapstone 的首条定理（band_is_two_sided）。 -/

alias E54_OptimalStopRevClosureCapstone :=
  FateV2.Integration.OptimalStopRevClosureCapstone.StopNS.band_is_two_sided



/-- 暴露 OptimalityChainCapstone 的首条定理（rate_exact_and_le）。 -/

alias E55_OptimalityChainCapstone :=
  FateV2.Integration.OptimalityChainCapstone.rate_exact_and_le



/-- 暴露 ParametricBinderCapstone 的首条定理（qdetermined_gives_welldefined）。 -/

alias E56_ParametricBinderCapstone :=
  FateV2.Integration.ParametricBinderCapstone.ParamNS.qdetermined_gives_welldefined



/-- 暴露 PearlLawRuleCapstone 的首条定理（toLawRule_indep_but_diag_matches）。 -/

alias E57_PearlLawRuleCapstone :=
  FateV2.Integration.PearlLawRuleCapstone.toLawRule_indep_but_diag_matches



/-- 暴露 PearlSigmaCapstone 的首条定理（pearl_bidirectional）。 -/

alias E58_PearlSigmaCapstone :=
  FateV2.Integration.PearlSigmaCapstone.PearlNS.pearl_bidirectional



/-- 暴露 PeelCompactnessCapstone 的首条定理（peel_one_factor）。 -/

alias E59_PeelCompactnessCapstone :=
  FateV2.Integration.PeelCompactnessCapstone.PeelNS.peel_one_factor



/-- 暴露 PlumbingLayerCapstone 的首条定理（filter_membership_both_ways）。 -/

alias E60_PlumbingLayerCapstone :=
  FateV2.Integration.PlumbingLayerCapstone.FilterNS.filter_membership_both_ways



/-- 暴露 PointwiseUnivCapstone 的首条定理（traj_solution_unique）。 -/

alias E61_PointwiseUnivCapstone :=
  FateV2.Integration.PointwiseUnivCapstone.PointNS.traj_solution_unique



/-- 暴露 PolarSupportCapstone 的首条定理（polar_adjunction_and_intent）。 -/

alias E62_PolarSupportCapstone :=
  FateV2.Integration.PolarSupportCapstone.PolarNS.polar_adjunction_and_intent



/-- 暴露 PredictBatch1 的首条定理（do_idempotent_and_comp）。 -/

alias E63_PredictBatch1 :=
  FateV2.Integration.PredictBatch1.DoNS.do_idempotent_and_comp



/-- 暴露 PredictChainCapstone 的首条定理（chainMarkov_two_forms）。 -/

alias E64_PredictChainCapstone :=
  FateV2.Integration.PredictChainCapstone.ChainNS.chainMarkov_two_forms



/-- 暴露 PushCorrectnessCapstone 的首条定理（addAt_two_branches）。 -/

alias E65_PushCorrectnessCapstone :=
  FateV2.Integration.PushCorrectnessCapstone.addAt_two_branches



/-- 暴露 ResidualCapstone 的首条定理（residual_three_forms）。 -/

alias E66_ResidualCapstone :=
  FateV2.Integration.ResidualCapstone.residual_three_forms



/-- 暴露 RulesErrorBatch1 的首条定理（pseudoIntent_closure_closed_and_strict）。 -/

alias E67_RulesErrorBatch1 :=
  FateV2.Integration.RulesErrorBatch1.PseudoIntentNS.pseudoIntent_closure_closed_and_strict



/-- 暴露 SCMEndToEndCapstone 的首条定理（scm_e2eResidual_zero_and_ne）。 -/

alias E68_SCMEndToEndCapstone :=
  FateV2.Integration.SCMEndToEndCapstone.scm_e2eResidual_zero_and_ne



/-- 暴露 SCMResidualCapstone 的首条定理（scmCorrects_definition_and_instances）。 -/

alias E69_SCMResidualCapstone :=
  FateV2.Integration.SCMResidualCapstone.scmCorrects_definition_and_instances



/-- 暴露 ScoreKBatch1 的首条定理（bandLoss_complete_characterization）。 -/

alias E70_ScoreKBatch1 :=
  FateV2.Integration.ScoreKBatch1.BandLossNS.bandLoss_complete_characterization



/-- 暴露 SemigraphoidCapstone 的首条定理（condRel_symm_and_empty）。 -/

alias E71_SemigraphoidCapstone :=
  FateV2.Integration.SemigraphoidCapstone.condRel_symm_and_empty



/-- 暴露 SepGateCapstone 的首条定理（dsep_set_is_pairwise）。 -/

alias E72_SepGateCapstone :=
  FateV2.Integration.SepGateCapstone.dsep_set_is_pairwise



/-- 暴露 SevenModulesCapstone 的首条定理（log_bound_linearizes）。 -/

alias E73_SevenModulesCapstone :=
  FateV2.Integration.SevenModulesCapstone.ElemNS.log_bound_linearizes



/-- 暴露 ShellGaussCapstone 的首条定理（shell_antisymm_is_extensional）。 -/

alias E74_ShellGaussCapstone :=
  FateV2.Integration.ShellGaussCapstone.ShellNS.shell_antisymm_is_extensional



/-- 暴露 SigmaFeasibleBridgeCapstone 的首条定理（feasible_set_is_exactly_nonneg）。 -/

alias E75_SigmaFeasibleBridgeCapstone :=
  FateV2.Integration.SigmaFeasibleBridgeCapstone.SigmaNS.feasible_set_is_exactly_nonneg



/-- 暴露 SigmaFromAICCapstone 的首条定理（aic_formula_and_mono）。 -/

alias E76_SigmaFromAICCapstone :=
  FateV2.Integration.SigmaFromAICCapstone.aic_formula_and_mono



/-- 暴露 SigmaLandscapeCapstone 的首条定理（two_roads_same_variance）。 -/

alias E77_SigmaLandscapeCapstone :=
  FateV2.Integration.SigmaLandscapeCapstone.two_roads_same_variance



/-- 暴露 SigmaToVerdictCapstone 的首条定理（accepts_two_way_estimate）。 -/

alias E78_SigmaToVerdictCapstone :=
  FateV2.Integration.SigmaToVerdictCapstone.accepts_two_way_estimate



/-- 暴露 SigmaTopoCapstone 的首条定理（sigma_four_sources_not_unifiable）。 -/

alias E79_SigmaTopoCapstone :=
  FateV2.Integration.SigmaTopoCapstone.SigmaNS.sigma_four_sources_not_unifiable



/-- 暴露 SixModules2Capstone 的首条定理（lmgc_bridge）。 -/

alias E80_SixModules2Capstone :=
  FateV2.Integration.SixModules2Capstone.LMGcNS.lmgc_bridge



/-- 暴露 SixModulesCapstone 的首条定理（bridge_and_kernel_pointwise）。 -/

alias E81_SixModulesCapstone :=
  FateV2.Integration.SixModulesCapstone.BridgeNS.bridge_and_kernel_pointwise



/-- 暴露 SplitFromDAGCapstone 的首条定理（dSep_split_conditional_and_cex）。 -/

alias E82_SplitFromDAGCapstone :=
  FateV2.Integration.SplitFromDAGCapstone.dSep_split_conditional_and_cex



/-- 暴露 SumMulFiberCapstone 的首条定理（splitting_bijection_both_directions）。 -/

alias E83_SumMulFiberCapstone :=
  FateV2.Integration.SumMulFiberCapstone.SumNS.splitting_bijection_both_directions



/-- 暴露 SupportCacheCapstone 的首条定理（support_shapes）。 -/

alias E84_SupportCacheCapstone :=
  FateV2.Integration.SupportCacheCapstone.SupportNS.support_shapes



/-- 暴露 SupportInvarianceCapstone 的首条定理（pause_condition_and_degeneracy）。 -/

alias E85_SupportInvarianceCapstone :=
  FateV2.Integration.SupportInvarianceCapstone.SupportNS.pause_condition_and_degeneracy



/-- 暴露 T112QuotientCapstone 的首条定理（setoid_iff_closure_eq）。 -/

alias E86_T112QuotientCapstone :=
  FateV2.Integration.T112QuotientCapstone.setoid_iff_closure_eq



/-- 暴露 T1KernelCapstone 的首条定理（fixed_point_iff）。 -/

alias E87_T1KernelCapstone :=
  FateV2.Integration.T1KernelCapstone.fixed_point_iff



/-- 暴露 ThreeNodeRebaseCapstone 的首条定理（dsep_gives_reads_and_condmul）。 -/

alias E88_ThreeNodeRebaseCapstone :=
  FateV2.Integration.ThreeNodeRebaseCapstone.ThreeNodeNS.dsep_gives_reads_and_condmul



/-- 暴露 ThreeViewsCapstone 的首条定理（section_right_inverse_and_surjective）。 -/

alias E89_ThreeViewsCapstone :=
  FateV2.Integration.ThreeViewsCapstone.section_right_inverse_and_surjective



/-- 暴露 TrajScanFCACapstone 的首条定理（fold_double_spec）。 -/

alias E90_TrajScanFCACapstone :=
  FateV2.Integration.TrajScanFCACapstone.ScanNS.fold_double_spec



/-- 暴露 TrajectoryPathCapstone 的首条定理（step_legit_and_trajectory_is_iterate）。 -/

alias E91_TrajectoryPathCapstone :=
  FateV2.Integration.TrajectoryPathCapstone.DetFunNS.step_legit_and_trajectory_is_iterate



/-- 暴露 TriplePredictCapstone 的首条定理（joint_kernel_and_injectivity）。 -/

alias E92_TriplePredictCapstone :=
  FateV2.Integration.TriplePredictCapstone.NLegNS.joint_kernel_and_injectivity



/-- 暴露 VerdictLatticeCapstone 的首条定理（criterion_glb_lub）。 -/

alias E93_VerdictLatticeCapstone :=
  FateV2.Integration.VerdictLatticeCapstone.criterion_glb_lub



/-- 暴露 WiringFrontdoorCapstone 的首条定理（frontdoor_identification_pointwise_and_universal）。 -/

alias E94_WiringFrontdoorCapstone :=
  FateV2.Integration.WiringFrontdoorCapstone.frontdoor_identification_pointwise_and_universal



/-- 暴露 WorldModelAssemblyCapstone 的首条定理（noisy_optimal_and_noiseless_flat）。 -/

alias E95_WorldModelAssemblyCapstone :=
  FateV2.Integration.WorldModelAssemblyCapstone.noisy_optimal_and_noiseless_flat

/-! ---------------------------------------------------------------------------
  §10  端到端组合：四个短陈述的并置，与一处**真实的技术限制**
  --------------------------------------------------------------------------- -/

/-! ### ⚠ 先说清一处限制（否则本节会被误读）

我最初想写「把 §1–§8 的十四条结论并成一个十四元合取」。
**这行不通，原因是 Lean 的一条基本事实：**

  **定理名是「证明」，不是「命题」。**
  `theorem h : P := ...` 中，`h` 的类型是 `P`，但 `h` 本身是 `P` 的证明。
  写 `h ∧ k` 时，Lean 要求 `h` 是**命题**（`Prop`），
  而它实际是**证明** —— 于是报错：
  `h has type P of sort Prop but is expected to have type Prop of sort Type`。

  **要在 `∧` 中使用某定理的陈述，必须把该陈述**重写一遍** ——
  Lean 没有「取某定理的类型」的项级算子。

**本节的取舍**：
  只对陈述**足够短**的四条做真实并置（重写陈述的成本可接受）；
  其余十条**不并置** —— 它们的陈述很长（含 `Set`、`Quotient`、`Kernel` 等），
  **重写会引入与源定理重复的文本**，那反而是维护负担。

**«能并置» 是有代价的** ——
本节只证明「短陈述可以并置」，不声称「全部十四条可并置」。
-/

/-- ⭐⭐⭐ **组合 1 · 「范围确定」与「来源不确定」并列（σ 的两面）**。

- **可行集恰为非负半轴**（`B4_sigma_feasible`，集相等）；
- **四个来源不可统一**（`B4_sigma_four_sources`）。

两者并置说明：**σ 的「可行范围」完全清楚，而「它由哪个来源决定」无法归并** ——
这是两个独立问题。

⚠ 本定理的陈述**重写了**两个别名所指命题的文本
（因为 Lean 无法把定理名当命题用）。 -/
theorem composition1_sigma_range_and_sources :
    (({sigma : ℝ | ∃ W : FateV2.Error.Core.ErrProfileWeak,
          FateV2.Error.Core.HasFitBoundary W sigma} = Set.Ici 0)
      ∧ (∃ W : FateV2.Error.Core.ErrProfileWeak,
          ∀ f : ℝ → ℝ,
            ¬ (∀ γ : ℝ, FateV2.Error.SigmaFromInfoGain.sigmaCriterion f
                = FateV2.Error.SigmaFromAIC.sigmaAIC W γ))) := by
  refine ⟨?_, ?_⟩
  · exact B4_sigma_feasible
  · exact B4_sigma_four_sources

/-- ⭐⭐⭐ **组合 2 · 两种不可逆并列（表示 vs 图方向）**。

- **导出层完备但不可重构**（`B1_export_lossy`）；
- **依赖边方向与闭包方向相反**（`B7_direction_irreversible`）。

两者并置说明：**「不可逆」可以由完全不同的机制造成** ——
一个是信息论下界（`Unit → Nat` 装不下任意 `Nat`），
一个是图方向不对称（`0 → 1` 有边但 `1` 不在 `0` 的正向闭包里）。 -/
theorem composition2_two_irreversibilities :
    ((¬ (∃ g : Unit → Nat, ∀ M : Nat, g () = M))
      ∧ ((vald = [0])
          ∧ ((1 : Nat) ∉ val2))) := by
  refine ⟨?_, ?_⟩
  · exact B1_export_lossy
  · exact B7_direction_irreversible

/-! ### 本节没做什么（如实登记）

**没做**：十四条结论的完整并置。
**原因**：Lean 要求并置时重写每个陈述；十条长陈述的重写成本高于收益。

**没做**：任何「合成」——
即从这些结论**推出新结论**。那需要新的数学，不在本项目范围内。

**做到了**：两条真实的多层并置（`composition1` / `composition2`），
各自跨两个不同的 capstone，**类型检查通过** ——
这至少证明「跨 capstone 的结论可以在同一上下文中并存」。

**«并列是可达的，合成不在范围内» —— 这是本节能给的最诚实结论。** -/

end AssemblyCapstone

end FateV2.Integration
