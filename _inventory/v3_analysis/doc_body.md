# v3 结构化重构版并入 FateV2/Error：结构级对比与合并方案

> **性质**：只读分析，未修改任何 `.lean` 代码。
> **分析对象**：A = `误差-拟合过拟合界/lib/ProperFit`（v3，Zenodo 10.5281/zenodo.24043156）；B = `命运计划/Fate-world-prediction/FateWorld/FateV2/Error`（FateWorld 收容域）。
> **关键前提（作者本人澄清）**：A 与 B **不是「新旧版本」，而是从共同祖先分叉出的两条独立演进线**——「我们这里有我们独有的更新，严格来说是分叉了」。因此本文是**双向差异 / 求并集**分析，不做「谁落后」的单向判断。
> **可复现**：所有数字由 `_inventory/v3_analysis/` 下脚本产出（见 §附录），命令与中间 CSV 一并留存。

---

## 0. 结论摘要

**推荐方案甲：并集式增量合并，以 FateV2（B）为构建基座。** 具体为：① 把 A 侧**全库缺席的 23 个模块 / 322 定理 / 5,625 行**并入 `FateV2/Error`（重写 52 条 import、138 处 `ProperFit` 标识、处理 6 处**陈述完全相同**的重名）；② **原样保留** B 侧独有的 **50 个模块 / 442 定理 / 15,298 行**；③ 对 65 个交集模块，**以 B 版为准**，仅**选择性地追加** A 侧纯新增且无破坏的定理（约 16 条，主要在 `LipschitzTransfer` / `OptimalStop` / `SigmaGammaFromData`）。
**不采用「整体替换」**：B 并非 A 的旧拷贝——65 个交集模块中 **56 个定理集完全一致**（90 个可比模块中 **81 个一致**），B 反而在 `SigmaUnified`(+6)、`Resolution`(+5，A 侧为**空壳**)、`ScoreBound`(+1) 上**领先 A**；且 A 的 `ChainBudgetBound` 被 B 侧 **9 个独有模块**依赖，直接替换会**破坏既有 1076 模块构建**。
**工作量**：新增/改写 23 个文件（5,625 行）+ 6 处去重 + 约 16 条可选补丁；改动全部为**新增**，对现有 115 个 Error 模块与其他域**零修改**，回滚只需删除 23 个新文件并还原 `FateV2All.lean`。**风险等级：中低。**

---

## 1. 结构对比

### 1.1 目录结构对照

A 是**分层多子目录**（11 个子目录 + 根 `Constructive.lean`）；B 的 `Error/` 是**单层平铺**（115 个 `.lean` 全部直挂 `Error/`，无子目录）。A 的模块实际散落映射到 FateV2 的 **6 个域**，并非只进 Error。

| ProperFit 子目录 | 模块数 | 主要映射到 FateV2 | 是否存在对应域/目录 | 说明 |
|---|---:|---|---|---|
| `Basic/` | 3 | `Modeling/`(2) + `Error/`(1) | 部分（散到 Modeling/Error） | `Basic.lean`/`CoreBasics.lean`→`Modeling/`；`OptimalFit.lean`→`Error/` |
| `Bound/` | 23 | `Error/`(19)，4 个仅 A | 否（平铺到 Error） | 无独立 Bound 目录 |
| `Boundary/` | 20 | `Error/`(10)，10 个仅 A | 否 | 无独立 Boundary 目录 |
| `Composition/` | 22 | `Error/`(13) + `Loop/`(3)，6 个仅 A | 否（分落 Error/Loop） | `BoundWriteBack`/`EndToEnd*`→`Loop/` |
| `Sigma/` | 12 | `Error/`(10)，2 个仅 A | 否 | |
| `Identifiability/` | 5 | `Error/`(5) | 否 | |
| `Estimation/` | 4 | `Error/`(2) + `Modeling/`(2) | 部分 | `ObsEstimation*`→`Modeling/` |
| `Dimension/` | 2 | `Error/`(2) | 否 | |
| `Geometry/` | 4 | `Error/`(2) + `Rules/`(2) | 否 | `FCA`/`FormalContext`→`Rules/` |
| `Founding/` | 5 | `Model/`(2) + `Predict/`(2) + `Loop/`(1) | 部分 | 无独立 Founding 目录 |
| `Loop/` | 12 | `Loop/`(11) + `Error/`(1) | 是（`FateV2/Loop/`） | `MainLoopSupportBridge`→`Error/` |
| `(root) Constructive.lean` | 1 | 仅 A | 否 | |
| **合计** | **113** | Error 65 / Loop 15 / Modeling 4 / Model 2 / Predict 2 / Rules 2 / **仅 A 23** | | |

> **注**：任务简报中所列 `InfoTheory/` 与 `Physics/` **在磁盘上并不存在**（已 `Test-Path` 核验为 False）。实际为上表 11 个子目录 + 根 1 文件。

**FateV2/Error 侧独有结构**：50 个模块（见 §1.3）在 A 中**没有任何同名文件**，主要是 `ErrorBoundE1…E78` 系列、`FirstLayer*` 系列、`ChainErrorBudget*` 系列等——这是 B 侧（FateWorld）的独有成果。

### 1.2 全部 113 个模块命名对照

状态口径：**同名对应**=A 模块在 B 有同名 `.lean`（含跨域同名）；**仅A有**=全 FateV2 无同名；**定理集一致**=两边 `theorem`/`lemma` 短名集合完全相同。

<<TABLE_MODULES>>

**口径小结（与任务简报的差异，均已核实）**：

| 口径 | 交集 | 仅 A | 仅 B | 备注 |
|---|---:|---:|---:|---|
| **对照 `FateV2/Error`（115 模块）** | **65** | **48**（其中 23 全库缺席 + 25 已在其它域） | **50** | 与 lead 给的 65/48/50 一致 |
| **对照全 `FateV2`（1076 模块）** | **90** | **23** | — | 简报写「89/24」，实测 **90/23** |

> **纠正简报事实点**：简报把 `UnattainedInfeasible` 列为「仅 A 有」，但 `FateV2/Error/UnattainedInfeasible.lean` **真实存在**（40 行 / 1 定理），故「仅 A」是 **23** 而非 24，同名交集是 **90** 而非 89。A→B 域分布：Error 65 / Loop 15 / Modeling 4 / Model 2 / Predict 2 / Rules 2 / 无 23。

### 1.3 FateV2/Error 独有的 50 个模块（B 侧独有成果，一个都不能丢）

合计 **442 条定理 / 15,298 行**。分族：`ErrorBoundE` 系列 13 个 / 84 定理；`FirstLayer` 系列 8 个 / 76 定理；`ChainErrorBudget` 系列 5 个 / 40 定理；`ObsEst` 系列 5 个 / 31 定理；下界类 4 个 / 49 定理；其余 15 个杂项 171 定理（含 `ErrorQuadruple` 17、`CfNecessity` 31、`Layer1NoisyChain` 20、`LoopBoundReal` 19、`OptimalityThirdInstance` 15）。

<<TABLE_BONLY>>

---

## 2. 双向差异：A 独有 / B 独有 / 冲突清单

### 2.1 方法与口径

- 脚本 `scan.py` 扫描全部 `.lean` 的模块/定理/定义/行数/`namespace`/`import`，并对**注释剔除后**统计 `sorry`/`axiom`/`:True`。
- 脚本 `sigdiff.py` 对 90 个同名模块逐条提取**定理/定义签名（陈述文本）**，归一化命名空间前缀后比对：**1,837 条共同声明，仅 57 条文本不同（3.1%）**。
- 脚本 `threeway.py` 以 `Legacy/`（851 个平铺文件，含 `FitBoundary` 等）作为**共同祖先代理**，对 59 个「三方均有唯一祖先」的同名模块做三方比对。
- 对 57 条文本差异与 41/21 条单边声明**逐条抽样精读源码**确认性质（等价重写 / A 改进 / B 改进 / 真冲突）。

**基线规模（注释剔除后统计）**：

| | 文件 | 行数 | theorem | def |
|---|---:|---:|---:|---:|
| A（ProperFit 全量） | 113 | 35,761 | 1,816 | 388 |
| B（Error 域） | 115 | 40,641 | 1,521 | 288 |
| 其中 **65 交集** A 侧 | 65 | 20,554 | 1,093 | 226 |
| 其中 **65 交集** B 侧 | 65 | 25,343 | 1,089 | 223 |
| **A 独有 23** | 23 | 5,625 | 322 | 55 |
| **B 独有 50** | 50 | 15,298 | 442 | — |

> 结论先行：**在 65 个交集模块上，A 比 B 多 4 条定理、3 个定义，但 B 比 A 多 4,789 行**（B 更啰嗦、注释/证明更细）。**B 不是 A 的删减版**。

### 2.2 A 独有（仅 ProperFit 的更新）

**(a) 全库缺席的 23 个模块**（真正需要迁入的部分）：322 定理 / 5,625 行。清单见下表；其中 `Boundary/Spectrum`(47)、`Boundary/ScaleTheory`(37)、`Boundary/Stability`(33)、`Bound/MultiClass`(27)、`Boundary/CarrierBridge`(25)、`Boundary/Decidability`(22) 是主要体量。

<<TABLE_AONLY>>

**(b) 同名模块内部，A 有而 B 无的 41 条声明**（抽样精读后分类）：

| 模块 | A 独有声明（41 条） | 性质 |
|---|---|---|
| `Bound/LipschitzTransfer` | `holder_cell_error`、`cell_error_le_of_budget`、`lipschitz_is_holder`、`holder_budget_le_range`、`holder_budget_at_zero`、`step_not_holder`（6 条） | **A 的真实新增**：Hölder/Lipschitz 细化，B 完全缺失 → 值得补入 |
| `Sigma/SigmaGammaFromData` | `profData_bias_mono`、`profData_var_antitone`、`cEq_of_isFitBoundary_of_strictConvexOn`、`cExistsUnique_isFitBoundary_of_strictConvexOn`、`expAdd_strictConvex`、`two_le_exp_add'`、`varOf`、`sigmaEst`、`cErr`、`CIsFitBoundary`、`CHasFitBoundary`（11 条） | 部分真实新增（单调性/唯一性），部分是本地别名/局部定义（`cErr`/`CIsFitBoundary`） |
| `Loop/OptimalStop` | `abs_one_sub_lt_one`、`contract_pow_mono`、`exists_pow_lt`、`crosses_sigma_strict`（4 条） | A 把通用分析引理**提炼为命名定理**，B 内联了 → 语义无损失，可补可略 |
| `Bound/OptimalityGapTheory` | `IsOptimalGap`(def)、`optimal_unique_inlined`（2 条） | `IsOptimalGap` 两边都有（A `abbrev`/B `def`）；`optimal_unique_inlined` 为 A 额外改写 |
| `Bound/BridgeNW` | `cErr`、`cErr_nonneg`、`cBiasOnly`、`CProfileWeak.sample*`（9 条） | 多为**投影别名**，B 用 `_root_.Core.ErrProfileWeak.sample*` 表达同一物 → 等价 |
| `Bound/ChainBudgetBound` | `fstep`、`thetaN`、`thetaN_eq_iterate`、`fstep_iterate_closed`、`thetaN_closed`、`predFrom`、`e2eResidual_def`（7 条） | 与 A 的 `thetaN` 私有实现绑定，**迁移代价高**（见 §2.4 冲突 1） |
| `Composition/ErrBandLinkConsumer` | `chain_end_to_end_from_links_inlined`（1 条） | 内联版，次要 |

### 2.3 B 独有（仅 FateV2/Error 的更新）

**(a) 50 个独有模块 / 442 定理**（见 §1.3，必须保留）。

**(b) 同名模块内部，B 有而 A 无的 21 条声明**：

| 模块 | B 独有声明 | 性质 |
|---|---|---|
| `Sigma/SigmaUnified` | `sigmaAIC_eq_of_isFitBoundary`、`le_and_eq_sigmaAIC_at_boundary`、`capstone_sigmaFromData/Domain/AIC/InfoGain`（6 条） | **B 的真实新增**（收口 capstone），A 缺失 → 必须保留 |
| `Bound/Resolution` | `GridLowerBound`、`CellUpperBound`、`BudgetUsable`、`Satisfiable`、`alphaFromTheory` + `bound_necessary_not_sufficient`、`satisfiability_needs_extra_constant`、`alpha_measurements_differ`、`larger_sigma_easier`、`zero_sigma_infeasible`（10 条） | **B 大幅领先**：A 的 `Bound/Resolution.lean` 是**纯文档空壳（0 定理，32 行，明言"声明集为空/形式化内容待补"）**，B 已形式化 5 定理 |
| `Bound/ScoreBound` | `error_bound_gives_correct_classification_margin`（1 条） | B 新增 |
| `Bound/ChainBudgetBound` | `linWorld_predFrom'`（1 条） | B 侧变体 |
| `Bound/BridgeNW` | `_root_.Core.ErrProfileWeak.sample*`（4 条） | A 别名的等价改写（见 2.2b） |

### 2.4 三方对照与冲突清单（合并最易出错处）

**三方统计（59 个有唯一 `Legacy` 祖先的同名模块）**：共同声明 **1,145 条在祖先/A/B 三方完全一致**；**76 条 A=B≠祖先**（两边做了相同重构）；**11 条仅 A 改变**（B 保留祖先）；**0 条仅 B 改变**（B 的独有增量体现在"B 独有声明"21 条，而非改写祖先）；**26 条三方各不同**。即：**绝大部分历史内容在三条线上稳定，差异集中在少数模块。**

**真正需要警惕的「同名陈述不同」（冲突候选），逐条精读结论**：

| # | 模块 · 符号 | A 陈述 | B 陈述 | 性质 | 合并处理 |
|---|---|---|---|---|---|
| 1 | `ChainBudgetBound`：`learnErr_eq_exact`、`learnErr_le`、`chain_end_to_end_bound`、`chain_end_to_end_bound_eta_one` | 无 `xhat ≠ 0` 前件 | **多一个 `(hx : xhat ≠ 0)`** | **A 更一般（少一前件）** | **真冲突**：B 侧 `FirstLayerBound.lean:373` 等**按 6 参 `hx0` 调用**，换 A 版即编译失败 → **保留 B** |
| 2 | `SigmaGammaFromData`：`profData` 及其 6 条下游 | 返回 **`CProfileWeak`**（弱投影） | 返回 **`ErrProfile`**（强结构） | **返回类型不同** | **真冲突**：类型不兼容 → **保留 B**（B 对象更丰富） |
| 3 | `OptimalityGapTheory`：`optimal_gap_of_isOptimal(_self)` | 前件 `A θ₁ = x'` | 前件 `IsOptimal A x' θ₁`，而 `IsOptimal := (A θ = x')` | **等价**（定义展开即同） | 可任一，建议随 B |
| 4 | `SigmaLandscape` / `SigmaEstimation` / `SigmaUnified` 等 29 处 | `aicOfErr`、`cErr`、`OptimalEta.c` 等简写/本地名 | 限定名 `SigmaFromAIC.aicOfErr`、`(W).err`、`OptimalEta.c` | **等价重写**（限定名/点记号/缩写差异） | 随 B |
| 5 | `BridgeNW` 19 处 | `cErr W.toWeak` / `CProfileWeak.sample*` | `(W.toWeak).err` / `_root_.Core.ErrProfileWeak.sample*` | **等价**（A 提供 `cErr` 别名） | 随 B |
| 6 | `ChainErrorBudgetGrounded` / `ErrProfileFromData` | 简写 `predFrom` / 显式 `(n₀)` 参数 | 展开实例 / 隐式绑定器 | **等价** | 随 B |

> **一句话**：57 条文本差异中，**只有 2 组是真冲突**（`ChainBudgetBound` 多前件、`SigmaGammaFromData` 返回类型），其余 55 条均为等价重写。这正是「合并比重写安全」的关键证据。

### 2.5 明确回答（替代「谁落后」）

**没有任何一方整体领先。** A 与 B 是**分叉**：
- **A 独有而 B 缺**：23 个模块（322 定理）+ 交集内约 16 条真实新增定理（`LipschitzTransfer` 6、`SigmaGammaFromData` 单调性若干、`OptimalStop` 4 个引理）。
- **B 独有而 A 缺**：50 个模块（442 定理）+ 交集内 17 条新增（`SigmaUnified` 6 capstone、`Resolution` 5 定理、`ScoreBound` 1）。
- **B 侧独有定理数（442）> A 侧独有定理数（322）**，且 B 已全库可编译。
- **同名 81/90 定理集完全一致，陈述 96.9% 一致**——分叉发生在少数模块的**新增**上，而非大规模改写。

---

## 3. 依赖与冲突分析

### 3.1 23 个「全库缺席」模块的 import 依赖（模块级：**全部可解析**）

对 23 个模块的 52 条 import 逐条解析：**Mathlib 依赖均在同版本 Mathlib 中可用**；**ProperFit 内部依赖全部命中 A 的 23 个模块自身 或 B 已存在的模块**。8 条"看似未解析"的 import，经追踪**全部指向 23 个模块彼此**（形如 `Spectrum→ScaleTheory→ProfileDetermined→FitBoundary`、`BandCompositionIndexed→General→BandComposition`、`SigmaNotEndpointDetermined→SigmaFromSequence`、`Constructive→Spectrum`），即**这 23 个模块构成一个自洽的依赖闭包**，可整体迁入。

映射到 B 的落地目标（节选）：`Boundary/FitBoundary→Error/FitBoundary`、`Bound/FitBoundaryN→Error/FitBoundaryN`、`Composition/AcceptsGeneral→Error/AcceptsGeneral`、`Identifiability/SigmaFeasible→Error/SigmaFeasible`、`Boundary/VerdictUniversal→Error/VerdictUniversal`、`Basic/CoreBasics→Modeling/CoreBasics`（**跨域**）。

### 3.2 命名空间层面的依赖风险（**必读，最高频踩坑点**）

B 的命名空间**并不统一**，实测 `FateV2/Error` 顶层命名空间分布：`FateV2.Error` 71 个、`FateV2.ErrorN` 9 个、其余为一模块一命名空间（`FateV2.Error.Core`、`FateV2.Error.AcceptsGeneral`、`FateV2.Error.Stage2.ErrorBoundE1…`、甚至 `FateV2.Predict.Stage2.ErrorBoundE2cFull`）。

⟹ **绝对不能对 23 个模块做全局 `ProperFit → FateV2.Error` 前缀替换**。必须逐条映射：
- `ProperFit.Core.*` → `FateV2.Error.Core.*`（B 的 `FitBoundary.lean` 定义 `FateV2.Error.Core.ErrProfileWeak` 等）
- `ProperFit.ErrorN.*` → **`FateV2.ErrorN.*`**（是**同级命名空间**，不是 `FateV2.Error.ErrorN`！B 的 `BridgeNW`/`ErrProfileN` 均在 `FateV2.ErrorN`）
- `ProperFit.<ModuleSpecific>`（`Spectrum`/`UniversalBoundary`/`AcceptsGeneral`/`LipschitzTransfer`/`Constructive`/`Decidability`/`ResolutionBudget`/`SigmaFromSequence`）→ 按 B 同类模块惯例落到 `FateV2.Error.<Module>` 或 `FateV2.Error` 根，**需逐模块对照 B 现有命名空间确定**。
- `ProperFit.Basic.*` → `FateV2.Modeling.*`（**跨域**，`StateSpace` 在 `Modeling/Basic.lean` 定义于 `FateV2.Modeling`）。

### 3.3 迁入 23 模块时的同名定理冲突

**6 处短名重复**（仅 `Constructive` 与 `UniversalBoundary` 两个模块），且**陈述逐字相同**：

| A 新模块 | 冲突符号 | 已存在于 B | 结论 |
|---|---|---|---|
| `Constructive.lean` | `acceptsG_self_of_nonneg`、`acceptsG_lo_le`、`acceptsG_self_zero`（+1） | `Error/AcceptsGeneral.lean` | 同陈述重复声明 → **删除/改为复用**，不可直接并列 |
| `Boundary/UniversalBoundary.lean` | `univ_profExp_boundary_iff`、`univ_existsUnique_isFitBoundary_of_strictConvexOn` | `Error/AudUnivLayer2.lean` | 同陈述重复 → **去重** |

其余 21 个模块**无跨模块重名**；23 模块**彼此之间**也无同命名空间重名（实测 0）。**若迁入到同一命名空间且不去重，会触发 Lean `duplicate declaration` 编译错误。**

### 3.4 合并的最大风险：B 独有模块依赖「A 已改动」的交集模块

这是「求并集」时唯一会**破坏现有构建**的路径。实测（`importgraph.py`）：

- **`ChainBudgetBound`（A 侧改动：去掉 `xhat≠0`、`thetaN` 私有化）被 B 侧 12 个模块 import，其中 9 个在 Error**：`EstimateErrorBound`、`FirstLayerBound`、`FirstLayerExpectation`、`FirstLayerExpected`、`FirstLayerExpectedFinal`、`FirstLayerExpectedGeneral`、`FirstLayerUnified`、`Layer1NoisyChain`、`SigmaGammaFromData`。其中 `FirstLayerBound.lean:373` 明确**按 6 参 `hx0` 调用** `ChainBudgetBound.learnErr_le`。→ **若把 A 的 `ChainBudgetBound` 换入，这 9 个模块立即编译失败。**
- **`OptimalityGapTheory`（A 改了前件写法）→ 被 B 独有 `FirstLayerCapstone` import**（但该模块只用 `IsOptimalGap` 类型与 `optimalGap_trans`，未直接调用被改的 `optimal_gap_of_isOptimal`，风险中低）。
- **`SigmaLandscape` → 被 B 独有 `R44SigmaAssembly` import**；**`SigmaEstimation` → 被 `NoiseIdentifiability`、`SigmaLandscape`、`SigmaToVerdict`、`SteadyErrEstimate` import**。
- 量化：**50 个 B 独有 Error 模块中有 17 个 import 了至少 1 个交集模块**；其中 11 个可在 1–2 跳内到达一个「A 已改动」模块。

**⟹ 合并铁律：65 个交集模块一律以 B 版为准，不替换。** A 侧的改动若要吸收，只能"加法"（新增定理/定义），不能"改签名"。

---

## 4. 三个整合方案 + 推荐

> 前提修正后，三方案均围绕**求并集**，区别在"基座选谁 / 是否隔离"。

### 方案甲：并集式增量合并（B 为基座，推荐）

- **做法**：保留 B 全部 115 Error 模块与其余域；把 A 的 23 个全库缺席模块迁入 `FateV2/Error`（逐模块命名空间映射、import 改指 B）；去重 6 处同名；对 65 交集模块**以 B 为准**，仅**选择性追加** A 的 16 条无冲突新增定理（`LipschitzTransfer` 6、`OptimalStop` 4、`SigmaGammaFromData` 部分）。
- **工作量**：23 文件 / 5,625 行落地；52 条 import + 138 处标识重写；6 处去重；约 16 条可选补丁；`FateV2All.lean` 增加 23 条 import。
- **风险**：**中低**。全部为新增，对既有 115 模块零修改；唯一新增冲突是 6 处同陈述重名（已识别）。A 的 `ChainBudgetBound`/`Resolution`/`profData` 等**不替换**，绕开所有真冲突。
- **对 1076 模块构建的影响**：新增 23 模块，既有模块不变；若命名空间/import 映射正确，`FateV2All` 仅 jobs 数增加，不破坏。
- **可回滚性**：**高**——删除 23 个新文件 + 还原 `FateV2All.lean` 一行改动即回到原状。

### 方案乙：以 A 为基座重建 Error（吸收 B 独有）

- **做法**：用 A 的 90 个同名模块**替换** B 的 65 个 Error 交集模块（其余 25 个替换到 Modeling/Loop/... 对应域），再补回 B 独有的 50 个 Error 模块；全量重做命名空间/import。
- **工作量**：113 模块 / 35,761 行全量重写；338 条 import + 628 处标识；**且需重接线 B 独有 50 模块的调用点**（至少 9 个 `ChainBudgetBound` 调用者 + `FirstLayerCapstone` + `R44SigmaAssembly` 等）以适配 A 的签名（`hx` 前件、`profData` 返回类型、`IsOptimal` 前件）。
- **风险**：**高**。真冲突 2 组全部踩中；A 侧 `Resolution` 是空壳，会**丢失 B 的 5 条定理**；`ChainBudgetBound` 体系不兼容。
- **对 1076 模块构建的影响**：改动核心枢纽（`ChainBudgetBound`、`SigmaEstimation` 等被多模块依赖），**极可能破坏 `FateV2All`**。
- **可回滚性**：**低**（大量交叉改动，只能靠分支回退）。

### 方案丙：双轨并存（A 独立成域 `FateV2/ErrorV3/`）

- **做法**：把 A 的 113 模块整体放入 `FateV2/ErrorV3/`，命名空间改 `FateV2.ErrorV3.*`，import 指向 A 自身定义或 `FateV2.Modeling`；与 Error 并存，可选 `alias` 桥接。
- **工作量**：113 文件 / 35,761 行落地 + 命名空间重写（390 import / 766 标识）；`FateV2All.lean` 增 113 条 import；可选桥接别名约 90 条。
- **风险**：**低**（对现有 Error 构建**零修改**，隔离最好）；但**体积最大、大量重复**（81/90 与 Error 语义重复），长期双份维护、语义漂移。
- **对 1076 模块构建的影响**：新增 113 独立模块，不触碰既有；仅增大构建时间与磁盘。
- **可回滚性**：**高**（删 `ErrorV3/` + 还原 `FateV2All`）。

### 方案对比表

| 维度 | 甲 增量合并（推荐） | 乙 以 A 重建 | 丙 双轨并存 |
|---|---|---|---|
| 新增文件/行 | 23 / 5,625 | 113 / 35,761（替换 90） | 113 / 35,761 |
| 需改 import/标识 | 52 / 138 | 338 / 628 + 50 模块重接线 | 390 / 766 |
| 触碰既有 Error 模块 | **0** | 90 替换 + 大量 | **0** |
| 丢失内容风险 | 无 | 高（`Resolution` 等） | 无（但重复） |
| 命中真冲突 | **无**（绕开） | 2 组全部命中 | 无（隔离） |
| 构建破坏风险 | 中低 | **高** | 低 |
| 回滚性 | 高 | 低 | 高 |
| 体积/维护 | 最小 | 中 | 最大 |

### ✅ 推荐：方案甲

理由：**它是唯一同时满足"两边独有内容都保留、又不破坏既有 1076 模块构建"的方案**。B 已是可全库编译的超集基座（115 模块 / 1,521 定理 vs A 在 Error 的 65 模块），其独有 50 模块 / 442 定理必须原样留存；A 的价值集中在 23 个全新模块（322 定理）与少量新定理，这些均可"纯加法"并入而不触碰 B 的既有签名。方案乙会踩中 2 组真冲突并丢掉 B 的 `Resolution` 定理；方案丙虽安全但制造一倍重复、长期难维护。**甲以最小风险拿到 A 全部增量价值。**

---

## 5. 实施步骤与验收判据（针对方案甲）

### 阶段 0：基线与预检（只读）
1. 建分支/打 tag：`git checkout -b merge/properfit-v3`（**不可逆操作前的唯一保险**）。
2. 记录基线：`lake build FateWorld.FateV2All`（现状约 9,735 jobs，成功）并留日志。
3. 确认 A 可编译：**已核验 A 全部 113 个模块均有 `.olean`**（`lib/.lake/build/lib/lean/ProperFit/` 下 128 个含库根；23 个目标模块 23/23 齐全），表明 A 曾成功构建。实施前建议在 A 目录 `$env:LEAN_NUM_THREADS='1'; lake build ProperFit` 再取一次退出码作干净复核。
- **验收**：基线 `FateV2All` 成功日志；A 侧 `lake build ProperFit` 成功（0 error）。

### 阶段 1：落地 23 个模块文件
4. 用脚本 `migrate_map.py`（新建）产出「A 模块 → 目标路径/目标命名空间/import 重写规则」逐条映射表（**禁止全局前缀替换**，按 §3.2 规则逐条）。
5. 复制 23 个 `.lean` 到 `FateV2/Error/`（保持 basename），**去 BOM**（UTF-8 no BOM），应用命名空间/import 重写。
- **验收**：逐模块 `lake build FateWorld.FateV2.Error.<Name>` 成功；`Select-String -Pattern 'sorry|admit|^axiom'` 命中 0（注释除外）。

### 阶段 2：解决 6 处同名冲突
6. 对 `Constructive` 的 4 个 `acceptsG_*`、`UniversalBoundary` 的 2 个 `univ_*`：删除新模块中的重复声明或改为引用 B 既有定理（陈述已核实相同）。
- **验收**：`lake build` 无 `duplicate declaration`；`AxiomGateAll` 不新增越界。

### 阶段 3：接入总表并全量验证
7. 在 `FateWorld/FateV2All.lean` 追加 23 条 `import FateWorld.FateV2.Error.<Name>`。
8. `$env:LEAN_NUM_THREADS='1'; lake build FateWorld.FateV2All`。
9. `$env:LEAN_NUM_THREADS='1'; lake build FateWorld.AxiomGateAll`。
- **验收（硬性）**：
  - `lake build FateWorld.FateV2All` **成功**，jobs 数 = 基线 + 新增量；
  - `lake build FateWorld.AxiomGateAll` **成功**，且**仅** `propext`/`Classical.choice`/`Quot.sound` 三条公理，无越界；
  - 全库 `grep -r '\bsorry\b\|\badmit\b'` 剔除注释后 **0**；无自定义 `axiom`；
  - 新增文件 **无 BOM**；`FateV2All` 之外不得改动既有 115 模块。

### 阶段 4（可选）：追加 A 的 16 条无冲突新定理
10. 优先 `LipschitzTransfer`（+6，B 完全缺失、纯加法最安全）、`OptimalStop`（+4 引理）、`SigmaGammaFromData`（`profData_bias_mono`/`var_antitone`，需按 B 的 `ErrProfile` 类型重述）。
- **验收**：同阶段 3；且不修改 B 既有定理签名。

### 阶段 5：登记与回滚演练
11. 在 `_inventory/收容层迁移登记.md` 记录 23 个新模块来源与证明链；演练回滚（删 23 文件 + 还原 `FateV2All`）并再次 `FateV2All` 成功。
- **验收**：`git diff` 仅含预期新增；回滚后 `FateV2All` 仍成功。

### 需要的脚本/工具
`migrate_map.py`（A→B 路径+命名空间映射生成）、`rewrite_ns.py`（按映射逐条改写 + 去 BOM）、`dedupe_check.py`（重名检测）、`verify.ps1`（串联两次 build + sorry/axiom/BOM 扫描）。本次已产出的 `scan.py`/`sigdiff.py`/`threeway.py`/`importgraph.py` 可直接复用为验收证据。

### 不可逆操作预警
- **覆盖既有 `.lean`**：本方案**不覆盖**任何 B 既有文件；若实施中需要覆盖，必须先 commit。
- **`lake clean`**：会清空 `.olean`，触发长时间全量重编（约 9,735 jobs 起），非必要不执行。
- **删除 `Legacy/`**：A 侧 8 条 import 的祖先参考在 `Legacy/`，**禁止删除 Legacy** 直到 3 方比对归档。
- **改名/移动既有模块**：会级联影响 154 处跨层重名与 `FateV2All`，本方案不做。

---

## 6. 风险与不可逆操作

| 风险 | 等级 | 说明 | 缓解 |
|---|---|---|---|
| 命名空间误映射（`ProperFit` 全局替换） | 高（若用 sed） | `ProperFit.ErrorN` 应→`FateV2.ErrorN` 而非 `FateV2.Error.ErrorN`；`Basic`→`Modeling` | 逐模块映射表，禁全局替换 |
| 6 处同陈述重名 | 中 | 不去重则 `duplicate declaration` | 阶段 2 去重 |
| 误替换 `ChainBudgetBound` 等枢纽 | 高 | 会破坏 9+ 个 B 独有模块 | 交集一律以 B 为准，只做加法 |
| 语义空洞 / `= True` 定理 | 中（既有债） | `VerdictUniversal.lean` 有 **4 个** `Stub3_le_*_true : … = True`（**A、B 两侧完全相同**，非迁移引入） | 登记为已知债，本次不新增、不处理；如需清理单独立项 |
| `sorry` 混入 | 低 | A 侧 14 处 `sorry` 全在**注释**（"本文件不含 sorry"）；B 侧 `ContinuousEvalQ` 1 处 `sorry` 在**文档代码块**里 | 迁移后注释剔除扫描确认为 0 |
| 构建时间/资源 | 低 | `FateV2All` 约 9,735 jobs，新增 23 模块小幅增加 | `LEAN_NUM_THREADS=1`，单线程稳定优先 |
| `.lean` 带 BOM | 低 | 会导致构建异常 | 落地时统一 UTF-8 无 BOM |

**铁律约束（写入方案，实施时必须满足）**：
- 零 `sorry` / `admit` / 自定义 `axiom`；语义空洞（`: True :=`、`∧ True`、`True → True`）**不得新增**进定理列表；
- 全库仅允许 `propext` / `Classical.choice` / `Quot.sound`（`AxiomGateAll` 编译期闸门强制）；
- 改动后 `lake build FateWorld.FateV2All`（约 9,735 jobs）必须成功；
- `FateV2/` 与 `Legacy/` 命名空间未隔离（154 处跨层重名），**总入口 `FateWorld.lean` 不可构建属已知状态，不得试图修**；只用 `FateV2All` 或逐模块构建；
- `.lean` 无 BOM；构建 `$env:LEAN_NUM_THREADS='1'`。

### 未核实 / 保留项（如实标注，不臆测）
1. **A 全量 `lake build ProperFit` 的最终退出码**：已核验 A 的 **113/113 模块均存在 `.olean`**（`lib/.lake/build/lib/lean/ProperFit/`，23 个目标模块 23/23 齐全），故 A 可编译这一点**已由构建产物证实**；但本次**未重跑全量构建取退出码**（为节省资源并避免与并行任务争用），实施前建议补一次干净 `lake build ProperFit`。
2. **`FateV2All` 精确 jobs 数**：采信需求方所述「约 9,735 jobs / 成功」，本次**未重跑**全量构建（避免与并行任务争用资源）。
3. `Legacy/ProperFit-6e03674/` 原始快照目录**已不在磁盘**（`Legacy/` 现为 851 个平铺文件）；三方比对以「`Legacy/` 中同名平铺文件」作祖先代理，非严格 git 祖先——仅用于**方向**判断，不作精确 diff 依据。
4. B 侧 50 独有模块是否全部为「有效、非冗余」内容：已核验其定理/行数与 import，但**未逐条评审证明质量**；其中 `FirstLayerExpectedFinalRedundant`（3 定理）等从命名看疑为冗余变体，建议后续单独审计。

---

## 附录：可复现脚本与产物

| 脚本（`_inventory/v3_analysis/`） | 作用 | 产物 |
|---|---|---|
| `scan.py` | 全量扫描模块/定理/定义/行数/命名空间/import，注释剔除后统计 sorry/axiom/`:True` | `module_compare.csv`、`thm_diff.csv`、`raw_decls.json` |
| `sigdiff.py` | 90 同名模块逐条**签名（陈述）**比对 | `sig_mismatch.csv` |
| `threeway.py` | 以 Legacy 为祖先代理的**三方**（祖先/A/B）声明分类 | `threeway_detail.csv` |
| `scope.py` | 23/90/113 模块的 import/标识重写量、重名碰撞、空洞扫描 | 终端输出 |
| `importgraph.py` | FateV2 反向依赖图、B 独有模块对「A 已改」模块的依赖 | 终端输出 |
| `final_stats.py` | 各口径行数/定理汇总、B 独有 50 模块清单 | 终端输出 |
| `gen_tables.py` | 生成本文三张明细表 | `table_modules.md`、`table_bonly.md`、`table_aonly.md` |

复现：`cd Fate-world-prediction; python _inventory/v3_analysis/scan.py; python _inventory/v3_analysis/sigdiff.py; python _inventory/v3_analysis/threeway.py; python _inventory/v3_analysis/importgraph.py; python _inventory/v3_analysis/final_stats.py; python _inventory/v3_analysis/gen_tables.py`
