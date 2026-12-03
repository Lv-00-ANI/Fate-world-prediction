# FateV2/Error 层按 v3 范式重构方案

> **性质**：只读分析 + 方案设计，未修改任何 `.lean`。
> **落地仓库（改这里）**：`命运计划/Fate-world-prediction/FateWorld/FateV2/Error`（115 个 flat 模块，即「我们这里的误差层」，是世界模型理论的一个组成部分）。
> **重构模板（照它的风格）**：`误差-拟合过拟合界/lib/ProperFit`（v3，结构化重构版；proper-fit 论文是其子论文）。
> **内容来源**：两边并集——v3 的 23 个全库缺席模块 + FateV2/Error 的 50 个独有模块（442 定理）+ 65 个交集模块取更优者。
> **依据**：作者澄清「目标仓库还是我们这里误差这个层，按 v3 的方式重构……目标是世界模型」。故**不把 v3 当主库**，只借其**结构化组织范式**重整 FateV2/Error。
> **可复现**：数据由 `_inventory/v3_analysis/` 脚本产出（附录）。

---

## 0. 结论摘要

把 `FateV2/Error` 的 **115 个 flat 模块**按 v3 的目录分层法重整：**111 个留在 Error 重组为 8 个语义子目录**（`Basic/ Boundary/ Bound/（含 E/ FirstLayer/ Chain/ 三族）Composition/ Sigma/ Identifiability/ Estimation/ Dimension/`；原拟的 `Geometry/` 因两个几何模块迁 `Rules/` 而取消），**4 个本质属他域者跨域迁出**（`GridGeometry`/`TightCells`→`Rules/`，`MainLoopSupportBridge`/`Layer1NoisyChain`→`Loop/`，见 §3.5）；并把 v3 的 **23 个缺失模块**按同范式补入，**原样保留** FateV2 独有的 **50 个模块 / 442 定理**。
关键结论：**v3 的「结构化」是目录分层，命名空间是与之正交的语义分区**（实测 v3 的 `Bound/Loss.lean` 用 `namespace ProperFit.ErrorN`、`Boundary/FitBoundary.lean` 用 `ProperFit.Core`）——所以重构 FateV2 时**目录按 v3 重组、命名空间维持 FateV2 现有语义分区不变**，即可既符合 v3 范式、又**不必改动 162 条跨域/外部名称引用**（只改 import 路径）。
工作量：111 个模块在 Error 内移动 + 4 个跨域迁出（到 Rules/Loop）+ 迁入 23 个模块（5,625 行 / 322 定理）+ 65 交集小补；涉及内部 142 条、外部 162 条 import 边（73 个外部引用文件，`GroupA.lean` 是集中点）。**风险等级：中**（要动已有模块与集中引用点，但用「转发 shim + 分批 + 脚本改 import」可压到可控）。**Error 层定理数不低于现值（1,470 + 新增≈316 ≈ 1,786），另有 51 条随 4 个模块迁出到 Rules/Loop，全仓定理数不变。**

---

## 1. v3 结构范式提炼（本方案核心）

### 1.1 子目录职责边界（用 v3 真实模块举例）

v3 按「误差理论的逻辑层」分目录，**每层一个主题**，实测量（`ProperFit/`）：

| 子目录 | v3 模块数 | 职责边界 | 代表模块 |
|---|---:|---|---|
| `Basic/` | 3 | 判据的算术定义与最简形式（合规谓词、拟合最优、`StateSpace` 等基础结构） | `Basic/Basic.lean`（`StateSpace`）、`Basic/CoreBasics.lean`、`Basic/OptimalFit.lean` |
| `Boundary/` | 20 | **边界点**：存在性、唯一性、下界，以及「裁决的层谱」（Verdict 系列） | `Boundary/FitBoundary.lean`（核心定义）、`FitBoundaryLowerBound`、`VerdictUniversal`、`Decomposition` |
| `Bound/` | 23 | **误差上界**：评分/损失/Lipschitz/支撑/链式预算/最优性间隙等一切「界」的计算 | `Bound/ErrorBound.lean`、`Bound/Loss.lean`、`Bound/ChainErrorBudget.lean`、`Bound/OptimalityGapTheory.lean` |
| `Composition/` | 22 | **组合**：把剖面/判据在多层、多段之间拼成端到端（误差剖面、判据合成、带容差组合） | `Composition/ErrProfile.lean`、`Composition/ErrorCriterion.lean`、`Composition/EndToEndError.lean` |
| `Sigma/` | 12 | **σ 的来源**：AIC / 数据 / 域知识 / 信息增益 / 估计 / 景观 / 收口 / 到裁决 | `Sigma/SigmaFromAIC`、`Sigma/SigmaUnified`、`Sigma/SigmaToVerdict` |
| `Identifiability/` | 5 | **可辨识性**：维度、σ 能否由数据定、噪声可辨识 | `Identifiability/Dimensions`、`SigmaFeasible`、`SigmaProvider` |
| `Estimation/` | 4 | **估计器**：Gauss–Markov、观测估计强/弱 | `Estimation/GaussMarkovScalar`、`ObsEstimationStrong` |
| `Geometry/` | 4 | **几何/形式概念**：FCA、形式背景、网格几何、紧单元 | `Geometry/FCA`、`Geometry/GridGeometry`、`Geometry/TightCells` |
| `Dimension/` | 2 | **维度/量级**：误差图、误差量级 | `Dimension/ErrorGraph`、`Dimension/ErrorMagnitude` |
| `Founding/` | 5 | **基础设定**：世界模型、情景、帧、轨迹生成 | `Founding/WorldModel`、`WorldScenario` |
| `Loop/` | 12 | **闭环机制**：主循环、收敛、最优停止、回写 | `Loop/MainLoop`、`Loop/Convergence` |
| `(root)` `Constructive.lean` | 1 | 构造性实例总汇 | `Constructive.lean` |

> 说明：任务书里提到的 `InfoTheory/`、`Physics/` 在磁盘上**并不存在**（已核验）。v3 实际为 **11 个子目录 + 根 `Constructive.lean`**。其中 `Founding/`、`Loop/` 的内容在 FateV2 里属于 `Modeling/`、`Model/`、`Predict/`、`Loop/` 等**独立域**，**本次不搬动**；故 FateV2/Error 重构只需 v3 的 **9 个**子目录（§2）。

### 1.2 命名空间约定规律（关键：与目录正交）

v3 的命名空间**不是按目录划分**，而是**语义分区**——同一个顶层 `ProperFit` 之下按「语义角色」分子空间：

| 语义命名空间 | 含义 | 用例（跨多个目录） |
|---|---|---|
| `ProperFit`（根） | 全库门面 / 最通用类型（如 `StateSpace`） | `Basic/Basic.lean` 的 `namespace ProperFit` |
| `ProperFit.Core` | **共享核心结构**：`ErrProfileWeak`、`ErrProfile`、`IsFitBoundary`… | `Boundary/FitBoundary.lean`（`namespace ProperFit` → `Core`）；`Boundary/Stability.lean` 也用 `Core` |
| `ProperFit.Error` / `ProperFit.ErrorN` | **裁决/边界/离散计算** 的共享命名空间 | `Bound/Loss.lean` 用 `ProperFit.ErrorN`；`Composition/ErrProfile.lean` 用 `ProperFit.Error` |
| `ProperFit.<Module>` | 模块私有（如 `ProperFit.Spectrum`、`ProperFit.Decidability`） | `Boundary/Spectrum.lean` 等 |

**规律总结**：目录=「逻辑主题层」，命名空间=「语义角色」。二者**互不绑定**。因此——
> **迁移到 FateV2 的结论**：重构 **只改目录与 import 路径**，**命名空间保持 FateV2 现有语义分区**（`FateV2.Error` / `FateV2.ErrorN` / `FateV2.Error.Core` / `FateV2.Error.<Module>`）。这也正是 v3 的精神，并且**不会波及 162 条外部全限定引用**（只换 import 行）。仅 **23 个新迁入模块**需要把 `ProperFit.*`→`FateV2.*` 改名（见 §3）。

### 1.3 模块粒度 / 定理命名 / docstring 格式 / 登记头

- **模块粒度**：一模块一主题，约 120–900 行；连「转发模块」也带完整 4 段说明并声明空 namespace（见 §1.4 的 `ErrProfile.lean`）。
- **定理命名**：`snake_case` + 语义前缀（`err_`、`total_`、`toWeak_`、`sigma_`、`profile_`…）；结构字段投影用 `Struct.field`。无 F/E 编号式命名。
- **docstring 格式（v3 的招牌）**：文件顶部 `/- … -/` 块，**固定 4 段**，实测 **110/113 模块齐全**：
  1. `## 内容` —— 讲清定义、直觉、公式（LaTeX）；
  2. `## 主要结果` —— **三列表格**：`| 定理 | 内容 | 依赖 |`；
  3. `## 与整体结构的关系` —— 上下游（本模块依赖谁、谁引用它、在整个结构的哪一环节）；
  4. `## 口径与约定` —— 边界约定、退化情形、明确声明「本库不主张什么」。
- **顺序**：**文档块在最前 → 再 `import` → 再 `namespace`**（实测 108/113 为「文档先于 import」；仅 3 个薄模块 `ConstraintMonotone/ProfileDetermined/UnattainedInfeasible` 无 4 段头）。**这与 FateV2 现有「import 在前、`# 迁移登记` 工程日志在后」的风格相反**。
- **无「设计/迁移登记头」**：v3 没有 FateV2 那种 `## 来源/动作/依赖裁决/状态` 的工程日志头；v3 用 4 段**数学说明**。故迁入/搬动时应把 FateV2 的工程日志信息**压缩进「口径与约定」或丢弃**，改成 v3 的数学化说明。
- **公理自证**：v3 有 4 个模块用 `#print axioms` 自证只用三条公理。

### 1.4 一个典型模块的完整骨架（可照抄）

**骨架 A：最小转发模块**（`ProperFit/Composition/ErrProfile.lean`，原文 30 行）——

```lean
/-
# ErrProfile —— 误差剖面的转发入口与索引登记

## 内容
本模块是转发模块：不引入新的数学对象，也不证明任何命题。它登记误差剖面这一概念
在本库中的两个落点，即离散索引版 `ProperFit.Composition.ErrProfileN` 中的结构
`ErrProfileN`（γ ∈ ℕ）与连续索引版 `ProperFit.Core.ErrProfileWeak`（γ ∈ ℝ）……
并声明空命名空间 `ProperFit.Error` 以保持命名空间结构。

## 主要结果
| 定理 | 内容 | 依赖 |
|---|---|---|
| 无 | 本模块不含定理，只声明空命名空间 `ProperFit.Error` | — |

## 与整体结构的关系
本模块依赖 `ProperFit.Composition.ErrProfileN`，库内无其他模块引用本模块……

## 口径与约定
离散版与连续版是平行的两套定义，本模块不主张从离散到连续的嵌入……
-/

import ProperFit.Composition.ErrProfileN
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace ProperFit.Error

end ProperFit.Error
```

**骨架 B：含定理的模块头 + 结果表**（`ProperFit/Bound/Loss.lean` 前 45 行节选）——

```lean
/-
# Loss —— 三层损失及其合成区间

## 内容
本模块把损失来自多处这一观察落成三层结构：ℓ_model、ℓ_abst、ℓ_pred，三层并列于结构 `Loss`……
总损失为三项之和 ℓ_total = ℓ_model + ℓ_abst + ℓ_pred。
本模块证明：若三层各自合格，则总损失落在 [3σ−3ε, 3σ+3ε] 内。

## 主要结果
| 定理 | 内容 | 依赖 |
|---|---|---|
| `total_lower` | 三层皆合格时 3σ−3ε ≤ ℓ_total | `Loss.allOk` 的三个分量与合格判定的下界 |
| `total_upper` | 三层皆合格时 ℓ_total ≤ 3σ+3ε | `Loss.allOk` 的三个分量与合格判定的上界 |
| `total_sound` | 总损失落在 [3σ−3ε, 3σ+3ε] | `total_lower` 与 `total_upper` |

## 与整体结构的关系
本模块依赖定义离散合格判定的模块，并复用其 `accepts` 谓词；库内其余模块不引用本模块……

## 口径与约定
建模层损失取常值 0……退化情形：当 ε > σ 时下界可为负，`total_lower` 仍然成立，只是不再提供正的信息。
-/

import ProperFit.Bound.FitBoundaryN
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace ProperFit.ErrorN
```

### 1.5 「v3 风格规约」清单（写代码照抄）

1. **目录**：一个文件只属一个语义层子目录；本重构用 9 个子目录（`Bound/` 下再分 `E/ FirstLayer/ Chain/`）。
2. **文件骨架顺序**：`文档块 → import → namespace → 声明`。不留 FateV2 的 `# 迁移登记` 工程头。
3. **4 段 docstring 必写**：`## 内容`、`## 主要结果`（三列表格）、`## 与整体结构的关系`、`## 口径与约定`。
4. **命名空间**：语义分区、与目录正交；迁移 FateV2 维持 `FateV2.Error*` 现名，不按目录改名。
5. **定理命名**：`snake_case` + 语义前缀；投影用 `Struct.field`。
6. **粒度**：一模块一主题、120–900 行；转发模块也写满 4 段 + 空 namespace。
7. **不引入工程日志**：审计/修复/轮次记录压缩进「口径与约定」一句话或删除。
8. **无 BOM、`LEAN_NUM_THREADS=1` 构建、零 sorry/axiom**（铁律）。

---

## 2. `FateV2/Error` 模块 → v3 子目录归类（留在 Error 的 111 个；4 个跨域见 §3.5）

### 2.1 归类原则

1. **交集模块（65 个）以 v3 实际所在子目录为准**（客观，无争议）；据此纠正了 2 处：`FitBoundaryN`→`Bound/`（非 Boundary）、`SigmaProvider`→`Identifiability/`（非 Sigma）。
2. **FateV2 独有（50 个）按内容族归**：`ErrorBoundE*`→`Bound/E/`、`FirstLayer*`→`Bound/FirstLayer/`、`ChainErrorBudget*`→`Bound/Chain/`、`ObsEst*/GaussMarkov*/EstimateErrorBound`→`Estimation/`、`H3/H5/BlockLayer/ErrorQuadruple/Lipschitz*/Score*/LoopBound*/PipelineLipschitz/SteadyErrEstimate`→`Bound/`、`AudUnivLayer2*`→`Boundary/`、`CfNecessity/NoiseIdentifiability`→`Identifiability/`、`R44SigmaAssembly`→`Sigma/`。
3. **Error 不设 `Loop/`、`Founding/`、`Geometry/` 子目录**：闭环/世界模型机制在 `FateV2/Loop`、`Modeling/Predict` 独立域（本次不动）；几何（`GridGeometry`/`TightCells`）本质属 FateV2 的 `Rules/` 几何族，**跨域迁出**（§3.5）。与之相关的 5 个跨域桥/链模块按语义落到 `Bound/`、`Composition/` 或迁 `Loop/`。
4. **`Bound/` 过载（54 个）**：在 v3「单层」基础上做**族内二级** `Bound/E/`(13)、`Bound/FirstLayer/`(8)、`Bound/Chain/`(5)，`Bound/` 根剩 28，仍属 v3 单层精神。

### 2.2 全量归类表（留在 Error 的 111 个，逐文件；4 个跨域模块见 §3.5）

<<TBL_CLASSIFY>>

### 2.3 按子目录汇总（重构前，定理数=注释剔除后）

<<TBL_DIRS>>

> **定理核对**：留在 Error 的 **111 模块合计 1,470 定理**；另 **51 定理随 4 个跨域模块**（`GridGeometry`6 + `TightCells`14 + `MainLoopSupportBridge`11 + `Layer1NoisyChain`20）迁出到 Rules/Loop，**全仓定理总数不变**。移动文件不改变任何定理，故「重构前→重构后」逐模块定理数即上表「定理」列（不变）。新增见 §3。

### 2.4 与 lead 归类初稿的差异（均已逐条核实）

| 模块 | lead 初稿 | 本方案 | 理由 |
|---|---|---|---|
| `FitBoundaryN` | Boundary | **Bound** | v3 实际在 `Bound/FitBoundaryN.lean` |
| `SigmaProvider` / `SigmaDataDependence` / `SigmaFeasible` | Sigma（lead 已自注纠正） | **Identifiability** | v3 实际在 `Identifiability/` |
| `AudUnivLayer2` / `AudUnivLayer2b` | Composition | **Boundary** | 内容是 `univ_profExp_boundary_iff` 等**边界定理**，比照 v3 `UniversalBoundary`（在 Boundary/） |
| `ContinuousEvalQ` | Composition | **Bound** | ℚ 值 `thetaN` 递推求值，属**上界计算**辅助 |
| `CfNecessity` | Composition | **Identifiability** | 反事实必要性＝因果**可辨识**，且依赖 `Predict`（干预） |
| `GridGeometry` / `TightCells` | 暂留 Error/ 或 GeometryLocal | **`Rules/`（跨域）** | v3 归 `Geometry/`；FateV2 无 Geometry 域、FCA/几何族在 `Rules/`；二者自含无 Rules 依赖，迁 `Rules/` 安全（§3.5） |
| `MainLoopSupportBridge` / `Layer1NoisyChain` | Composition / Bound | **`Loop/`（跨域）** | 本质是主循环桥/闭环噪声链，重度依赖 `Loop.*`（§3.5） |

> 其余 106 个与 lead 初稿一致。上表差异仅为「更贴近 v3 实际 / 更贴内容」，可被作者覆盖。

### 2.5 跨域依赖：这些 import 指向 Error 之外，**重构时保持不动**

有 **44 个 Error 模块**依赖 Error 之外的域；移动 Error 文件时，**只改 Error 内部 import，跨域 import 原样保留**：

| 依赖的外部域 | 依赖它的 Error 模块数 | 例（务必保持指向不变） |
|---|---:|---|
| `FateV2.Loop` | 24 | `ChainBudgetBound → Loop.ThetaConvergence`、`OptimalityGapTheory → Loop.ConvergeToOptimalV2`、`SigmaLandscape → Loop.OptimalEta` |
| `FateV2.Modeling` | 10 | `FitBoundary → Modeling.CoreBasics`、`ObsEstimationWeakConsumer → Modeling.ObsEstimationWeak` |
| `FateV2.Predict` | 7 | `CfNecessity → Predict.T43Abduction`、`OptimalityThirdInstance → Predict.InterventionTight`、`ErrorBoundE2d/E2f → Predict.ErrorBoundE2c/E2e` |
| `FateV2.Export` | 1 | `ErrProfileN → Export.Export` |
| `FateV2.Meta` | 1 | `R44SigmaAssembly → Meta.AssemblyGainShared` |
| `FateV2.Rules` | 1 | `LoopBound → Rules.Completeness` |

> 这 6 个外部域的**模块 id 不变**，故这些 import 行**一字不改**；重构只处理 `FateWorld.FateV2.Error.*` 前缀的 import。

---

## 3. v3 缺失的 23 模块 → 迁入 FateV2/Error 落点

23 个模块按 v3 原目录同构落位（`Bound/ Boundary/ Composition/ Sigma/` + 根 `Constructive.lean`），并按「`ProperFit.*` → `FateV2.*`」改写命名空间与 import：

<<TBL_ADD>>

**迁移改写规则（逐条，禁全局替换）**：
- 命名空间：`ProperFit.Core.*`→`FateV2.Error.Core.*`；`ProperFit.ErrorN.*`→**`FateV2.ErrorN.*`**（同级，不是 `FateV2.Error.ErrorN`！）；`ProperFit.<Module>`→`FateV2.Error.<Module>`；根 `ProperFit`→`FateV2.Error`。
- import：`ProperFit.Boundary.FitBoundary`→`FateWorld.FateV2.Error.Boundary.FitBoundary`（**注意新子目录**）；`ProperFit.Basic.CoreBasics`/`OptimalFit`→ **`FateWorld.FateV2.Modeling.CoreBasics`** / `FateWorld.FateV2.Error.Basic.OptimalFit`（`Basic` 跨域到 Modeling）。
- 依赖闭包自洽：23 模块彼此依赖（`Spectrum→ScaleTheory→ProfileDetermined→FitBoundary` 等），**须整批迁入**，顺序按依赖拓扑。
- 与既有模块的 6 处**短名重复**（`Constructive` 的 4 个 `acceptsG_*`、`UniversalBoundary` 的 2 个 `univ_*`）：经核对**目标命名空间不同**（如 `FateV2.Error.Constructive` vs `FateV2.Error.AcceptsGeneral`；v3 自身已并存编译），**不产生 duplicate declaration**；注意不要同时在同处 `open` 两模块即可。实施以 `lake build` 复核为准。

**B 侧独有 50 模块（重构中一个不丢）** 明细见下表（它们已含在 §2 的 115 归类表内，此处单列便于核对）：

<<TBL_BONLY>>

---

## 3.5 跨域迁移清单（本次范围放宽：允许迁出 Error）

作者补充「没说全放 error，其他也可以放到其他地方」。据此：**本质属他域的 4 个模块迁出 Error**（迁入 `Rules/` 与 `Loop/`），其余 5 个边界模块留 Error 但落到对应子目录。**Rules / Loop / Predict 保持 flat、不新建子目录**——它们本来就是 flat；本次只在域根增/移文件，不为大改而大改（如需二级目录可后续单独做）。

**判定原则**：本质几何 → `Rules/`（FateV2 无 `Geometry` 域，FCA/几何族在 `Rules/`）；本质闭环机制 → `Loop/`；本质误差界/最优性 → 留 `Error/Bound/`；基础拟合 → `Error/Basic/`；零引用、主题游离者 → 就近 Error 子目录（可留）。

<<TBL_CROSS>>

**必须迁 / 可留可迁 判定**：
- **必须迁（本质属他域）**：`GridGeometry`、`TightCells` → `Rules/`（几何，非误差界）。
- **可留可迁（建议迁）**：`MainLoopSupportBridge` → `Loop/`（主循环桥）、`Layer1NoisyChain` → `Loop/`（重度依赖 Loop）。若求稳可留 `Error/Composition/`、`Error/Bound/`。
- **必须留 Error**：`OptimalFit` → `Error/Basic/`（v3 Basic）、`OptimalityGapTheory`/`OptimalityPattern`/`OptimalityThirdInstance` → `Error/Bound/`（本质是最优性间隙=误差界，v3 亦在 Bound/）。
- **可留可迁（建议留）**：`FinCondIndepSymm` → `Error/Composition/`（0 外部引用，最自由）。

**必须同步改的引用（含 `GroupA.lean`）**：上表「需同步改的外部引用」列即精确清单。`GroupA.lean` 是集中引用点，本批 9 个模块中有 6 个被它引用（`GridGeometry`、`TightCells`、`MainLoopSupportBridge`、`OptimalFit`、`OptimalityGapTheory`、`OptimalityPattern`），迁移时按新模块 id 逐条重写其 `import`。跨域迁出的 4 个模块**命名空间改为 `FateV2.Rules.*` / `FateV2.Loop.*`**，其引用者均 ≤2 个（已列全），若用了全限定名需一并改。

**`FateV2All` 重生成**：跨域迁移后 `FateV2All.lean` 的 import 列表须**整体重新生成**（`gen_all_imports.py` 扫描整个 `FateV2/`，含 Rules/Loop 新路径），并 `lake build FateWorld.FateV2All` 必须仍成功。

---

## 4. 重构后的目录树

```
FateV2/Error/                       (留 Error 111 → +迁入 23 = 134 模块；4 个跨域迁出见末行)
├── Basic/                     (1)    OptimalFit
├── Boundary/                  (13→23) FitBoundary, FitBoundaryN, FitBoundaryLowerBound(/Consumer),
│                                     InfoCompleteness, Decomposition, VerdictFull/General/Theory/Universal,
│                                     UnattainedInfeasible, AdjudicationKUnified, AudUnivLayer2, AudUnivLayer2b
│                                     ＋迁入 10: BoundaryStrictBoth, CarrierBridge, ConstraintMonotone,
│                                       Decidability, ProfileDetermined, ScaleTheory, ScaleTheoryImage,
│                                       Spectrum, Stability, UniversalBoundary
├── Bound/                     (28→32) ErrorBound, ErrorBoundChain(/Consumer), BridgeNW, LipschitzFromFinite,
│   │                                 LipschitzTransfer, Loss, MonoConvReal, OptimalityGapTheory/Pattern/ThirdInstance,
│   │                                 Resolution, ScoreBound, ScoreK, SteadyErrEstimate, SupportBound,
│   │                                 H3LowerBound, H5AdjudicationK, BlockLayerLowerBound, ErrorQuadruple,
│   │                                 LoopBound, LoopBoundReal, PipelineLipschitz, ContinuousEvalQ,
│   │                                 ChainBudgetBound, ChainErrorBudget, ChainErrorBudgetGrounded
│   │                                 ＋迁入 4: LipschitzTransferGap/Sup, MultiClass, ResolutionBudget
│   ├── E/                     (13)  ErrorBoundE1, E1Euler, E2, E2b, E2cFull, E2d, E2f, E3, E4, E4Full, E5, E6, E78
│   ├── FirstLayer/            (8)   FirstLayerBound, Capstone, Expectation, Expected, ExpectedFinal,
│   │                                ExpectedFinalRedundant, ExpectedGeneral, Unified
│   └── Chain/                 (5)   ChainErrorBudgetBound, PredN, PredNGen, PredNTight, TightWiring
├── Composition/              (15→21) ErrorCriterion(/ImpliesBound/Unified), ErrBandLink(/Consumer), ErrDefinitions,
│                                     ErrProfile(/FromData/N), ErrorBand, AcceptsGeneral, AttrAcceptable,
│                                     EndToEndError, ShellEscrow, FinCondIndepSymm
│                                     ＋迁入 6: BandComposition(/General/Indexed), BandMinimalHypotheses,
│                                       BandScale, BandToleranceSharp
├── Sigma/                    (11→13) SigmaFromAIC/Domain/InfoGain, SigmaEstimation, SigmaLandscape,
│                                     SigmaGammaFromData, SigmaUnified, SigmaToVerdict, AICDataPath,
│                                     EtaMaxFromData, R44SigmaAssembly
│                                     ＋迁入 2: SigmaFromSequence, SigmaNotEndpointDetermined
├── Identifiability/          (7)    Dimensions, ErrorDimUnified, SigmaDataDependence, SigmaFeasible,
│                                     SigmaProvider, NoiseIdentifiability, CfNecessity
├── Estimation/               (8)    GaussMarkovScalar, GaussMarkovScalarSymm, GaussMarkovVector,
│                                     ObsEstimationStrongG4Link, ObsEstimationWeakConsumer, ObsErrorRandom,
│                                     ObsEstSharp, EstimateErrorBound
├── Dimension/                (2)    ErrorGraph, ErrorMagnitude
└── Constructive.lean         (1)    ← 迁入（v3 根构造性实例）

合计：Error 内 111 + 迁入 23 = 134 个模块（Bound 总 32+13+8+5=58；Geometry/ 已取消）。
跨域迁出（去 Error 外）：Rules/ += GridGeometry, TightCells；Loop/ += MainLoopSupportBridge, Layer1NoisyChain（见 §3.5）。
```

> 注：`Error/` 目录下**不再保留 flat `.lean`**（终态）；迁移过程中用「旧路径转发 shim」过渡（§5），终态删除。`FateV2/Error` 不新建 `Loop/`、`Founding/`、`Geometry/`（见 §2.1、§3.5）。

---

## 5. 分阶段实施步骤与验收判据

> **总原则：先只增不改 → 再分批移动 → 每批都 build → shim 保命 → 终态删 shim。** 全程 `$env:LEAN_NUM_THREADS='1'`，`.lean` 无 BOM。

### 阶段 0：基线与预检（只读）
1. `git checkout -b refactor/error-v3-layout`（**不可逆操作唯一保险**）。
2. 记录基线：`lake build FateWorld.FateV2All`（约 9,735 jobs，成功）；`lake build FateWorld.AxiomGateAll` 成功。
3. 用 `blast.py` 固化「外部引用清单」（162 条外部 + 142 条内部 importer），落盘 `blast.json`。
- **验收**：两 build 成功日志；`git status` 干净。

### 阶段 1：只增不改（建子目录 + 迁入 23 模块）
4. 用 `migrate_map.py`（新建）产出「23 模块 → 目标子目录/命名空间/import 改写」逐条映射；按 v3 风格补 4 段 docstring。
5. 新建 9 个子目录，把 23 个 v3 模块落到对应子目录（`Bound/ Boundary/ Composition/ Sigma/` + 根 `Constructive.lean`），改写命名空间与 import（§3 规则），去 BOM。
6. 在 `FateV2All.lean` 追加 23 条新 import（新路径）。
- **验收**：逐模块 `lake build FateWorld.FateV2.Error.<Sub>.<Name>` 成功；注释剔除后 `sorry/admit/axiom` = 0；`AxiomGateAll` 不越界。**此阶段不动任何既有 115 模块，风险最低。**

### 阶段 2：分批移动既有 115 模块（4 批，每批 shim 保命）
7. **shim 技法**：移动 `Error/X.lean` → `Error/<Sub>/X.lean` 后，**在原位置保留一行转发** `Error/X.lean := import FateWorld.FateV2.Error.<Sub>.X`，使所有指向旧路径的 import（内部+外部）**暂时继续有效**；同步改该批文件的**内部** Error import 到新路径。
8. 分批：**批 1** Bound 族（含 E/FirstLayer/Chain）；**批 2** Boundary；**批 3** Composition+Sigma；**批 4** 其余（Basic/Estimation/Identifiability/Dimension）；**批 5 跨域**（`GridGeometry`/`TightCells`→`Rules/`，`MainLoopSupportBridge`/`Layer1NoisyChain`→`Loop/`，命名空间改 `FateV2.Rules.*`/`FateV2.Loop.*`，并按 §3.5 表改其 ≤2 个引用者）。
- **验收（每批）**：`lake build FateWorld.FateV2All` 成功（jobs 数变化符合预期）；`AxiomGateAll` 成功、无越界；零 sorry；定理总数 = 基线 + 23 新增（≥1,521，实际约 1,843 毛/1,837 去重）。

### 阶段 3：改外部 162 条 import（脚本化）
9. 用 `rewrite_imports.py`（新建）把 73 个外部引用文件里的 `FateWorld.FateV2.Error.X` 改到新路径（依据映射表；`GroupA.lean` 65 条、Integration 42、Loop 36、Predict 12、Demo 3、Modeling 2、Core 1、GroupD 1；**含 §3.5 跨域模块在 `GroupA.lean`/`Integration/*`/`Loop/*`/`Predict/*` 的引用**）。
- **验收**：`lake build FateWorld.FateV2All` 成功；`grep` 确认无残留旧路径（除 shim 自身）。

### 阶段 4：删除 shim + 重生成 FateV2All 导入列表
10. 删除全部旧 flat shim；用 `gen_all_imports.py`（新建）扫描 `FateV2/` 重新生成 `FateV2All.lean` 的 import 列表（子目录新路径）。
- **验收**：`lake build FateWorld.FateV2All` **成功**，jobs ≥ 9,735 + 新增；`lake build FateWorld.AxiomGateAll` **成功且无越界**（仅 `propext/Classical.choice/Quot.sound`）；全库零 `sorry`；无 BOM。

### 阶段 5：登记与回滚演练
11. 在 `_inventory/收容层迁移登记.md` 记录 115 模块新路径 + 23 迁入来源；演练回滚（git revert 该分支）后 `FateV2All` 仍成功。
- **验收**：`git diff` 仅含预期改动；回滚后构建成功。

### 需要的脚本
`migrate_map.py`（23 模块映射）、`shim_move.py`（移动+生成转发 shim+改内部 import）、`rewrite_imports.py`（外部 import 重写，含跨域引用者）、`gen_all_imports.py`（重生成 FateV2All，覆盖全 `FateV2/`）、`verify.ps1`（串联两 build + sorry/axiom/BOM 扫描）。现有 `blast.py`/`classify2.py`/`gen_cross.py` 提供映射与影响面。

### 不可逆操作预警
- **移动/删除 `.lean`**：`git` 未提交前不要移动；shim 是回滚保险。
- **`lake clean`**：触发全量重编（9,735+ jobs），非必要不执行。
- **改名命名空间**：本方案**不改**既有 115 模块的命名空间（只改路径），避免 162 条全限定引用崩坏；若后续要按子目录改 ns，须单独作为阶段 6 并全量 alias。
- **删除 `Legacy/`**：禁止，直到迁移登记归档。

---

## 6. 风险与不可逆操作

| 风险 | 等级 | 说明 | 缓解 |
|---|---|---|---|
| 移动文件后 import 断裂 | 高（若不 shim/不全量改） | 142 内部 + 162 外部边 | shim 过渡 + 分批 + 脚本改 + 每批 build |
| 外部引用遗漏（Integration/Loop/Predict） | 高 | 80/115 被外部引用，`GroupA.lean` 一处 65 条 | `blast.py` 清单驱动、脚本全量替换、build 兜底 |
| 跨域迁出 4 模块（→Rules/Loop） | 中 | 改域与命名空间，`GroupA.lean` 涉 6 处、另有 Integration/Predict 引用 | §3.5 精确清单 + 脚本改写 + build 兜底；命名空间改 `FateV2.Rules.*`/`FateV2.Loop.*` |
| 命名空间误改 | 高 | 若按目录改 ns 会崩 162 全限定名 | **不改既有 ns**（本方案） |
| `Bound/` 过载 55 文件 | 中 | 可读性 | 族内二级 `E/ FirstLayer/ Chain/` |
| 迁入 23 模块依赖解析 | 中 | `Basic`→`Modeling` 跨域、`ErrorN` 同级陷阱 | 逐条映射表、禁全局替换 |
| 6 处短名重复 | 低 | 目标 ns 不同，非 duplicate declaration | 保证不同 ns、不同时 open；build 复核 |
| `= True` 语义空洞 | 中（既有债） | `VerdictUniversal` 有 4 个 `Stub3_le_*_true : … = True`（A、B 两侧相同，非本次引入） | 登记为已知债，本次不新增不处理 |
| 构建耗时/资源 | 中 | FateV2All 9,735+ jobs，分 4 批各跑一次 | 单线程、批间增量 |
| 带 BOM / 编码 | 低 | 会致构建异常 | 落地统一 UTF-8 无 BOM |

**铁律（写入方案）**：零 `sorry`/`admit`/自定义 `axiom`；语义空洞（`: True :=`、`∧ True`、`True → True`）不得新增进定理列表；全库仅 `propext`/`Classical.choice`/`Quot.sound`（`AxiomGateAll` 强制）；`lake build FateWorld.FateV2All`（≈9,735 jobs）必须成功；`FateV2/` 与 `Legacy/` 未隔离（154 处跨层重名），**总入口 `FateWorld.lean` 不可构建属已知，不修**；`.lean` 无 BOM，`LEAN_NUM_THREADS=1`。

### 未核实 / 保留项（如实标注）
1. **`FateV2All` 精确 jobs 数**：采信需求方「约 9,735 / 成功」，本次**未重跑全量构建**（避免与并行任务争用）。
2. **v3 全量 `lake build ProperFit` 退出码**：`.lake/build/lib/lean/` 下有覆盖 113/113 模块的 `.olean`（含 23 目标模块 23/23），**但该目录名 `lean` 与 lakefile 的 `roots=["ProperFit"]` 不一致，疑为旧布局**；故仅据此不能断定当前配置必过。**实施前须在 v3 目录干净跑一次 `lake build ProperFit` 取 exit 0。**
3. **归类属判断项**：50 个 B 独有无 v3 对照，其子目录为**内容族判断**（§2.4 列了与 lead 初稿的 7 处差异，可覆盖）。
4. **B 独有模块证明质量**：已核验定理数/行数/import，未逐条评审；`FirstLayerExpectedFinalRedundant`（3 定理）等疑为冗余变体，建议后续单独审计。
5. **v3 的 `InfoTheory/`、`Physics/` 不存在**（已核验）；v3 实为 11 子目录 + 根 `Constructive.lean`。

---

## 附录：可复现脚本与产物（`_inventory/v3_analysis/`）

| 脚本 | 作用 | 产物 |
|---|---|---|
| `scan.py` | 全量扫描模块/定理/行数/ns/import，注释剔除后统计 sorry/axiom/`:True` | `raw_decls.json`、`module_compare.csv`、`thm_diff.csv` |
| `sigdiff.py` | 90 同名模块逐条签名（陈述）比对 | `sig_mismatch.csv` |
| `threeway.py` | Legacy 祖先/A/B 三方声明分类 | `threeway_detail.csv` |
| `blast.py` | 反向依赖：谁 import 每个 Error 模块、跨域分布 | `blast.json` |
| `classify2.py` | 115 模块 → v3 子目录最终归类（v3 实际 + 族规则 + 差异注记） | `final_classify.json`、`ref_table_classify.md`、`ref_table_dirs.md` |
| `gen_refactor.py` | 生成迁入落点表 | `table_add.md` |
| `gen_tables.py` | 生成 113 对应表 / B 独有 50 表 / A 独有 23 表 | `table_modules.md`、`table_bonly.md`、`table_aonly.md` |
| `final_stats.py` | 各口径行数/定理汇总 | 终端 |
| `scope.py` / `importgraph.py` | 重写量 / 合并风险 | 终端 |

复现：`cd Fate-world-prediction; python _inventory/v3_analysis/classify2.py; python _inventory/v3_analysis/gen_refactor.py; python _inventory/v3_analysis/blast.py; python _inventory/v3_analysis/final_stats.py`
