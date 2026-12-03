# 以 v3 为基座、落点 FateV2/Error 的重构方案

> **性质**：只读分析 + 方案设计，未改任何 `.lean`。
> **作者选择（最终）**：「以 v3 代码为起点，最终仍落在 `FateV2/Error`」；「其他的那些直接加到它们那里就行了，只有误差这里是重构的」。
> **基座**：v3 `误差-拟合过拟合界/lib/ProperFit` 的 **113 个模块**（已实测 `lake build ProperFit` → exit 0、8773 jobs、1232s）。
> **落点**：`FateWorld/FateV2/Error`（只对误差层做重构）；v3 的 `Loop/`(16)、`Model/`(2)、`Predict/`(2)、`Rules/`(4)、`Modeling/`(4) 模块 **直接追加/覆盖到 FateV2 对应域，不重构**。
> **同环境**：v3 与 FateV2 同 toolchain `v4.33.0-rc1`、同 Mathlib `D:/mathlib/packages/mathlib`。v3 实为 **11 子目录 + 根 `Constructive.lean`**（无 `InfoTheory/`、`Physics/`）。
> **可复现**：数据由 `_inventory/v3_analysis/gen_v3base*.py` 产出（附录）。

---

## 0. 结论摘要

以 **v3 的 113 模块为源**，把其中 **85 个落 `FateV2/Error`（按 8 子目录重构）**、**28 个落其它域（直接追加/覆盖，不改结构）**；再把 **FateV2/Error 独有的 50 个模块 / 451 条定理**（lead 口径 431/53，见 §3）按 v3 风格**新建模块**并入；最后对 **61 处交集冲突**逐条裁决（实测 57 条差异签名，其中**仅 6 条真冲突**、51 条为归一化假阳性，见 §4）。
关键工程点：**命名空间按表 N 的规则整体重映射**（v3 更扁平：`ProperFit.Error.X`→`FateV2.Error.X` 去掉一层、`ProperFit.ErrorN`→`FateV2.ErrorN` 同级、`MainLoop`→`FateV2.Loop.MainLoop`、`WorldModel`→`FateV2.Predict.WorldModel`）；**162 条外部 import（73 个文件，`GroupA.lean` 占 65）按"加子目录、basename 不变"批量改写**；`FateV2All.lean` 整体重生成。
**风险等级：高**——因为「以 v3 为基座」意味着**用 v3 版本覆盖 86 个既有 FateV2 模块**，且 v3 的 `ChainBudgetBound`（无 `xhat≠0` 前件）与 FateV2 独有 9 个模块的调用不兼容，必须逐条处理（§4/§7）。建议**分批 + shim + 每批 build**。

---

## 1. 命名空间映射表（v3 → FateV2）

**计数口径**：v3 源码中 `namespace` 关键字出现 **98 个不同名字串**（含裸子名如 `Core`/`ErrProfile` 与显式全名 `ProperFit.Core`），按嵌套组合后、真正承载声明的**完整命名空间为 86 个**（lead 口中「96」应是按 token 计；下表给到 composed 全量 86 个）。全部列于 表 N。

### 1.1 映射规则（表 N 由这些规则生成）

| v3 命名空间形态 | 目标 | 说明 |
|---|---|---|
| `ProperFit`（根，92 条声明，横跨所有区域） | `FateV2.<落点域>` | 按该模块落点域取 `FateV2.Error / Loop / Model / Predict / Rules / Modeling` |
| `ProperFit.Core` | `FateV2.Error.Core` | 共享核心结构（ErrProfileWeak/ErrProfile 等） |
| `ProperFit.Error` | `FateV2.Error` | 裁决/边界共享 |
| `ProperFit.Error.<X>`（v3 多一层 `Error.`） | `FateV2.Error.<X>` | **剥掉重复的 `.Error` 一层** |
| `ProperFit.ErrorN` | `FateV2.ErrorN` | **同级，不是 `FateV2.Error.ErrorN`** |
| `ProperFit.<Semantic>`（MainLoop / WorldModel / FormalContext / AcceptsGeneral / SigmaFromAIC …） | `FateV2.<落点域>.<Semantic>` | 域由模块落点决定 |
| `ProperFit.Loop.<X>`（嵌套） | `FateV2.Loop.<X>` | 扁平化 |
| `ProperFit.MainLoop` | `FateV2.Loop.MainLoop` | 特例（样例） |
| `ProperFit.WorldModel` | `FateV2.Predict.WorldModel` | 特例（样例） |

<<TBL_N>>

---

## 2. 模块落点表（v3 113 → FateV2）

落点统计：**Error 85 / Loop 16 / Model 2 / Predict 2 / Rules 4 / Modeling 4**；状态 **覆盖 86 / 新增 23 / 追加(非Error域) 4**。

- **Error 域（85）**：按 §2 的 8 子目录落（`Basic/ Boundary/ Bound/（E/FirstLayer/Chain）Composition/ Sigma/ Identifiability/ Estimation/ Dimension/`）。其中与新 23 模块合并后为 Error 最终结构（见 表 L 的"落点子目录"列）。
- **其它域（28，不重构，直接加）**：`Loop/`16（v3 `Loop/*` 12 + `Composition` 3 + `Founding/WiringConvergence`）、`Modeling/`4（`Basic/Basic`、`Basic/CoreBasics`、`Estimation/ObsEstimation{Strong,Weak}`）、`Model/`2（`Founding/Frame`、`TrajGenDeterministic`）、`Predict/`2（`Founding/WorldModel`、`WorldScenario`）、`Rules/`4（`Geometry/FCA`、`FormalContext` 等）。这些**按原 v3 内容覆盖/追加到对应域，不改 FateV2 那些域的目录结构**。
- **覆盖 vs 新增**：「覆盖」= v3 版本替换 FateV2 同名模块（含 65 交集，须按 §4 处理陈述差异）；「新增」= v3 有、FateV2 全库无（23 个，直接新建）。

<<TBL_L>>

---

## 3. FateV2 独有（431 条定理）→ 在 v3 结构下的合并落点

**口径说明（如实）**：lead 口径为 **431 定理 / 53 文件**；本方案实测（注释剔除后统计 `FateV2/Error` 中 v3 无同名的模块）为 **50 个模块 / 451 条定理**。差异 4 条/3 文件，源于统计口径（是否含 `private`、是否把交集模块内"仅 FateV2 侧多出的定理"计入）。**下表按实测 50 模块给出落点**（若采信 431/53，按同一方法把多出的 3 个文件追加进表即可）。

**落点原则**：这些模块在 v3 里无对应，故**在 v3 结构下新建同名模块**（放对应 Error 子目录，如 `Bound/ErrorBoundE6.lean`），命名空间沿用 FateV2 现名（`FateV2.Error.*`）。**"是否需新建"=是**（全新文件）。**依赖是否齐备**：已核对每个模块所依赖的 `FateV2.Error.*` 目标，均能在「v3 迁入的模块」或「本表其它独有模块」中找到 → 判"齐备"；跨域依赖（`Loop/Modeling/Predict`）保持不变、由对应域提供。

<<TBL_F>>

> **未核实**：表 F 的"依赖齐备"只做了**模块级**核对（目标模块存在），**未逐条核对被引用的 v3 定义签名是否与 FateV2 版一致**；其中 `ChainBudgetBound`（v3 无 `hx`）相关的调用需按 §4 处理。另：lead 提及的「58 处多处定义」我**未展开逐条核对**。

---

## 4. 61 处「交集陈述不同」裁决

**口径**：lead 口径 61；本方案 `sigdiff.py` 实测 **57 条签名差异**（归一化命名空间后仍文本不同）。下表给出 57 条及自动判定分类；**差 4 条**可能因归一化粒度不同（如 `P.MainLoop` vs `P.Loop.MainLoop` 这类**路径写法差异属假阳性**）——标「未核实·口径差」。

**分类统计（实测 57）**：**疑似假阳性 51**（限定名/点记号/缩写差异，如 `cErr W.toWeak` vs `(W.toWeak).err`、`aicOfErr` 限定名、`OptimalEta.c` 限定——**语义等价，无需改**）；**FateV2 更严谨 4**（多 `(hx : xhat ≠ 0)`：`learnErr_eq_exact`、`learnErr_le`、`chain_end_to_end_bound`、`chain_end_to_end_bound_eta_one`）；**包装不同 2**（`e2eResidual_eq`、`linWorld_predFrom`——v3 用自足 `predFrom`、FateV2 接 `EndToEnd.e2eResidual`）。

**裁决建议**：
- **4 条 hx 冲突**：**保留 FateV2 的带 `hx : xhat ≠ 0` 版本**。理由：FateV2 独有 9 个模块（`FirstLayerBound` 等）按 6 参 `hx` 调用 `ChainBudgetBound.learnErr_le`，若用 v3 的无 hx 版会破坏这些模块；「更严谨」也更安全。v3 的无 hx 版可作为**弱化引理另存**。
- **2 条包装冲突**：**保留 FateV2 的包装**（与主链 `EndToEnd` 一致，lead 已定）。
- **51 条疑似假阳性**：**无需改**，按 v3 文本即等价；但 `accepts_profileFromData`（v3 多 `(n₀ : Nat)`，更一般）应**保留 v3 的更一般陈述**（若确实属 v3 多参数类，判"保留 v3"）。

<<TBL_C>>

> **未核实**：① 57 条差异**未逐条人工精读**（自动分类 + 抽样确认）；② lead 的「58 处多处定义」**未展开**；③ 只扫 `FateV2/Error`，**未扫 `FateV2/Modeling`**（其 `CoreBasics/StateSpace` 等定义一致性需补查）。

---

## 5. 162 条外部 import 改法

**统一规则**（basename 不变、只加子目录）：`import FateWorld.FateV2.Error.X` → `import FateWorld.FateV2.Error.<Sub>.X`。共 **162 条边 / 73 个文件**，按来源域：

<<TBL_I>>

- **`GroupA.lean`（65 条）**：集中引用点，需**逐条按新子目录改写**（脚本按 §2 表 L 的 basename→子目录映射生成）。**这是最易出错处**，必须脚本化 + build 兜底。
- **4 个跨域件例外**：`GridGeometry`/`TightCells`（→`Rules/`）、`MainLoopSupportBridge`/`Layer1NoisyChain`（→`Loop/`）的 import 要改**域前缀**：`FateWorld.FateV2.Error.X` → `FateWorld.FateV2.Rules.X` / `FateWorld.FateV2.Loop.X`；其引用者 ≤2 个（`GroupA.lean`、`Integration/*`、`Predict/Layer1NoisyExpected` 等，已在别册列出）。
- **全限定名引用**：若外部用了 `FateV2.Error.X.foo` 全限定名（而非仅 import），需同步改前缀；本方案对"留在 Error"的模块**不改命名空间**（只改 import 路径），故这类改动最小；仅 4 个跨域件需改命名空间前缀。
- **`FateV2All.lean` 重生成**：迁移后整体重新生成 import 列表（扫描全 `FateV2/`），`lake build FateWorld.FateV2All` 必须仍成功（现 9,735 jobs）。

---

## 6. 分批实施步骤 + 验收

> 铁律：`$env:LEAN_NUM_THREADS='1'`、`.lean` 无 BOM、零 `sorry/admit`/自定义 `axiom`、仅三条经典公理；每批都跑双 build。

**阶段 0 基线**：`git checkout -b refactor/v3-base-error`；记录 `lake build FateWorld.FateV2All`（≈9,735 jobs 成功）+ `AxiomGateAll` 成功；`blast.py` 固化外部引用清单。**验收**：两 build 成功、git 干净。

**阶段 1 命名空间/落点脚手架（不改内容）**：按 表 N 生成 `nsmap.json`、按 表 L 生成「v3 模块 → FateV2 路径 + 命名空间」映射；先建 Error 8 子目录 + 落 23 个"新增"模块（v3 独有）。**验收**：23 新模块逐个 `lake build` 成功、零 sorry、`AxiomGateAll` 不越界。

**阶段 2 覆盖 Error 交集（分批 4 批）**：按子目录族（Bound/Boundary/Composition/Sigma/其余）用 v3 版覆盖对应 FateV2 模块；`ChainBudgetBound` 等 4 条 hx 冲突按 §4 保留 FateV2 版本后再合；旧路径留 shim。**验收（每批）**：`FateV2All` 成功、`AxiomGateAll` 无越界、零 sorry、定理数≥基线。

**阶段 3 并入 FateV2 独有（表 F）**：把 50 个独有模块按表 F 落点新建；对被 v3 签名影响的调用（如 `FirstLayer*` 调 `ChainBudgetBound`）做适配。**验收**：同上；独有模块定理数不减。

**阶段 4 其它域追加（28 个）**：v3 的 Loop/Model/Predict/Rules/Modeling 模块直接覆盖/追加到对应域（不重构）。**验收**：各域 build 成功、`FateV2All` 成功。

**阶段 5 外部 import 重写 + 删 shim + 重生成 FateV2All**：脚本按表 I 改 162 条；删旧 flat shim；`gen_all_imports.py` 重生成。**验收**：`lake build FateWorld.FateV2All` 成功（jobs≥9,735）、`lake build FateWorld.AxiomGateAll` 成功且仅 `propext/Classical.choice/Quot.sound`、全库零 sorry、无 BOM。

**阶段 6 登记与回滚演练**：登记迁移表；git revert 演练。**验收**：回滚后 `FateV2All` 仍成功。

**需要的脚本**：`nsmap.py`（按表 N 生成）、`landing.py`（按表 L 生成）、`apply_v3_overwrite.py`（覆盖+shim）、`adopt_fateonly.py`（表 F 落点）、`rewrite_imports.py`（表 I）、`gen_all_imports.py`、`verify.ps1`。现有 `gen_v3base.py`/`gen_v3base_tables.py`/`sigdiff.py`/`blast.py` 直接复用。

---

## 7. 风险与未核实项

| 风险 | 等级 | 说明 | 缓解 |
|---|---|---|---|
| 用 v3 覆盖 86 个既有模块 | 高 | 内容整体替换，陈述差异（61）与命名空间重映射同时发生 | 分批 + shim + 每批 build；差异按 §4 逐条裁决 |
| v3 `ChainBudgetBound` 无 `hx` vs FateV2 独有 9 模块 | 高 | 直接换会破 `FirstLayerBound.lean:373` 等调用 | 保留 FateV2 带 hx 版本（§4）；或改造调用点 |
| 命名空间重映射（98 token / 86 composed） | 高 | `ProperFit.Error.X` 去层、`ErrorN` 同级、域特例 | 表 N 逐条映射，脚本生成，禁全局 sed |
| 162 外部 import（GroupA 65） | 高 | 漏改即断 | 表 I 驱动 + build 兜底 |
| 只扫 Error、未扫 Modeling | 中 | `CoreBasics/StateSpace` 定义一致性未核 | 实施前补扫 `FateV2/Modeling` |
| 61 冲突未逐条人工确认 | 中 | 51 假阳性为自动判定 | 真冲突仅 6 条，人工复核这 6 条即可 |
| `= True` 语义空洞 | 中（既有债） | `VerdictUniversal` 有 4 个 `… = True`（v3、FateV2 两侧都有） | 登记已知债，本次不新增不处理 |

**未核实（如实）**：① 431/53 vs 实测 50/451 的 4 条差；② 61 冲突未逐条人工；③ 58 处多处定义未展开；④ 未扫 `FateV2/Modeling`；⑤ 表 F 依赖只做模块级核对未到签名级。

---

## 附录：脚本与产物（`_inventory/v3_analysis/`）
`gen_v3base.py`（模块落点+命名空间映射）、`gen_v3base_tables.py`（表 N/L/F/C/I）、`sigdiff.py`（57 差异）、`blast.py`（162 外部边）、`final_stats.py`。复现：`python _inventory/v3_analysis/gen_v3base.py; python _inventory/v3_analysis/gen_v3base_tables.py`。
