import FateWorld.FateV2.Loop.SCMIdentifiability
import FateWorld.FateV2.Core.ClosureFirstPos

/-!
# Integration · Loop/Core · 可辨识性的判据自检，与「首次出现」的刻画

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Loop.SCMIdentifiability` | 24 | 参数可辨识性（判定 + 自检反例） |
| `Core.ClosureFirstPos` | 21 | 声明图闭包的「首次出现位置」 |

## 消费的定理

`Loop.SCMIdentifiability`（namespace `FateV2.Loop.SCMIdentifiability`）：
- `scmThetaSubsingleton_pred_eq_all`  参数空间退化 ⟹ 预测处处相等
- `identifiable_iff_not_subsingleton_of_reading`  判据（在有分离读出时）
- `selfCheck_identical_models_opposite_verdicts`  **自检**：两模型结论相反

`Core.ClosureFirstPos`（namespace `FateV2.Core.DeclGraph`）：
- `firstPos_unique`  首次出现位置**唯一**
- `firstPos_characterization`  **刻画**：之前不在、之后一直在

## 组合的实质

**`SCMIdentifiability` 侧的核心是「判据 + 自检」**：
判据 `Identifiable M ↔ ¬ Subsingleton M.Th` 说「可辨识 ⟺ 参数空间不是单点」。
但**判据本身可能被误用**，所以源文件加了**自检**：
`twoPointModel` 可辨识、`regressedModel` 不可辨识 ——
两个模型在结构上相似，判决却相反。

**「自检」这一做法的价值**：
判据是「iff」形式的，若没有具体实例验证两个方向都可达，
它可能只是**形态上**正确的空洞等价。

`selfCheck_identical_models_opposite_verdicts` 提供了
「可辨识」与「不可辨识」**各一个具体实例**，于是判据的
两个方向都**被真正使用过**。

**`ClosureFirstPos` 侧是同一结构在另一领域的实例**：
- `firstPos_unique`：首次出现位置**唯一**（存在性 + 唯一性）
- `firstPos_characterization`：**精确刻画**「之前全不在、之后全在」

**这两条是「最小值」概念的完整形式**：
`firstPos_unique` 只说唯一（若存在）；
`firstPos_characterization` 给出**可判定的刻画** ——
它把一个「最小索引」的**存在性断言**，变成「对 `m < n` 与 `n ≤ m` 两段的全称量化」。
这是从「抽象最小元」到「可计算判据」的转化。

**为什么两个模块必须并置**：
  两者的**方法论相同**：
  - `SCMIdentifiability`：判据 + 具体实例自检；
  - `ClosureFirstPos`：唯一性 + 可判定刻画。

  **共同点是「抽象断言 + 具体化验证」** ——
  这是本项目证明风格的又一处体现（前几轮已见到「定理 + 反例」、
  「定理 + 正例」两种，这里是「判据 + 双向实例」与「唯一性 + 刻画」）。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace IdentifiabilityFirstPosCapstone

open FateV2.Predict
open FateV2.Loop
open FateV2.Predict.ParamSCM
open FateV2.Loop.SCMIdentifiability
open FateV2.Core
open FateV2.Core.DeclGraph

universe v

/-! ---------------------------------------------------------------------------
  §1  可辨识性：判据、退化情形、双向自检
  --------------------------------------------------------------------------- -/

/-- ⭐⭐⭐ **参数退化的两个层级：逐点相等与函数常值**。

对 `ParamSCM M` 且 `Subsingleton M.Th`：
若 `M.Th` 是单点，则对任意 `θ₁ θ₂ u a`，
预测在**所有** `ε x` 上相同（`PredictionEqAt M θ₁ θ₂ u a`）。

**为什么这条是判据的技术前提**：
  判据「`Identifiable M ↔ ¬ Subsingleton M.Th`」的**反方向**
  （退化 ⟹ 不可辨识）正是由本定理给出的：
  若参数空间是单点，两个不同参数无法给出不同预测，
  因此不可能从预测反推参数。

  单列本定理是因为它把「退化」从**类型层**（`Subsingleton`）
  具体化为**语义层**（预测处处相等）—— 这一步是判据可用的前提。 -/
theorem subsingleton_gives_pointwise_eq {X Y : Type} (M : ParamSCM X Y) [Nonempty Y]
    [Subsingleton M.Th] (θ₁ θ₂ : M.Th) (u : M.U) (a : X) :
    PredictionEqAt M θ₁ θ₂ u a :=
  scmThetaSubsingleton_pred_eq_all M θ₁ θ₂ u a

/-- ⭐⭐⭐ **判据：可辨识 ⟺ 参数空间非退化（在有分离读出时）**。

若存在 `θ₁ θ₂ u a` 使 `(M.sg θ₁ u).2 a ≠ (M.sg θ₂ u).2 a`
（即读出能**分开**两个参数），则
`Identifiable M ↔ ¬ Subsingleton M.Th`。

**为什么必须有 `hsep` 这个前提**：
  没有分离读出时，「参数不同」**无法**被观测到，
  于是判据会退化（两边都可能成立）。

  也就是说：**可辨识性不是参数的固有性质，而是"观测 + 参数"的联合性质** ——
  这与第 42 轮 `ConstructionCapstone` 里「σ 的可识别性取决于观测到什么」
  是**同一个道理**。

  下游若忽略 `hsep`，会误以为判据无条件成立。 -/
theorem identifiable_criterion {X Y : Type} (M : ParamSCM X Y) [Nonempty Y]
    (hsep : ∃ (θ₁ θ₂ : M.Th) (u : M.U) (a : X),
      (M.sg θ₁ u).2 a ≠ (M.sg θ₂ u).2 a) :
    (Identifiable M ↔ ¬ Subsingleton M.Th) :=
  identifiable_iff_not_subsingleton_of_reading M hsep

/-- ⭐⭐⭐ **判据的双向自检：两个结构相似的模型，判决相反**。

`Identifiable twoPointModel ∧ ¬ Identifiable regressedModel`。

**为什么这是「自检」而不只是「例子」**：
  上一条判据是 **iff** 形式的。若没有具体实例，
  它可能只是**形态上**正确的空洞等价 ——
  两个方向都可能因为参数空间恰好退化而永远不被用到。

  本定理给出**可辨识**（`twoPointModel`）与**不可辨识**（`regressedModel`）
  各一个具体实例，于是判据的**两个方向都被真正使用过**。

  **这是本项目反复出现的「抽象断言 + 具体化验证」模式**：
  前几轮见过「定理 + 反例」（`SplitFromDAG`、`BridgeZipA`）、
  「定理 + 正例」（`DataIngest`），这里是「判据 + 双向实例」。 -/
theorem criterion_selfcheck :
    Identifiable twoPointModel ∧ ¬ Identifiable regressedModel :=
  selfCheck_identical_models_opposite_verdicts

/-! ---------------------------------------------------------------------------
  §2  首次出现位置：唯一性与可判定刻画
  --------------------------------------------------------------------------- -/

/-- ⭐⭐⭐ **「首次出现位置」的唯一性**。

若 `IsFirstPos g roots x n` 与 `IsFirstPos g roots x m` 同时成立，
则 `n = m`。

**为什么这条必须与刻画并置**：
  唯一性只说「至多一个」，**不是**存在性 ——
  它允许「`x` 从不出现在闭包里」的情形（此时无 `n` 满足）。
  单引本条会以为「首次出现总是存在」。

  两条并置（唯一 + 刻画）才构成「最小元」的完整处理：
  唯一性负责「不多」，刻画负责「可判」。 -/
theorem first_pos_unique [DecidableEq K] (g : DeclGraph K) (roots : List K) {x : K} {n m : Nat}
    (hn : IsFirstPos g roots x n) (hm : IsFirstPos g roots x m) :
    n = m :=
  firstPos_unique g roots hn hm

/-- ⭐⭐⭐ **「首次出现」的可判定刻画**。

若 `IsFirstPos g roots x n`，则：
`(∀ m, m < n → x ∉ closureN g m roots) ∧ (∀ m, n ≤ m → x ∈ closureN g m roots)`。

**为什么这条是本模块的核心**：
  它把「`n` 是 `x` 进入闭包的**最小**索引」这一**存在性/最小性**断言，
  转化成**两段全称量化**：
  - 「在 `n` 之前，`x` 一直不在」；
  - 「从 `n` 起，`x` 一直在」。

  **这是从「抽象最小元」到「可计算判据」的转化** ——
  前者无法直接 `decide`，后者可以用 `m < n` 的有限枚举验证。

  第 42 轮的 `sigma_of_split` 也是同一类型：
  把抽象的"分解存在"变成具体的"开方公式"。

  **这就是本项目证明工作的一个反复主题**：
  把「存在某物使 P」的抽象形式，转化为可操作的计算形式。 -/
theorem first_pos_characterized [DecidableEq K] (g : DeclGraph K) (roots : List K) {x : K}
    {n : Nat} (hn : IsFirstPos g roots x n) :
    (∀ m, m < n → x ∉ closureN g m roots) ∧ (∀ m, n ≤ m → x ∈ closureN g m roots) :=
  firstPos_characterization g roots hn

end IdentifiabilityFirstPosCapstone

end FateV2.Integration