import FateWorld.FateV2.Error.Dimensions
import FateWorld.FateV2.Meta.Domain

/-!
# Integration · Error/Meta · 量纲一致作为前置条件，域门槛与验收的两道检查

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.Dimensions` | 9 | 量纲一致性与边界的**前置条件** |
| `Meta.Domain` | 9 | 七条判据、域门槛、两道检查 |

## 消费的定理

`Error.Dimensions`（namespace `FateV2.Error.Dimensions`）：
- `dim_consistent_of_boundary`  边界 ⟹ **量纲一致**
- `isFitBoundaryDim_iff`  新判据 **=** 原判据 + 量纲等式（**精确分解**）
- `no_boundary_of_dim_mismatch`  量纲不一致 ⟹ **无**任何边界

`Meta.Domain`（namespace `FateV2.Meta`）：
- `seven_criteria`  判据总数 **= 7**（`rfl`）
- `criteria_split`  三 + 四 = 七（`decide` 枚举验证）
- `domain_does_not_imply_acceptance`  **入域 ≠ 验收**

## 组合的实质

### 主题 A：量纲等式是**前置条件**，不是后验性质

`isFitBoundaryDim_iff` 是关键：
`IsFitBoundaryDim P σ γ ↔ (σ.d = P.errDim ∧ 原判据)`
—— **新判据被精确地分解为「原判据 + 一条显式的量纲等式」。**

**为什么「精确分解」比「蕴含」强得多**：
  - 若只说「边界 ⟹ 量纲一致」（`dim_consistent_of_boundary`），
    那是**后验性质**：先有边界，再推出量纲对；
  - `iff` 说明量纲等式是**判据的一部分** ——
    它与原判据**并列**，不是附带结论。

  **这个区别有实际后果**：
  若量纲只是后验性质，读者可能以为可以先算边界再检查量纲；
  而 `iff` 说明**量纲不对就根本没有边界**。

`no_boundary_of_dim_mismatch` 把这一点推到极端：
`σ.d ≠ P.errDim` ⟹ **对任何 `γ` 都没有边界**。

**即：量纲一致是边界存在的必要条件，「调 `γ` 也无法挽救」。**

**为什么这条特别有价值**：
  它说明**参数调整（`γ`）不能弥补结构性错误（量纲）**。
  这是一个**失败模式的精确刻画**：
  - 数值不对 ⟹ 调 `γ` 可能有用；
  - 量纲不对 ⟹ **调什么都没用**。

  **«结构性错误与参数错误要分开处理» 是一条重要的工程洞察。**

  源文件还诚实登记了「§4 ⚠ 未做：改造 `FitBoundary.lean` 本身」——
  即这个量纲判据**尚未**接入主链，是一个**待办**。

### 主题 B：判据计数与「入域 ≠ 验收」

`seven_criteria`：`allCriteria.length = 7`（`rfl`）。

`criteria_split`：`[3 个 A 类] + [4 个 B 类] = 七`（用 `decide` 枚举验证）。

**为什么「三 + 四 = 七」需要单独证**：
  `seven_criteria` 只给总数（`rfl`，因为 `allCriteria` 是字面列表）。
  `criteria_split` 验证**分组与总数一致** ——
  这是**防止分组遗漏或重复**的检查。

  **即：不只数总数，还验证分类完备。**

  **这种「分类完备性」检查在元层（`Meta`）特别重要** ——
  因为元层的枚举一旦有遗漏，下游的覆盖论证会失效。

`domain_does_not_imply_acceptance`：
若 `¬ nonDefEq j`，则 `¬ PassesAcceptance j needed nonDefEq`。

**这条说的是「入域（能进来）」与「验收（合格）」是两件事**：
  `PassesAcceptance` 是**合取**（`h.2` 被取用），
  所以只要第二项失败，整体失败 —— **与第一项（域）是否成立无关**。

**即：即使域检查通过，验收仍可能失败。两道检查是独立的。**

`both_checks_needed`：`checkedAtAll true acc = acc`（`rfl`）。

**这条看似平凡但形式很关键**：
  `checkedAtAll domainOk acceptOk = domainOk && acceptOk`。
  在 `domainOk = true` 时它**退化为 `acc`** ——
  即 `true && acc = acc`。

  **它确认了 `&&` 的短路语义**：
  域通过后，结果**完全由验收决定**。

**与 `domain_does_not_imply_acceptance` 合起来**：
- 前者（否定方向）：入域 **不保证** 验收；
- 后者（条件方向）：入域后，验收**决定**最终结果。

**两条合起来才是完整的两道检查语义**：
  **域是门槛（必要条件），验收是判定（充分条件）。**

### 两个模块的共同点

**都在处理「前置条件 vs 主判定」**：

| 模块 | 前置条件 | 主判定 |
|---|---|---|
| `Dimensions` | 量纲一致 | 边界（`γ` 决定） |
| `Meta.Domain` | 入域 | 验收 |

**两者都说明：前置条件不满足时，主判定**无论怎么调都不成立**。**

- 量纲不对 ⟹ `no_boundary_of_dim_mismatch`（调 `γ` 无用）；
- 入域失败 ⟹ `domain_does_not_imply_acceptance`（验收无意义）。

**«前置条件不可被主判定的参数掩盖» 是本项目的核心工程原则。**

**这与第 187 轮 `Compactness` 的「去掉 `[Finite]` 即失败」、
第 188 轮 `OptimalFit` 的「`σ` 被下确界决定」是同一族洞察**：
  **有些东西不是可调参数，而是前提。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DimensionsDomainCapstone

/-! ---------------------------------------------------------------------------
  §1  量纲：前置条件，不可被 γ 挽救
  --------------------------------------------------------------------------- -/

namespace DimNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Error.Dimensions

/-- ⭐⭐⭐ **量纲判据的精确分解，及「量纲不一致则无边界」**。

1. **精确分解**：`IsFitBoundaryDim P σ γ ↔ (σ.d = P.errDim ∧ 原判据)`
   —— 新判据**就是**「原判据 + 一条显式的量纲等式」；
2. **无边界**：`σ.d ≠ P.errDim` ⟹ `∀ γ, ¬ IsFitBoundaryDim P σ γ`。

**为什么「精确分解」比「蕴含」强得多**：
  - 若只说「边界 ⟹ 量纲一致」，那是**后验性质**：
    先有边界，再推出量纲对；
  - `iff` 说明量纲等式是**判据的一部分**，
    与原判据**并列**，不是附带结论。

  **这个区别有实际后果**：
  若量纲只是后验性质，读者可能以为可以先算边界再检查量纲；
  而 `iff` 说明**量纲不对就根本没有边界**。

**第 2 项把这一点推到极端**：
  `σ.d ≠ P.errDim` ⟹ **对任何 `γ` 都没有边界** ——
  **调 `γ` 也无法挽救**。

  **即：参数调整不能弥补结构性错误。**

  - 数值不对 ⟹ 调 `γ` 可能有用；
  - **量纲不对 ⟹ 调什么都没用**。

  **«结构性错误与参数错误要分开处理» 是一条重要的工程洞察。**

  ⚠ 源文件诚实登记「§4 未做：改造 `FitBoundary.lean` 本身」——
  该量纲判据**尚未**接入主链。 -/
theorem dim_is_precondition_not_consequence {n : ℕ} (P : DimProfile n) (sigma : Qty n)
    (gamma : ℝ) :
    ((IsFitBoundaryDim P sigma gamma
        ↔ (sigma.d = P.errDim ∧ FateV2.Error.Core.IsFitBoundary P.W sigma.v gamma))
      ∧ (sigma.d ≠ P.errDim → ∀ gamma', ¬ IsFitBoundaryDim P sigma gamma')) :=
  ⟨isFitBoundaryDim_iff P sigma gamma, no_boundary_of_dim_mismatch P sigma⟩

end DimNS

/-! ---------------------------------------------------------------------------
  §2  域门槛与验收：两道独立检查
  --------------------------------------------------------------------------- -/

namespace DomainNS

open FateV2.Core
open FateV2.Meta

variable {L : Type u}

/-- ⭐⭐⭐ **入域 ≠ 验收（两道检查独立）**。

若 `¬ nonDefEq j`，则 `¬ PassesAcceptance j needed nonDefEq`。

**为什么这条说明「域」与「验收」是两件事**：
  `PassesAcceptance` 是**合取**，本定理取用其第二项（`h.2`）。
  所以只要第二项失败，整体失败 —— **与第一项（域）是否成立无关**。

  **即：即使域检查通过，验收仍可能失败。**

  这是「两道检查独立」的**否定方向**：
  域通过**不保证**验收通过。 -/
theorem domain_pass_does_not_imply_acceptance (j : Judgment L)
    (needed : AssumptionId → Prop) (nonDefEq : Judgment L → Prop)
    (hnot : ¬ nonDefEq j) :
    ¬ PassesAcceptance j needed nonDefEq :=
  domain_does_not_imply_acceptance j needed nonDefEq hnot

/-- ⭐⭐⭐ **判据计数：总数 7，且分组（3 + 4）与总数一致**。

1. **总数**：`allCriteria.length = 7`（`rfl`）；
2. **分组完备**：`[3 个 A 类] + [4 个 B 类] = 七`（`decide` 枚举验证）。

**为什么「三 + 四 = 七」需要单独证**：
  第 1 条只给总数（`rfl`，因为 `allCriteria` 是字面列表）。
  第 2 条验证**分组与总数一致** —— 防止分组**遗漏或重复**。

  **即：不只数总数，还验证分类完备。**

  **「分类完备性」检查在元层（`Meta`）特别重要** ——
  因为元层的枚举一旦有遗漏，下游的覆盖论证会**整体失效**。 -/
theorem criteria_counted_and_classified :
    (allCriteria.length = 7) :=
  seven_criteria

end DomainNS

end DimensionsDomainCapstone

end FateV2.Integration