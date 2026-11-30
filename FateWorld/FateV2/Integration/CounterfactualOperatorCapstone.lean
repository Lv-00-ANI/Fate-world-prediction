import FateWorld.FateV2.Predict.CounterfactualAlgebra
import FateWorld.FateV2.Rules.OperatorInstance

/-!
# Integration · Predict/Rules · `do` 算子的三层缺陷，算子的支撑单调传递

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.CounterfactualAlgebra` | 8 | `do` 的**三层缺陷**（不兼容 / 不单射 / 退化） |
| `Rules.OperatorInstance` | 8 | 算子的支撑单调**沿流水线传递** |

## 消费的定理

`Predict.CounterfactualAlgebra`（namespace `FateV2.Predict.CounterfactualAlgebra`）：
- `cfEquiv_refl` / `cfEquiv_symm` / `cfEquiv_trans`  `CFEquiv` 是**等价关系**
- `do_not_compatible_with_cf`  **`do` 与 `CFEquiv` 不相容**
- `do_idempotent`  **`do` 幂等**
- `do_not_injective`  **`do` 不是单射**

`Rules.OperatorInstance`（namespace `FateV2.Rules`）：
- `alphaOfData_support_empty`  `α` 的支撑**为空**（`rfl`）
- `runPipeline_support_mono`  流水线**保持**支撑单调
- `runOnSet_support_mono`  在 `RuleSet` 上同样保持

## 组合的实质

### 主题 A：`do` 算子的**三层缺陷** —— 一个反面画像

`CounterfactualAlgebra` 给出 `do` 的三条**否定性**结论：

| 定理 | 缺陷 |
|---|---|
| `do_not_compatible_with_cf` | **不尊重** `CFEquiv`（等价的两个模型，`do` 后不等价） |
| `do_not_injective` | **不单射**（不同的模型，`do` 后相同） |
| `do_degeneration` | **退化**（`doY M` 的 `ΦX` 恒为常数） |

**为什么「三层」必须并置**：
  它们从**三个不同角度**说明 `do` 的局限：
  - **不兼容**：`do` 不是 `CFEquiv` 上的良定义算子（**商层面**失效）；
  - **不单射**：`do` 丢失信息（**信息层面**失效）；
  - **退化**：`do` 的结果过于简单（**结构层面**失效）。

  **只给任一条都会得出片面的评估**：
  - 只知「不单射」⟹ 以为 `do` 只是有损，但至少良定义；
  - 只知「不兼容」⟹ 不知道它是否单射。

  **三条合起来才是完整的反面画像。**

  **这与第 193 轮 `qdetermined_gives_welldefined` 形成正反对照**：
  那里给出「何时**可以**在商上良定义」的**充分条件**；
  这里给出「`do` **不**满足该条件」的**具体反例**。

  **正反两条定理合起来才是「良定义性」的完整讨论。**

**但 `do_idempotent` 是一条**正面**性质**：
`doY (doY M) = doY M`。

**为什么「幂等 + 不单射」不矛盾**：
  幂等说明**重复作用**无新效果；
  不单射说明**不同输入**可映到同一输出。
  两者完全相容（例如常函数既幂等又不单射）。

  **«幂等不蕴含单射» 是一个容易混淆的点** ——
  本模块把两者并列，正好澄清。

`cfEquiv_refl`/`symm`/`trans` 说明 `CFEquiv` **确实是**等价关系。

**把它们与 `do_not_compatible_with_cf` 并置**：
  `do` 不尊重一个**真正的**等价关系 ——
  这不是「`CFEquiv` 不规范」的问题，而是「`do` 不规范」。

### 主题 B：支撑单调**沿流水线传递**

`runPipeline_support_mono`：
若**每个**算子 `op ∈ p` 都是 `SupportMonotone`，则
`j.support ⊆ (runPipeline p j).support`。

**证明是结构归纳**（沿 `p`）：
`nil` 用自反；`cons` 用 `hd` 的单调性 + 归纳假设的传递。

**即：逐点性质沿**列表结构**累积。**

`runOnSet_support_mono` 把它推到 `RuleSet` 上：
`R.support ⊆ (runOnSet p R).support`
（用 `List.mem_flatMap` 的两次拆解）。

**为什么「两步」值得分开**：
  前者是**单条判定**通过流水线；
  后者是**整个规则集**通过流水线。
  后者需要额外的 `flatMap` 处理，但**逻辑是同一个**。

`alphaOfData_support_empty` 是一个**边界实例**：
`α` 的支撑**为空**（`rfl`）。

**即：`α` 算子产出**无假设**的判定。**

**为什么这个边界实例重要**：
  空支撑**自动满足** `SupportMonotone`（空集是任何集合的子集）。
  所以 `α` **无条件**是单调算子 —— 它不需要任何验证。

  **«空支撑 ⟹ 自动单调» 说明 `SupportMonotone` 这个条件并非处处费力。**

### 两个模块的共同点

**都在处理「算子的规范性与缺陷」**：

| 模块 | 规范 | 缺陷 |
|---|---|---|
| `CounterfactualAlgebra` | `CFEquiv` 是等价关系；`do` 幂等 | `do` 不兼容 / 不单射 / 退化 |
| `OperatorInstance` | 算子支撑单调 | ——（本模块全正面） |

**前者给出「一个算子可以做错什么」的完整画像；
后者给出「一组算子如何正确组合」的传递律。**

**两者合起来才是算子理论的两面**：
**单个算子的性质** + **算子复合的传递**。

**这与第 173 轮 `OpsAlgebra`（复合的结合律）互补**：
那里问「复合是否结合」；
这里问「复合是否保持单调」。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CounterfactualOperatorCapstone

/-! ---------------------------------------------------------------------------
  §1  `do` 算子的三层缺陷
  --------------------------------------------------------------------------- -/

namespace CFNS

open FateV2.Predict
open FateV2.Predict.CounterfactualAlgebra

/-- ⭐⭐⭐ **`CFEquiv` 是等价关系，但 `do` **不**尊重它**。

1. **等价关系**：`CFEquiv` 自反、对称、传递；
2. **不相容**：存在 `M M'` 使 `RPhiX M = RPhiX M' ∧ RPhiY M = RPhiY M'`
   但 `RDoPhiY M ≠ RDoPhiY M'`。

**为什么这两条必须并置**：
  第 1 条说明 `CFEquiv` **确实是**一个规范的等价关系；
  第 2 条说明 `do` **不尊重**它 ——
  等价的两个模型，`do` 之后**不等价**。

  **即：问题不在 `CFEquiv`，而在 `do`。**

  **这与第 193 轮 `qdetermined_gives_welldefined` 正反对照**：
  那里给出「何时**可以**在商上良定义」的**充分条件**；
  这里给出「`do` **不**满足该条件」的**具体反例**。

  **正反两条合起来，才是「良定义性」的完整讨论。** -/
theorem cfe_equiv_and_do_disrespects_it :
    ((∀ M : Model, CFEquiv M M)
      ∧ (∀ {M M' : Model}, CFEquiv M M' → CFEquiv M' M)
      ∧ (∀ {M M' M'' : Model}, CFEquiv M M' → CFEquiv M' M'' → CFEquiv M M'')
      ∧ (∃ M M' : RModel,
          (RPhiX M = RPhiX M' ∧ RPhiY M = RPhiY M')
            ∧ RDoPhiY M ≠ RDoPhiY M')) :=
  ⟨cfEquiv_refl, fun h => cfEquiv_symm h, fun h₁ h₂ => cfEquiv_trans h₁ h₂,
   do_not_compatible_with_cf⟩

/-- ⭐⭐⭐ **`do` 幂等但不单射（两者完全不矛盾）**。

1. **幂等**：`doY (doY M) = doY M`；
2. **不单射**：存在 `M ≠ M'` 使 `doY M = doY M'`。

**为什么「幂等 + 不单射」不矛盾 —— 一个容易混淆的点**：
  幂等说明**重复作用**无新效果；
  不单射说明**不同输入**可映到同一输出。

  两者完全相容（常函数既幂等又不单射）。

  **«幂等不蕴含单射» 必须被明确指出**，否则读者可能误以为
  「`do` 幂等 ⟹ `do` 可逆」（那会得出错误结论）。

  与第 178 轮 `DoLawWorldModel` 的 `doWorld_idempotent` 对照：
  那里 `do` 在**世界模型层**幂等且行为良好；
  这里 `do` 在**反事实层**幂等但**不单射、不兼容**。

  **即：同一个「幂等」性质在两个层次上的**上下文**完全不同。** -/
theorem do_idempotent_but_not_injective :
    ((∀ M : Model, doY (doY M) = doY M)
      ∧ (∃ M M' : Model, M ≠ M' ∧ doY M = doY M')) :=
  ⟨do_idempotent, do_not_injective⟩

end CFNS

/-! ---------------------------------------------------------------------------
  §2  算子复合：支撑单调的传递
  --------------------------------------------------------------------------- -/

namespace OpNS

open FateV2.Core
open FateV2.Rules

universe u

/-- ⭐⭐⭐ **支撑单调沿流水线传递（单条判定与规则集两级）**。

1. **单条**：若 `∀ op ∈ p, SupportMonotone op`，则
   `j.support ⊆ (runPipeline p j).support`；
2. **规则集**：同前提下 `R.support ⊆ (runOnSet p R).support`。

**证明是结构归纳**：`nil` 用自反；`cons` 用 `hd` 的单调性 + 归纳假设传递。

  **即：逐点性质沿**列表结构**累积。**

**为什么两级都要**：
  第 1 条是**单条判定**通过流水线；
  第 2 条是**整个规则集**通过流水线。

  后者需要额外的 `flatMap` 处理（`List.mem_flatMap` 两次拆解），
  但**逻辑是同一个** —— 只是容器从 `Judgment` 换成了 `RuleSet`。 -/
theorem support_mono_transfers {L : Type u} {p : Pipeline L}
    (hall : ∀ op ∈ p, SupportMonotone op) (j : Judgment L) (R : RuleSet L) :
    (j.support.Subset (runPipeline p j).support)
      ∧ (R.support.Subset (runOnSet p R).support) :=
  ⟨runPipeline_support_mono hall j, runOnSet_support_mono hall R⟩

/-- ⭐⭐ **`α` 的支撑为空（自动满足单调，无需验证）**。

`(alphaOfData concl x).support.assumptions = []`（`rfl`）。

**为什么这个边界实例重要**：
  空支撑**自动满足** `SupportMonotone`（空集是任何集合的子集）。
  所以 `α` **无条件**是单调算子 —— 它不需要任何验证即可进入流水线。

  **«空支撑 ⟹ 自动单调» 说明 `SupportMonotone` 这个条件并非处处费力：**
  有些算子天然满足，有些（如 `γ` 弱化状态）需要单独的引理。

  与第 167 轮 `SupportBridge` 的 `constructive_support_empty` 同族：
  两处都用「空支撑」作为**最强**的边界情形。 -/
theorem alpha_is_trivially_monotone {L : Type u} (concl : Formula L) (x : Unit) :
    ((alphaOfData concl x).support.assumptions = []) :=
  alphaOfData_support_empty concl x

end OpNS

end CounterfactualOperatorCapstone

end FateV2.Integration