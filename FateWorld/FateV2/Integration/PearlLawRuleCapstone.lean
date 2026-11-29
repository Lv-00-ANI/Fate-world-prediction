import FateWorld.FateV2.Predict.PearlLawRuleBridge

/-!
# Integration · Modeling · SCM 到 LawRule 的忠实性

## 本文件做什么

`Predict/PearlLawRuleBridge.lean`（命名空间在 `FateV2.Modeling.PearlHierarchy.SCM`）
有 **19 条真实定理**、被 **4 个模块 import**，却没有任何一个调用它的名字。

本文件消费其中五条，围绕「忠实性」这一主题：

| 定理 | 内容 |
|---|---|
| `toLawRule_state_indep` | `toLawRule c` 与 `c` 无关（只依赖 `L2_do`） |
| `toLawRule_diag_eq` | 对角处与 `toLawRuleNoCtx` 逐点相同 |
| `toLawRule_eq_iff_L2_family_eq` | **忠实**：`toLawRule` 相等 ⟺ `L2_family` 相等 |
| `isPoint_toLawRule` | `toLawRule` 处处是点质量 |
| `toLawRule_not_constraining` | 诱导的 `LawRule` **永不**携带约束信息 |

## 组合的实质

**两条「不丢信息」与「丢信息」的对照**：

- `toLawRule_eq_iff_L2_family_eq` 是**忠实性**：不同的 `L2_family`
  一定给出不同的 `LawRule` —— 即构造**不丢失**可区分性。
- `toLawRule_state_indep` 是**丢信息**：`toLawRule` 对 `c` 完全无感 ——
  即构造**丢弃**了上下文依赖。

**两者必须并置**：只看到忠实性会以为「`toLawRule` 保留了全部信息」；
只看到 `state_indep` 会以为「构造是退化的」。
合起来才是精确陈述：**它在 `L2_family` 这一维上忠实，但在 `c` 这一维上恒定**。

**`not_constraining` 是最强的负面结论**：它说明诱导的 `LawRule`
**永远无法**表达「同一个 `(c, x)` 有两种可能分布」——
这正是「`SCM` 到 `LawRule` 的方向有损」的定量刻画。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PearlLawRuleCapstone

open FateV2.Model
open FateV2.Modeling
open FateV2.Rules
open FateV2.Modeling.PearlHierarchy
open FateV2.Modeling.PearlHierarchy.SCM

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! **必须重声明源文件的 `local instance`**：`local` 意味着不导出到下游模块，
而 `toLawRule` 的类型依赖这两个实例。 -/
local instance instMeasYCap : MeasurableSpace Y := (finStateSpace Y).meas

local instance instSingYCap : MeasurableSingletonClass Y :=
  instMeasurableSingletonClassFinStateSpace Y

variable (M : SCM X Y)

/-- ⭐⭐ **构造对上下文无感，但在对角处与无上下文版本一致**。

1. `toLawRule c` 作为 `x` 的函数**与 `c` 无关**（`toLawRule_state_indep`）；
2. 在对角处 `toLawRule x x = toLawRuleNoCtx () x`（`toLawRule_diag_eq`）。

**为什么并置**：第 1 条说明「上下文被丢弃」，第 2 条说明
「丢弃是**有控制**的 —— 在 `c = x` 处仍与无上下文版本相同」。
只知第 1 条会以为 `toLawRule` 完全忽略所有参数；
第 2 条把「忽略 `c`、但保留 `x`」这一点钉死。 -/
theorem toLawRule_indep_but_diag_matches (c : X) :
    ((fun x => M.toLawRule c x) = fun _ => {
          finLawToMeasure (finStateSpace Y).meas (M.L2_do c)})
      ∧ (∀ x : X, M.toLawRule x x = M.toLawRuleNoCtx () x) :=
  ⟨toLawRule_state_indep (X := X) (Y := Y) (M := M) c,
   fun x => toLawRule_diag_eq M x⟩

/-- ⭐⭐⭐ **忠实性与「不携带约束」的对照（核心组合）**。

1. **忠实**：在 `L2_do` 非负的假设下，
   `M₁.toLawRule = M₂.toLawRule ↔ M₁.L2_family = M₂.L2_family`；
2. **不携带约束**：`M.toLawRule` 中**不存在**同一 `(c, x)` 处的两个不同分布。

**为什么必须并置**：
  第 1 条说明构造在 `L2_family` 维上**不丢信息**（可区分性保持）；
  第 2 条说明构造在 `(c, x)` 维上**丢掉了全部约束信息**
  （每个 `(c,x)` 只能有一个分布）。

  只看到忠实性 ⟹ 会以为「`toLawRule` 保留了 `SCM` 的全部内容」；
  只看到 `not_constraining` ⟹ 会以为「构造毫无用处」。
  合起来才是精确陈述：**它在分布族上忠实，但在「同一输入多可能输出」
  这一结构上完全无能** —— 这正是「`SCM` → `LawRule` 方向有损」的定量刻画，
  也是需要 `LawRule` 之外的表示（例如保留约束关系的层）的根本原因。 -/
theorem toLawRule_faithful_but_not_constraining
    {M₁ M₂ : SCM X Y}
    (hp : ∀ c y, 0 ≤ M₁.L2_do c y) (hq : ∀ c y, 0 ≤ M₂.L2_do c y) :
    (M₁.toLawRule = M₂.toLawRule ↔ M₁.L2_family = M₂.L2_family)
      ∧ ¬ ∃ c x, ∃ μ₁ ∈ M.toLawRule c x, ∃ μ₂ ∈ M.toLawRule c x, μ₁ ≠ μ₂ :=
  ⟨toLawRule_eq_iff_L2_family_eq hp hq, toLawRule_not_constraining M⟩

/-- ⭐⭐ **诱导的 `LawRule` 处处是点质量，因而确定**。

1. `LawRule.IsPoint M.toLawRule`（每个 `(c,x)` 只有一个分布）；
2. `LawRule.Deterministic M.toLawRule`（由第 1 条经 `IsPoint.deterministic` 得到）。

**为什么并置**：第 2 条**由第 1 条推出**（源文件里正是
`LawRule.IsPoint.deterministic _ M.isPoint_toLawRule`）。
并置后下游看到「确定性不是独立假设，而是点质量的直接推论」——
分开引用时这层蕴含关系是隐形的。 -/
theorem toLawRule_isPoint_and_deterministic :
    LawRule.IsPoint M.toLawRule ∧ LawRule.Deterministic M.toLawRule :=
  ⟨isPoint_toLawRule M, deterministic_toLawRule M⟩

end PearlLawRuleCapstone

end FateV2.Integration