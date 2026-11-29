import FateWorld.FateV2.Classical.Shell
import FateWorld.FateV2.Error.GaussMarkovVector

/-!
# Integration · Classical/Error · 外壳的格结构，与向量 Gauss–Markov 的取等判据

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Classical.Shell` | 14 | 外壳（`Shell`）的格结构与覆盖关系 |
| `Error.GaussMarkovVector` | 12 | 向量版 Gauss–Markov 下界与取等判据 |

## 消费的定理

`Classical.Shell`（namespace `FateV2.Classical.Shell`）：
- `le_antisymm`  `le` 反对称（等价于 `assumptions` 集合相同）
- `classical_covers_axioms`  `classical` 外壳**覆盖**三条经典公理
- `pure_not_covers_propext`  `pure` 外壳**不覆盖** `propext`
- `union_covers_union`  并集保持覆盖

`Error.GaussMarkovVector`（namespace `FateV2.Error.GaussMarkovVector`）：
- `gauss_markov_vector_lower_bound`  下界 `trCov/n ≤ trCovEst`
- `gauss_markov_vector_equality`  取等 ⟹ 权重全为 `1/n`
- `gauss_markov_vector_iff`  **充要**：取等 ⟺ 权重全为 `1/n`

## 组合的实质

### 主题 A：外壳的格结构 + 两个极端实例

`Shell` 上有偏序 `le`（假设集包含），且 `le_antisymm` 说明
**反对称性就等于「假设集相同」** —— 即这个偏序**没有额外结构**，
纯粹是集合包含的搬运。

**`classical_covers_axioms` 与 `pure_not_covers_propext` 是一对极端**：
- `classical` 外壳**覆盖**三条经典公理（`propext`/`choice`/`quotSound`）；
- `pure` 外壳**不覆盖** `propext`。

**为什么必须并置**：
  只给 `classical` 覆盖 ⟹ 会以为「外壳总能覆盖经典公理」；
  只给 `pure` 不覆盖 ⟹ 会以为「外壳根本不能表达经典性」。

  合起来才是精确陈述：**覆盖能力取决于外壳的假设集**，
  而 `pure` 与 `classical` 正是**两个极端**（无假设 vs 全经典假设）。

  这也正是源文件的用意「**构造性核不依赖经典**在外壳层的直接表达」：
  `pure` 的不覆盖不是缺陷，而是**设计目标**。

**`union_covers_union` 给出封闭性**：并集保持覆盖。
  三者（覆盖、不覆盖、并集封闭）合起来说明
  「覆盖」在这个格上是**单调且封闭**的性质。

### 主题 B：向量 Gauss–Markov 的完整取等刻画

`gauss_markov_vector_lower_bound` 给出下界；
`gauss_markov_vector_iff` 给出**取等的充要条件**（权重全为 `1/n`）。

**这与第 151 轮的 `ConvergenceOptimalCapstone` 是同一模式**：
那里是「`η = 1` 的速率最小 + 取等条件」，
这里是「均匀权重的方差最小 + 取等条件」。

**两个模块的共同点**：
它们都在刻画「**一个偏序关系上的最优元**」：
- `Shell`：`le` 上的格运算（并、上下界）；
- `GaussMarkov`：`≤` 上的最小值 + 取等。

**但层次不同**：
- `Shell.le` 是**离散的**（集合包含），反对称性直接等于集合相等；
- `trCovEst` 是**数值的**（实数的 `≤`），取等需要 `0 < trCov` 才能从
  「乘积相等」推到「权重相等」（否则除法失效）。

**这个对比本身有价值**：它说明「偏序上的最优」这个概念
在离散与数值两种情形下**形式相同、技术难点不同**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ShellGaussCapstone

/-! ---------------------------------------------------------------------------
  §1  外壳：反对称性、两个极端覆盖、并集封闭
  --------------------------------------------------------------------------- -/

namespace ShellNS

open FateV2.Core
open FateV2.Classical
open FateV2.Classical.Shell

/-- ⭐⭐ **外壳偏序的反对称性 = 假设集相同**。

`le_antisymm`：若 `s.le t` 且 `t.le s`，则
`∀ a, a ∈ s.assumptions ↔ a ∈ t.assumptions`。

**为什么这条揭示 `le` 的"纯粹性"**：
  反对称性**直接就是**集合外延相等 —— 说明 `Shell.le` 上
  **没有附加结构**，只是 `assumptions` 集合包含的搬运。

  这一点值得单列：若 `le` 带有额外条件，反对称性会需要更多论证；
  而这里是**恰好等价**，说明外壳的设计是"薄"的。 -/
theorem shell_antisymm_is_extensional {s t : Shell} (hst : s.le t) (hts : t.le s) :
    (∀ a, a ∈ s.assumptions ↔ a ∈ t.assumptions) :=
  le_antisymm hst hts

/-- ⭐⭐⭐ **覆盖能力的两个极端：`classical` 全覆盖，`pure` 不覆盖**。

1. **`classical` 覆盖**三条经典公理
   （`Shell.covers classical ⟨[axPropext, axChoice, axQuotSound]⟩`）；
2. **`pure` 不覆盖** `propext`（`¬ (pure : Shell).covers ⟨[axPropext]⟩`）。

**为什么必须并置 —— 这是本文件最重要的架构陈述**：
  只给第 1 条 ⟹ 会以为「外壳总能覆盖经典公理」（那 `pure` 就没意义）；
  只给第 2 条 ⟹ 会以为「外壳不能表达经典性」（那 `classical` 就没意义）。

  合起来才是精确事实：**覆盖能力取决于外壳的假设集**，
  `pure`（无假设）与 `classical`（三条经典假设）是**两个极端**。

  **源文件的用意在此**：`pure` 不覆盖经典公理**不是缺陷，是设计目标** ——
  它使「构造性核不依赖经典」这一性质在**外壳层**可被检查。 -/
theorem coverage_two_extremes :
    Shell.covers classical ⟨[axPropext, axChoice, axQuotSound]⟩
      ∧ ¬ (pure : Shell).covers ⟨[axPropext]⟩ :=
  ⟨classical_covers_axioms, pure_not_covers_propext⟩

/-- ⭐⭐⭐ **覆盖的单调性与并集封闭性（组合后仍是格上性质）**。

1. **单调**：`s.le t` 且 `s` 覆盖 `sup` ⟹ `t` 也覆盖 `sup`；
2. **并集封闭**：`s` 覆盖 `sup₁`、`t` 覆盖 `sup₂` ⟹ `s ∪ t` 覆盖 `sup₁ ∪ sup₂`。

**为什么并置**：两条合起来说明「覆盖」是 `Shell` 格上的
**单调且封闭**的性质 —— 向上走（`le`）不丢失覆盖，
合并也不丢失。

  这使「覆盖」可以被当作格上的一种**保守性质**使用：
  下游可以在更大的壳上安全复用已证的覆盖结论。 -/
theorem coverage_monotone_and_closed {s t : Shell} (hst : s.le t) (sup : Support)
    (h : s.covers sup) {sup₁ sup₂ : Support} (h₁ : s.covers sup₁) (h₂ : t.covers sup₂) :
    (t.covers sup) ∧ (s.union t).covers (sup₁.union sup₂) :=
  ⟨covers_mono hst sup h, union_covers_union h₁ h₂⟩

end ShellNS

/-! ---------------------------------------------------------------------------
  §2  向量 Gauss–Markov：下界与取等判据
  --------------------------------------------------------------------------- -/

namespace GaussNS

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
open FateV2.Error.GaussMarkovVector

/-- ⭐⭐⭐ **向量 Gauss–Markov：下界与充要取等条件**。

1. **下界**：对任意归一化权重 `∑ aᵢ = 1`，`trCov b P / n ≤ trCovEst b n a P`；
2. **充要取等**（`0 < trCov b P` 时）：
   `trCovEst b n a P = trCov b P / n ↔ ∀ i, a i = 1/n`。

**为什么必须并置 —— 这是「可达最小值」的完整陈述**：
  第 1 条只说「`trCov/n` 是下界」，**不保证可达**（可能只是下确界）。
  第 2 条给出**取等的充要条件**（均匀权重），于是下界**确实可达**。

  只引第 1 条 ⟹ 读者无法确认这个界是否是紧的；
  只引第 2 条 ⟹ 不知道它在众多估计中是最优的。

  **这与第 151 轮的「速率最小 + 取等条件」是同一模式**：
  那里是 `η = 1`，这里是均匀权重 `1/n`。

  ⚠ 第 2 条的 `hv : 0 < trCov b P` **不可省**：
  若 `trCov = 0`，等式退化为 `0 = 0`，无法从乘积相等推出权重相等
  （除法失效）。 -/
theorem gauss_markov_vector_complete {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (hP : MemLp id 2 P) (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ)
    (hsum : ∑ i, a i = 1) (hv : 0 < trCov b P) :
    (trCov b P / n ≤ trCovEst b n a P)
      ∧ (trCovEst b n a P = trCov b P / n ↔ ∀ i, a i = 1 / (n : ℝ)) :=
  ⟨gauss_markov_vector_lower_bound b hP n hn a hsum,
   gauss_markov_vector_iff b hP n hn a hsum hv⟩

/-- ⭐⭐ **取等条件的单向形式（供构造性使用）**。

若 `∀ i, a i = 1/n`，则 `trCovEst b n a P = trCov b P / n`
（即均匀权重**确实**达到下界）。

**为什么这与上一条的 iff 不重复**：
  `iff` 形式适合**判定**（已知取等，问权重）；
  单向形式适合**构造**（已知权重，要取等）。

  下游构造具体例子时需要后者，避免从 `iff` 反向应用时
  还要额外提供 `hv` 以外的假设。 -/
theorem uniform_weights_attain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (hP : MemLp id 2 P) (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ)
    (hsum : ∑ i, a i = 1) (hv : 0 < trCov b P)
    (ha : ∀ i, a i = 1 / (n : ℝ)) :
    trCovEst b n a P = trCov b P / n :=
  (gauss_markov_vector_iff b hP n hn a hsum hv).mpr ha

end GaussNS

end ShellGaussCapstone

end FateV2.Integration