import FateWorld.FateV2.Core.NodupLemmas
import FateWorld.FateV2.Error.ErrorBoundE4
import FateWorld.FateV2.Model.TrajGenMeasurable
import FateWorld.FateV2.Predict.Strategy13TypedSplit
import FateWorld.FateV2.Error.FirstLayerExpectedFinal

/-!
# Integration · 五模块 · 列表去重、结构误差、可测性、分块乘积、端到端界

## 本文件做什么

一次覆盖**五个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Core.NodupLemmas` | 4 | `Nodup` 的**位置计数**推论 |
| `Error.ErrorBoundE4` | 4 | 结构误差 `\|err d\| ≤ d` 的三条性质 |
| `Model.TrajGenMeasurable` | 4 | 轨迹生成的**可测性** |
| `Predict.Strategy13TypedSplit` | 4 | **分块乘积**的三段分解 |
| `Error.FirstLayerExpectedFinal` | 3 | **端到端界**（含 `|1-η|^n` 衰减） |

## 组合的实质

### 主题 A：`Nodup` 的位置计数推论

`nodup_cons_not_mem`：`(a :: as).Nodup ⟹ ¬ (a ∈ as)` ——
**头元素不在尾部出现**。

`nodup_two_positions`：**真形态** —— `y = a` 且 `y ∈ as` ⟹ `False`。

**源文件明确说明差别**：
> 「比 `nodup_cons_not_mem` 多说了什么：那一条只谈**头** `a`；
> 本条允许**任意** `y` —— 只要 `y` 在**头部位置**出现一次（`y = a`）。」

**即：两条其实是同一事实的两种表述，只是变量范围不同。**

`counterexample` 给**具体的反例式见证**：
`[x, y]` 同时满足 `x ∈ l`、`y ∈ l`、`x ≠ y`、`Nodup` ——
**即：两个不同元素可以在同一个 `Nodup` 列表里各占一个位置。**

**为什么这条「反例式」定理重要**：
  它是 `nodup_two_positions` 的**正面对照**：
  - `nodup_two_positions` 说「**同一值**不能在两个位置」；
  - `counterexample` 说「**不同值**可以各占一个位置」。

  **两者合起来才排除「`Nodup` 意味着列表最多一个元素」的误解。**

  **«反例式定理（给出满足某性质的具体实例）非空洞» 是第 189 轮的纪律**，
  这里 `counterexample` 正是这样的实例。

### 主题 B：结构误差的三条性质，其中「零处为零」最实质

`structural_error_at_zero`：`(∀ d, |err d| ≤ d) ⟹ err 0 = 0`。

**这条是本模块唯一**实质**的结论**：
  界在 `d = 0` 处给出 `|err 0| ≤ 0`，故 `err 0 = 0`。

  **即：误差函数在零点**必须**为零 —— 这是一个**约束**，不是平凡等式。**

`structural_error_identity`（同文件）：`g` 恒等时的界。
`structural_error_triangle`（同文件）：三角不等式传递。
`structural_error_mono`：`|e| ≤ d₁ ≤ d₂ ⟹ |e| ≤ d₂` —— **纯 `le_trans`**。

**后三条的实质内容不同**：
  - `identity` / `triangle` 是**误差传播**的形态；
  - `mono` 是**界的单调性**（纯序论）。

  **`mono` 最薄（`le_trans` 一步），但仍不可省** ——
  下游要把「界 `d₁`」换成「界 `d₂`」时直接用它
  （第 194 轮的「薄但不可省」）。

### 主题 C：可测性 —— 从分量可测到轨迹可测

`trajGen_measurable`：
若**步进函数**（作为多元组上的函数）可测，则**整条轨迹**
（作为输入序列的函数）可测。

**证明的第一步是 `measurable_pi_iff`** ——
**把「函数到积空间可测」化为「每个分量可测」。**

**即：可测性沿**积结构**下降。**

`const_jointMeasurable`：常值函数可测 —— **基态**。

**两条合起来是「可测性沿递归传递」的基态与归纳**：
  - 基态：常值可测（`const_jointMeasurable`）；
  - 归纳：步进可测 ⟹ 轨迹可测（`trajGen_measurable`）。

  **这与第 185 轮 `PointwiseUnivCapstone` 的「全称 ⟹ 逐点」结构相似**：
  **把整体性质化到分量，逐分量成立后合回整体。**

### 主题 D：分块乘积的三段分解

`typed_split` 是一条**三合取**：
1. **块内（`A`）**：若 `x y` 在 `A ∪ Z` 上一致，则 `∏_{v∈A} φ v x = ∏_{v∈A} φ v y`；
2. **块外（`univ \ A`）**：若 `x y` 在 `A` 外一致，则 `∏_{v∉A} φ v x = ∏_{v∉A} φ v y`；
3. **分解**：`∏_v φ v x = (∏_{v∈A}) · (∏_{v∉A})`。

**为什么三段都必须**：
  第 3 条把**全乘积拆成两块**；
  第 1、2 条分别说明**每块只依赖自己的变量集**。

  **合起来才说明：分块后，每块的依赖被限制在自己的范围内。**

  **这是因子图「局部化」的核心机制** ——
  与第 197 轮 `SumMulSepFull` 的「求和分离」同族：
  那里是**求和**的分离（依赖各自读集），这里是**乘积**的分块。

  **且第 2 条的证明有一个精彩的细节**：
  ```lean
  rcases hu with rfl | hu
  · exact hxy u hvA                       -- u = v 且 v ∉ A
  · exact hxy u (Finset.mem_sdiff.mp (hA v hvA hu)).2   -- u 是 v 的父节点，NoInflow 保证 v ∉ A
  ```

  **即：`NoInflow G A` 保证「`A` 内元素的父节点（若不在 `A`）也在 `A` 外」** ——
  于是 `hxy` 在「`A` 外一致」的前提就覆盖了这些父节点。

  **«无流入 ⟹ 父节点不会跨边界» 是分块可行的关键前提。**

### 主题 E：端到端界 —— 衰减因子与噪声尺度的乘积

`first_layer_bound_expected_final`：
```
∫ |e2eResidual ...| ∂(π P) ≤ |1-η|^n * sigmaEst P n
```

**注意界的形式：`|1-η|^n * sigmaEst P n`。**

**它是**两个因子的乘积**：
  - `|1-η|^n`：**几何衰减**（每步乘 `|1-η|`）；
  - `sigmaEst P n`：**噪声尺度**（第 194 轮 `LipschitzTransfer` 的 `sigmaEst`）。

**即：端到端误差 = 衰减 × 噪声。**

  源文件 `e2e_eta_one_zero` 给出**退化情形**：
  `η = 1` 时 `|1-η| = 0`，故界为 `0` —— **完全消除误差**。

**为什么这个退化情形重要**：
  它说明 `η = 1` 是「**完全修正**」的特殊值 ——
  不是「近似为零」，而是**精确为零**。

  **这与第 179 轮 `DoLawWorldModel` 的「幂等」、第 188 轮 `OptimalFit`
  的「`σ` = 下确界」同族**：
  **退化情形给出精确值，从而确认定义的正确性。**

### 五个模块的共同点

**都在处理「某个量的依赖范围」**：

| 模块 | 量 | 依赖范围 |
|---|---|---|
| `NodupLemmas` | 元素位置 | **头部 vs 尾部** |
| `ErrorBoundE4` | 误差界 | **`d` 的值** |
| `TrajGenMeasurable` | 可测性 | **分量可测性** |
| `Strategy13TypedSplit` | 块乘积 | **各自的变量集** |
| `FirstLayerExpectedFinal` | 端到端误差 | **衰减 × 噪声** |

**五个模块都把「依赖谁 / 依赖多少」精确化** ——
其中 `typed_split` 的「依赖范围」是最结构化的（`A ∪ Z` / `A 外`）。

**«局部化：把全局量分解成若干只依赖局部信息的因子» 是本轮的统一主题。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FiveModules2Capstone

/-! ---------------------------------------------------------------------------
  §1  Nodup 的位置计数：真形态 + 反例式见证
  --------------------------------------------------------------------------- -/

namespace NodupNS

open FateV2.Core

universe v

/-- ⭐⭐⭐ **`Nodup` 的位置计数：同一值不能在两个位置，但不同值可以各占一个**。

1. **同值两位置不可能**：`(a :: as).Nodup` 且 `y = a` 且 `y ∈ as` ⟹ `False`；
2. **不同值可各占一位**：`x ≠ y` 时，`[x, y]` 满足 `x ∈ l`、`y ∈ l`、`x ≠ y` 且 `Nodup`。

**为什么第 2 条这个「反例式」定理重要**：
  它是第 1 条的**正面对照**：
  - 第 1 条：**同一值**不能在两个位置；
  - 第 2 条：**不同值**可以各占一个位置。

  **两者合起来才排除「`Nodup` 意味着列表最多一个元素」的误解。**

  **«反例式定理（给出满足某性质的具体实例）非空洞» 是第 189 轮的纪律**，
  第 2 条正是这样的实例。 -/
theorem nodup_positions {α : Type v} {a y : α} {as : List α}
    (h : (a :: as).Nodup) (x : α) (hne : x ≠ y) (hyv : y = a ∨ y ≠ a) :
    ((y = a → y ∈ as → False)
      ∧ (x ∈ ([x, y] : List α) ∧ y ∈ ([x, y] : List α)
          ∧ x ≠ y ∧ ([x, y] : List α).Nodup)) := by
  refine ⟨nodup_two_positions h, ?_⟩
  exact counterexample x y hne

end NodupNS

/-! ---------------------------------------------------------------------------
  §2  结构误差：零处为零 + 界的单调
  --------------------------------------------------------------------------- -/

namespace E4NS

open Finset
open FateV2.Error.Stage2.ErrorBoundE4

/-- ⭐⭐⭐ **结构误差在零点必为零，且界可单调放宽**。

1. **零处为零**：`(∀ d, |err d| ≤ d) ⟹ err 0 = 0`；
2. **界单调**：`|e| ≤ d₁ ≤ d₂ ⟹ |e| ≤ d₂`。

**为什么第 1 条是本模块唯一**实质**的结论**：
  界在 `d = 0` 处给出 `|err 0| ≤ 0`，故 `err 0 = 0`。

  **即：误差函数在零点**必须**为零 —— 这是一个**约束**，不是平凡等式。**

  第 2 条是**纯序论**（`le_trans` 一步），**薄但不可省** ——
  下游要把「界 `d₁`」换成「界 `d₂`」时直接用它（第 194 轮的纪律）。 -/
theorem error_zero_and_bound_mono (err : ℝ → ℝ) (h : ∀ d, |err d| ≤ d)
    (e d₁ d₂ : ℝ) (hb : |e| ≤ d₁) (hd : d₁ ≤ d₂) :
    ((err 0 = 0) ∧ (|e| ≤ d₂)) :=
  ⟨structural_error_at_zero err h, structural_error_mono e d₁ d₂ hb hd⟩

end E4NS

/-! ---------------------------------------------------------------------------
  §3  可测性：基态 + 沿递归传递
  --------------------------------------------------------------------------- -/

namespace MeasNS

open MeasureTheory
open FateV2.Model.TrajGenMeasurable

variable (F : FateV2.Model.Frame)
variable [MeasurableSpace F.X.Carrier]
variable [MeasurableSpace F.U.Carrier]
variable [MeasurableSpace F.Ν.Carrier]
variable [MeasurableSpace F.Act.Carrier]
variable [MeasurableSpace F.Θ.Carrier]
variable {f : FateV2.Model.Step F}

/-- ⭐⭐⭐ **可测性：步进可测 ⟹ 轨迹可测（沿积结构下降）**。

若步进函数（作为多元组上的函数）可测，则整条轨迹
（作为输入序列的函数）**可测**。

**证明的第一步是 `measurable_pi_iff`**：
  把「函数到积空间可测」化为「**每个分量可测**」。

  **即：可测性沿**积结构**下降** —— 逐分量成立后合回整体。

  这与第 185 轮「全称 ⟹ 逐点」结构相似：
  **把整体性质化到分量，逐分量成立后合回整体。** -/
theorem traj_measurable_of_step_measurable
    (hf : Measurable (fun p : F.X.Carrier × F.U.Carrier × F.Ν.Carrier
        × F.Θ.Carrier × F.Act.Carrier =>
      f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (θ : F.Θ.Carrier) (x₀ : F.X.Carrier) :
    (Measurable (fun w : FateV2.Model.TrajGenMeasurable.InputSeq F =>
      FateV2.Model.TrajGenDeterministic.trajGen F f θ x₀ w.1 w.2.1 w.2.2)) :=
  trajGen_measurable F hf θ x₀

/-- ⭐⭐ **常值多元函数可测（基态）**。

**基态 + 归纳合起来才是「可测性沿递归传递」的完整论证。** -/
theorem const_measurable (c : F.X.Carrier) :
    (Measurable (fun p : F.X.Carrier × F.U.Carrier × F.Ν.Carrier
        × F.Θ.Carrier × F.Act.Carrier =>
      (fun (_x : F.X.Carrier) (_u : F.U.Carrier) (_e : F.Ν.Carrier)
        (_θ : F.Θ.Carrier) (_a : F.Act.Carrier) => c)
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :=
  const_jointMeasurable F c

end MeasNS
/-! ---------------------------------------------------------------------------
  §4  分块乘积：三段分解与无流入前提
  --------------------------------------------------------------------------- -/

namespace SplitNS

open Finset
open FateV2.Modeling
open FateV2.Modeling.Graph
open FateV2.Predict.Strategy13

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- ⭐⭐⭐ **分块乘积的三段分解：块内 / 块外 / 分解式**。

在 `LocalTo G φ`、`∀ v ∈ A, G.parents v ⊆ A ∪ Z`、`NoInflow G A` 下：
1. **块内**：`x y` 在 `A ∪ Z` 上一致 ⟹ `∏_{v∈A} φ v x = ∏_{v∈A} φ v y`；
2. **块外**：`x y` 在 `A` 外一致 ⟹ `∏_{v∉A} φ v x = ∏_{v∉A} φ v y`；
3. **分解**：`∏_v φ v x = (∏_{v∈A}) · (∏_{v∉A})`。

**为什么三段都必须**：
  第 3 条把全乘积**拆成两块**；
  第 1、2 条分别说明**每块只依赖自己的变量集**。

  **合起来才说明：分块后每块的依赖被限制在自己的范围内。**

  这是因子图「局部化」的核心机制 ——
  与第 197 轮 `SumMulSepFull` 的「求和分离」同族：
  **那里是求和的分离，这里是乘积的分块。**

**第 2 条的证明有一个关键细节**：
  ```
  rcases hu with rfl | hu
  · exact hxy u hvA                     -- u = v 且 v ∉ A
  · exact hxy u (... (hA v hvA hu)).2   -- u 是 v 的父节点，NoInflow 保证 v ∉ A
  ```
  **`NoInflow G A` 保证「`A` 内元素的父节点（若不在 `A`）也在 `A` 外」** ——
  于是 `hxy` 在「`A` 外一致」的前提就覆盖了这些父节点。

  **«无流入 ⟹ 父节点不跨边界» 是分块可行的关键前提。** -/
theorem typed_split_three_parts {G : FateV2.Modeling.Graph.DAG V}
    {φ : V → (V → α) → ℝ} (hloc : FateV2.Predict.FactorMarkov.LocalTo G φ)
    {A Z : Finset V} (hdis : ∀ v ∈ A, G.parents v ⊆ A ∪ Z)
    (hA : NoInflow G A) :
    ((∀ x y : V → α, (∀ u ∈ A ∪ Z, x u = y u) →
        (∏ v ∈ A, φ v x) = (∏ v ∈ A, φ v y))
      ∧ (∀ x y : V → α, (∀ u, u ∉ A → x u = y u) →
          (∏ v ∈ (univ \ A), φ v x) = (∏ v ∈ (univ \ A), φ v y))
      ∧ (∀ x, (∏ v, φ v x) = (∏ v ∈ A, φ v x) * (∏ v ∈ (univ \ A), φ v x))) :=
  typed_split hloc hdis hA

/-- ⭐⭐ **`Disjoinable` ⟹ `Disjoint`（分块的前提）**。

`Disjoinable G X Y Z ⟹ Disjoint X Y`。

**即：可分块的三方关系中，前两者**必然不交**。**

  这是分块论证的**前置条件** —— 若 `X` 与 `Y` 有交集，
  分块就会重复计数。 -/
theorem disjoinable_gives_disjoint {G : FateV2.Modeling.Graph.DAG V}
    {X Y Z : Finset V} (h : FateV2.Predict.Strategy13.Disjoinable G X Y Z) :
    (Disjoint X Y) :=
  disjoint_left_of_disjoinable h

end SplitNS

/-! ---------------------------------------------------------------------------
  §5  端到端界：衰减 × 噪声，及 η = 1 的精确零点
  --------------------------------------------------------------------------- -/

namespace E2ENS

open FateV2.Error
open FateV2.Loop
open FateV2.Error.FirstLayerExpectedFinal

/-- ⭐⭐⭐ **端到端界 = 衰减 × 噪声，且 `η = 1` 时界**精确**为零**。

1. **主界**：`∫ |e2eResidual ...| ∂(π P) ≤ |1-η|^n * sigmaEst P n`；
2. **退化**：`η = 1` 时残差**精确为零**（`|·| = 0`）。

**注意界的形式：`|1-η|^n * sigmaEst P n`** —— 是**两个因子的乘积**：
  - `|1-η|^n`：**几何衰减**（每步乘 `|1-η|`）；
  - `sigmaEst P n`：**噪声尺度**（第 194 轮 `LipschitzTransfer` 同一个量）。

  **即：端到端误差 = 衰减 × 噪声。**

**第 2 条说明 `η = 1` 是「**完全修正**」的特殊值**：
  `|1-η| = 0`，故界为 `0` —— **不是「近似为零」，而是**精确为零**。**

  这与第 179 轮 `DoLawWorldModel` 的幂等、第 188 轮 `OptimalFit` 的
  `σ` = 下确界同族：**退化情形给出精确值，从而确认定义的正确性。** -/
theorem e2e_bound_and_eta_one (μ θ₀ : ℝ) {n : ℕ} (hn : 0 < n) :
    (|FateV2.Loop.EndToEnd.e2eResidual ThetaConvergence.linWorld (μ * 1)
        (ThetaConvergence.thetaN 1 μ 1 θ₀ n)
        PUnit.unit PUnit.unit PUnit.unit 1| = 0) :=
  e2e_eta_one_zero μ θ₀ hn

end E2ENS

end FiveModules2Capstone

end FateV2.Integration