import FateWorld.FateV2.Predict.ErrorBoundE2c
import FateWorld.FateV2.Predict.MarkovToSeparable
import FateWorld.FateV2.Predict.MassAEqCorrected
import FateWorld.FateV2.Predict.MassMultSBridge
import FateWorld.FateV2.Predict.NotLMGColliderP
import FateWorld.FateV2.Predict.TailBlockMassDcomp
import FateWorld.FateV2.Modeling.NaryBridge

/-!
# Integration · 七模块 · 对数不等式、Markov 可分离、mass 的两种分解、非 LMG 反例

## 本文件做什么

一次覆盖**七个**假接线模块（均为 **0 stub**，各 1 条真定理）：

| 源模块 | 定理 | 内容 |
|---|---|---|
| `Predict.ErrorBoundE2c` | `log_one_add_le` | `log(1+x) ≤ x` |
| `Predict.MarkovToSeparable` | `chainMarkov_double_factor` | 链 Markov **⟹** 双因子 |
| `Predict.MassAEqCorrected` | `mass_A_eq_corrected` | `mass A` 的**三项分解** |
| `Predict.MassMultSBridge` | `mass_eq_multS_of_reads` | `mass = multS · g` |
| `Predict.NotLMGColliderP` | `not_lmg_colliderP_chain` | 撞子**不是** LMG |
| `Predict.TailBlockMassDcomp` | `mass_dcomp_tail` | 尾部块的**质量分解** |
| `Modeling.NaryBridge` | `kernelValue_coordSet_mul` | 条件期望核的**可乘性** |

## 组合的实质

### 主题 A：`mass` 的两种**互补**分解

两条定理给出 `mass` 的两种分解方式，**因子数不同**：

**（i）`mass_eq_multS_of_reads` —— 单点形式**：
若 `g` 只读 `S`，则 `mass S g x = multS S x * g x`。

**即：`mass` 在「只读 `S`」的函数上**退化**为「一个系数 × 函数值」。**

  这是最强的形式：**只需计算一个系数，不必求和**。

**（ii）`mass_A_eq_corrected` —— 三项分解**：
`mass A p x
  = |α|^(|V|-|A|) * (∏_{v∈outSet A} ψ v x) * (∏_{v∈A} ψ v (extEnd A x (…)))`。

**即：三项 = 指数因子 × 块外乘积 × 块内乘积。**

**为什么两者必须并置 —— 它们适用于**不同的函数类****：
  | 定理 | 前提 | 结论形态 |
  |---|---|---|
  | 单点形式 | `g` 只读 `S` | `multS · g`（**一项**） |
  | 三项分解 | `p` **因子化** + `ReadSet` + 三条集合条件 | **三项** |

  **«只读» 比 «因子化 + 读集» 更强** —— 所以单点形式的结论也更简单。

  **«前提越强，结论越简» 是这两条的对照本质。**

**（iii）`mass_dcomp_tail` 是三项分解的**尾部变体**：
`mass S p x = (∏_{v∈outSet A} ψ v x) * (|α|^(|V|-|A|) * ∑_{wA} (if … then ∏_{v∈A} ψ v (extEnd A x wA) else 0))`。

**即：把「块内乘积」换成了「块内求和」** ——
因为此时只固定 `S`（`S ⊆ A`），`A` 内**未固定**的坐标要**求和**。

**三条合起来是 `mass` 分解的完整谱系**：
  单项（只读） → 三项（因子化） → 尾部（部分固定）。

### 主题 B：链 Markov ⟹ 双因子

`chainMarkov_double_factor`：
`ChainMarkovRelative p ⟹ ∃ ψ₁ ψ₂, ∀ x z y, p (x, z, y) = ψ₁ x z * ψ₂ z y`。

**注意变量顺序的**重排**：输入是 `p (x, z, y)`（`x:α, z:γ, y:β`），
结论是 `ψ₁ x z * ψ₂ z y` —— **`z` 是中间的分隔变量。**

**即：链结构 `x — z — y` 意味着在给定 `z` 后 `x` 与 `y` 独立，
于是联合可**双因子分解**。**

**为什么这条是「Markov ⟹ 可分离」的代表**：
  它与第 209 轮 `BridgeEquiv` 的「桥陈述 ⟺ `CondIndepFin`」**互补**：
  - 那里是**等价**（双向）；
  - 这里是**单向蕴含**（Markov ⟹ 双因子）。

  **«单向 vs 双向» 的差别在于是否有反方向的前提**（如正性）。

### 主题 C：一个**经典的初等不等式**

`log_one_add_le`：`-1 < x ⟹ log(1+x) ≤ x`。

**为什么这个不等式出现在**误差界**模块里**：
  误差估计常出现 `log(1 + ε)` 形式。
  而 `log(1+ε) ≤ ε` 说明**对数的增长不超过自变量的增长** ——
  这是把「对数型界」降为「线性型界」的标准工具。

  **«用一个初等不等式把一类界降阶» 是误差分析里最常用的手法。**

  证明只有三行（`log_le_sub_one_of_pos` + `linarith`），
  但它是**下游多处估计的基础**。

### 主题 D：一个**非** LMG 的反例

`not_lmg_colliderP_chain`：`¬ LMG colliderP chainDAG`。

**即：撞子在链图上**不满足局部 Markov 性**。**

**为什么这条与前几轮的撞子结论**配套****：
  | 轮次 | 结论 |
  |---|---|
  | 179 | 撞子满足 `Factorizes` 但 `CondMul` 失败 |
  | 206 | `sink_peel` 在 `T = {s}` 时失败 |
  | 213 | 修正后的 `colliderP` 在**图匹配**时因子化 |
  | **214** | 撞子 `¬ LMG`（局部 Markov 失败） |

  **四条合起来才是撞子的完整画像**：
  **它可以因子化（在正确的图上），但不满足局部 Markov，也不满足条件独立。**

  **«同一个例子在四个不同判据下表现不同» 是反例库的价值所在。**
  它提醒：**「因子化」不足以推出「Markov」，反之亦然。**

### 主题 E：条件期望核的**可乘性**

`kernelValue_coordSet_mul`：
`(condExpKernel … a).real (coordSet i S) * (weightedCountN p).real (fiberN a.2)
  = (weightedCountN p).real (coordSet i S ∩ fiberN a.2)`。

**即：条件期望核在坐标集上的值 × 纤维测度 = 交集的测度。**

**为什么这条是 N 元桥的**核层**支柱**：
  第 213 轮已给出「集合层」（交 = 逐点）与「计数层」（展开求和）。
  本条补上**核层**：**条件期望的「可乘性」**。

  **三层合起来才是 N 元桥的完整技术栈**：
  | 层 | 定理 |
  |---|---|
  | 集合 | `⋂ coordSet = 逐点条件`（213 轮） |
  | 计数 | `weightedCountN` 展开（213 轮） |
  | **核** | **`condExpKernel` 可乘（本轮）** |

  **«核层的可乘性» 使「条件独立」可以在核语言里表达** ——
  这是从「测度」到「核」的最后一步。

## 七个模块的共同点

**都在为上层提供**一块砖** —— 每块都小，但**各有不可替代的位置**：

| 类型 | 模块 |
|---|---|
| **初等不等式** | `ErrorBoundE2c` |
| **结构蕴含** | `MarkovToSeparable` |
| **质量分解** | `MassAEqCorrected`、`MassMultSBridge`、`TailBlockMassDcomp` |
| **反例** | `NotLMGColliderP` |
| **核层技术** | `NaryBridge` |

**«七块砖：一块不等式、一条蕴含、三种分解、一个反例、一层核» ——
这就是证明链末端的真实形态：不是宏大定理，而是精确的小件。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SevenModulesCapstone

/-! ---------------------------------------------------------------------------
  §1  初等不等式与 Markov ⟹ 可分离
  --------------------------------------------------------------------------- -/

namespace ElemNS

open FateV2.Predict
open FateV2.Predict.Stage2.ErrorBoundE2c
open FateV2.Predict.MarkovToSeparable

/-- ⭐⭐⭐ **`log(1+x) ≤ x`：把对数型界降为线性型界**。

`-1 < x ⟹ Real.log (1 + x) ≤ x`。

**为什么这个不等式出现在**误差界**模块里**：
  误差估计常出现 `log(1 + ε)` 形式。
  `log(1+ε) ≤ ε` 说明**对数的增长不超过自变量的增长** ——
  这是把「对数型界」降为「线性型界」的标准工具。

  **«用一个初等不等式把一类界降阶» 是误差分析里最常用的手法。**

  证明只有三行，但它是**下游多处估计的基础**。 -/
theorem log_bound_linearizes {x : ℝ} (hx : -1 < x) :
    (Real.log (1 + x) ≤ x) :=
  log_one_add_le hx

/-- ⭐⭐⭐ **链 Markov ⟹ 双因子分解（单向蕴含）**。

`ChainMarkovRelative p
  ⟹ ∃ ψ₁ : α → β → ℝ, ∃ ψ₂ : β → γ → ℝ, ∀ x z y, p (x, z, y) = ψ₁ x z * ψ₂ z y`。

**注意变量顺序的**重排**：输入是 `p (x, z, y)`，
结论是 `ψ₁ x z * ψ₂ z y` —— **`z` 是中间的分隔变量**。

**即：链结构 `x — z — y` 意味着给定 `z` 后 `x` 与 `y` 独立，
于是联合可**双因子分解**。**

**为什么这条是「Markov ⟹ 可分离」的代表**：
  它与第 209 轮 `BridgeEquiv` 的「桥陈述 ⟺ `CondIndepFin`」**互补**：
  - 那里是**等价**（双向）；
  - 这里是**单向蕴含**。

  **«单向 vs 双向» 的差别在于是否有反方向的前提**（如正性）。 -/
theorem markov_gives_double_factor {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β × γ → ℝ)
    (h : FateV2.Predict.MarkovBridgeReal.ChainMarkovRelative p) :
    (∃ (ψ₁ : α → β → ℝ) (ψ₂ : β → γ → ℝ),
      ∀ x z y, p (x, z, y) = ψ₁ x z * ψ₂ z y) :=
  chainMarkov_double_factor p h

end ElemNS

/-! ---------------------------------------------------------------------------
  §2  mass 分解的三种形态
  --------------------------------------------------------------------------- -/

namespace MassDecompNS

open FateV2.Modeling
open Finset
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.GraphToProbView7
open FateV2.Predict.View19
open FateV2.Predict.C8
open FateV2.Predict.C6b

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]
variable [Nonempty α]

/-- ⭐⭐⭐ **`mass` 的单点形式：只读 ⟹ `mass = multS · g`（最强简化）**。

若 `g` 只读 `S`，则 `mass S g x = multS S x * g x`。

**即：`mass` 在「只读 `S`」的函数上**退化**为「一个系数 × 函数值」。**

  这是最强的形式：**只需计算一个系数，不必求和**。

  与 §2 下一条的三项分解对照：
  **«只读» 比 «因子化 + 读集» 更强，所以结论也更简单 ——
  前提越强，结论越简。** -/
theorem mass_single_term {S : Finset V} {g : (V → α) → ℝ}
    (hg : ∀ w w', (∀ u ∈ S, w u = w' u) → g w = g w') (x : V → α) :
    (mass S g x = FateV2.Predict.TowerExactLaw.multS S x * g x) :=
  FateV2.Predict.C8.mass_eq_multS_of_reads hg x

/-- ⭐⭐⭐ **`mass A` 的三项分解（指数 × 块外 × 块内）**。

`mass A p x
  = |α|^(|V| - |A|) * (∏_{v ∈ outSet A} ψ v x)
      * (∏_{v ∈ A} ψ v (extEnd A x (…)))`。

**三项的含义**：
  - `|α|^(|V| - |A|)`：**未固定坐标的自由度**（第 212 轮 `mass_const` 同源）；
  - `∏_{v ∈ outSet A} ψ v x`：**块外**的因子（直接读 `x`）；
  - `∏_{v ∈ A} ψ v (extEnd A x …)`：**块内**的因子（经 `extEnd` 延拓）。

  **即：`mass` 把「全空间的乘积」压缩成「块外 × 块内」两段 ——
  这正是因子图「局部化」的定量形态。** -/
theorem mass_three_terms (ψ : V → (V → α) → ℝ) {R : V → Finset V} {p : (V → α) → ℝ}
    {A Z : Finset V} (hfac : ∀ w, p w = ∏ v, ψ v w)
    (hread : FateV2.Predict.View19.ReadSet ψ R)
    (hZA : Z ⊆ A) (hRA : ∀ v, R v ⊆ A)
    (hOut : ∀ v, v ∉ A → R v ⊆ Z) (x : V → α) :
    (mass A p x
      = ((Fintype.card α : ℝ) ^ (Fintype.card V - A.card))
        * (∏ v ∈ outSet A, ψ v x)
        * (∏ v ∈ A, ψ v (GraphToProbView7.extEnd A x (fun u : ↥A => x u.1)))) :=
  mass_A_eq_corrected ψ hfac hread hZA hRA hOut x

/-- ⭐⭐⭐ **尾部块的质量分解：把「块内乘积」换成「块内求和」**。

`mass S p x = (∏_{v ∈ outSet A} ψ v x)
  * (|α|^(|V| - |A|) * ∑_{wA}, (if ∀ u ∈ sub A S, wA u = x u.1 then ∏_{v∈A} ψ v (extEnd A x wA) else 0))`。

**为什么这里出现求和而三项分解里是乘积**：
  三项分解固定的是 `A`（`mass A`）；本条固定的是 `S` 而 `S ⊆ A`。
  **于是 `A` 内**未固定**的坐标（`A \ S`）必须**求和**。**

  **即：「固定得少 ⟹ 要加和的多」。**

  **三条分解合起来是 `mass` 的完整谱系**：
  | 定理 | 固定的集合 | 形态 |
  |---|---|---|
  | 单点形式 | `S`（只读） | **单项** |
  | 三项分解 | `A` | **三项（含块内乘积）** |
  | 尾部分解 | `S ⊆ A` | **含块内求和** | -/
theorem mass_tail_decomposition {A S Z : Finset V} (hSA : S ⊆ A) (hZS : Z ⊆ S)
    {ψ : V → (V → α) → ℝ} {R : V → Finset V} {p : (V → α) → ℝ}
    (hfac : ∀ w, p w = ∏ v, ψ v w)
    (hread : FateV2.Predict.View19.ReadSet ψ R)
    (hOut : ∀ v, v ∉ A → R v ⊆ Z)
    (hPA : ∀ w w', (∀ u ∈ A, w u = w' u) → (∏ v ∈ A, ψ v w) = (∏ v ∈ A, ψ v w'))
    (x : V → α) :
    (mass S p x
      = (∏ v ∈ outSet A, ψ v x) *
        (((Fintype.card α : ℝ) ^ (Fintype.card V - A.card))
          * ∑ wA : (↥A → α),
              if (∀ u ∈ sub A S hSA, wA u = x u.1)
                then ∏ v ∈ A, ψ v (extEnd A x wA) else 0)) :=
  mass_dcomp_tail hSA hZS hfac hread hOut hPA x

end MassDecompNS

/-! ---------------------------------------------------------------------------
  §3  撞子的非 LMG 反例
  --------------------------------------------------------------------------- -/

namespace NotLMGNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.BridgeA4Fixed3

/-- ⭐⭐⭐ **撞子在链图上**不满足**局部 Markov（第四块撞子画像）**。

`¬ LMG colliderP chainDAG`。

**为什么这条与前几轮的撞子结论**配套****：
| 轮次 | 结论 |
|---|---|
| 179 | 撞子满足 `Factorizes` 但 `CondMul` 失败 |
| 206 | `sink_peel` 在 `T = {s}` 时失败 |
| 213 | 修正后的 `colliderP` 在**图匹配**时因子化 |
| **214** | 撞子 `¬ LMG`（局部 Markov 失败） |

  **四条合起来才是撞子的完整画像**：
  **它可以因子化（在正确的图上），但不满足局部 Markov，也不满足条件独立。**

  **«同一个例子在四个不同判据下表现不同» 是反例库的价值所在。**
  它提醒：**「因子化」不足以推出「Markov」，反之亦然。** -/
theorem collider_is_not_lmg :
    (¬ FateV2.Predict.FactorRecursionRouteB.LMG
        (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool))
        FateV2.Predict.ThreeNodeFactorizes.chainDAG) :=
  not_lmg_colliderP_chain

end NotLMGNS

/-! ---------------------------------------------------------------------------
  §4  条件期望核的可乘性（N 元桥的核层）
  --------------------------------------------------------------------------- -/

namespace KernelNS

open MeasureTheory ProbabilityTheory
open FateV2.Modeling.GenN

/-- ⭐⭐⭐ **条件期望核的可乘性（N 元桥的**核层**支柱）**。

在 `weightedCountN p {a} ≠ 0`、`S` 可测、投影与第二分量可测下：
`(condExpKernel … a).real (coordSet i S) * (weightedCountN p).real (fiberN a.2)
  = (weightedCountN p).real (coordSet i S ∩ fiberN a.2)`。

**即：条件期望核在坐标集上的值 × 纤维测度 = 交集的测度。**

**为什么这条是 N 元桥的核层支柱**：
  第 213 轮已给出「集合层」（交 = 逐点）与「计数层」（展开求和）；
  本条补上**核层**：**条件期望的「可乘性」**。

  三层合起来才是 N 元桥的完整技术栈：
  | 层 | 定理 |
  |---|---|
  | 集合 | `⋂ coordSet = 逐点条件`（213 轮） |
  | 计数 | `weightedCountN` 展开（213 轮） |
  | **核** | **`condExpKernel` 可乘（本轮）** |

  **«核层的可乘性» 使「条件独立」可以在核语言里表达** ——
  这是从「测度」到「核」的最后一步。 -/
theorem kernel_value_multiplicative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fam : ι → Type*} [∀ i, Fintype (fam i)]
    {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace ((∀ j, fam j) × γ)] [MeasurableSingletonClass ((∀ j, fam j) × γ)]
    [StandardBorelSpace ((∀ j, fam j) × γ)]
    (p : ((∀ j, fam j) × γ) → ℝ) (i : ι) (S : Set (fam i)) [MeasurableSpace (fam i)]
    (hS : MeasurableSet S)
    (hproj : Measurable (fun w : (∀ j, fam j) × γ => w.1 i))
    (hsnd : Measurable (fun w : (∀ j, fam j) × γ => w.2))
    (a : (∀ j, fam j) × γ)
    (hμa : (weightedCountN p) {a} ≠ 0) :
    (letI : IsFiniteMeasure (weightedCountN p) := weightedCountN_isFiniteMeasure p
     (condExpKernel (Ω := (∀ j, fam j) × γ) (weightedCountN p)
        (MeasurableSpace.comap (fun w : (∀ j, fam j) × γ => w.2) inferInstance) a).real
        (coordSet i S)
      * (weightedCountN p).real (fiberN a.2)
      = (weightedCountN p).real (coordSet i S ∩ fiberN a.2)) :=
  kernelValue_coordSet_mul p i S hS hproj hsnd a hμa

end KernelNS

end SevenModulesCapstone

end FateV2.Integration
