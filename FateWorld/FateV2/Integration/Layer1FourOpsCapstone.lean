import FateWorld.FateV2.Error.Layer1NoisyChain
import FateWorld.FateV2.Rules.WiringFourOperators

/-!
# Integration · Error/Rules · 噪声的「复用不累积 / 新样本累积」，四算子的联合可用性

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.Layer1NoisyChain` | 20 | 噪声在链上的累积行为 |
| `Rules.WiringFourOperators` | 19 | 四算子的联合相容性与其反例 |

## 消费的定理

`Error.Layer1NoisyChain`（namespace `FateV2.Error.Layer1NoisyChain`）：
- `noiseDrift_eq_two_sigmaEst`  `noiseDrift = 2 · sigmaEst`（`rfl`）
- `noiseDrift_zero`  `n = 0` 时漂移为零（分母退化）
- `noise_reuse_nonaccumulation`  **复用观测 ⟹ 不累积**
- `est_abs_integral_le_sigmaEst`  `est` 的 `L¹` 幅度上界

`Rules.WiringFourOperators`（namespace `FateV2.Rules.AlphaInstance` 等）：
- `four_operators_joint_compatibility`  四算子**联合相容**
- `four_operators_common_fixed_point`  四算子有**共同不动点**
- `gammaTop_breaks_joint_compatibility`  任意 `γ` **不**联合相容（反例）

## 组合的实质

### 主题 A：噪声的两种行为必须分开陈述

`noise_reuse_nonaccumulation`：若观测**恒定**（`fun _ => ϑ`），
则 `limsup ‖A (noisyIter …) - ϑ‖ ≤ 0`（**不累积**）。

源文件另有 `noise_fresh_accumulation`：若观测**每步都是新的**
（每步漂移 `≤ d`），则噪声**累积**到 `d/(1-r)`。

**为什么这两条必须并置 —— 这是本模块最重要的对照**：
  同一个迭代公式（`noisyIter`），
  在「复用旧观测」与「每步新观测」两种情形下行为**相反**：
  - 复用：`limsup = 0`（噪声收敛到零）；
  - 新样本：累积到 `d/(1-r)`（有非零稳态）。

  **只看到任一条都会得出错误的一般结论**：
  - 只看「复用不累积」⟹ 以为噪声总会消失；
  - 只看「新样本累积」⟹ 以为噪声必然积累。

  **正确陈述是：噪声行为取决于观测的"新鲜度"**，而不是迭代本身。

**`noiseDrift_eq_two_sigmaEst` 与 `noiseDrift_zero` 是技术细节**：
前者是定义式（`rfl`），后者说明 `n = 0` 时漂移为零 ——
因为 `sigmaEst P 0 = √(varOf P / 0) = 0`（**分母退化**）。

**`n = 0` 的退化点值得单列**：它是「除以零」被定义为零的边界，
若下游在 `n = 0` 处用 `n > 0` 的性质会出错。

### 主题 B：联合相容性需**特定** `γ`，任意 `γ` 不行

`four_operators_joint_compatibility`：
在**标准泛化** `gammaK` 下，四算子满足联合相容式
`α(γ(υ(α(γ(υ B))))) = υ B`。

`four_operators_common_fixed_point`：四算子有**共同不动点**
（`IsClosedAttr` 对 `υ B`、`α B`、`combClosure` 都成立）。

`gammaTop_breaks_joint_compatibility` 是**反例**：
存在 `B`（取 `∅`）使 `α (γTop B) ≠ α B`。

**为什么反例是必需的 —— 这是本模块的核心**：
  前两条定理带前件「`γ` 是**标准泛化** `gammaK`」。
  若把这个前件去掉（声称**任意** `GenOp` 与 `α`、`υ` 相容），
  命题为**假** —— 源文件明确登记了这一点。

  **反例把「前件不可省」变成可验证的事实**：
  取 `γTop`（把一切映到 `univ`）；
  `α (γTop ∅) = closureOp univ = univ`，而 `α ∅ = closureOp ∅ = ∅`。
  `univ ≠ ∅`（在非空类型上），故不相等。

  **这与第 35 轮 `Decomposition` 的「凸性不保证唯一」、
  第 143 轮 `BridgeZipA` 的「`dSep` 不保证 `Split`」是同一模式**：
  **正定理（带前件）+ 反例（去前件后为假）= 前件必要性的完整证明**。

### 两个模块的共同点

**都在用「两种情形对照」刻画条件性行为**：

| 模块 | 情形一 | 情形二 |
|---|---|---|
| `Layer1NoisyChain` | 复用观测 ⟹ 不累积 | 新观测 ⟹ 累积 |
| `WiringFourOperators` | 标准 `γ` ⟹ 相容 | 任意 `γ` ⟹ 不相容 |

**两者都拒绝「一刀切」的结论** ——
噪声行为取决于观测新鲜度，
四算子相容性取决于 `γ` 的选择。

**这是本项目证明工程的一贯品质**：
不给出虚假的一般性断言，而是**精确标出条件的边界**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace Layer1FourOpsCapstone

/-! ---------------------------------------------------------------------------
  §1  噪声：复用不累积 vs 新样本累积
  --------------------------------------------------------------------------- -/

namespace NoiseNS

open FateV2.Loop
open FateV2.Modeling
open MeasureTheory ProbabilityTheory Finset
open Filter Topology
open FateV2.Error
open FateV2.Loop.ClosedLoopNoisy
open FateV2.Loop.BoundWriteBack
open FateV2.Error.Layer1NoisyChain

universe u

/-- ⭐⭐⭐ **噪声漂移的定义式，与 `n = 0` 的退化点**。

1. **定义式**：`noiseDrift P n = 2 * sigmaEst P n`（`rfl`）；
2. **退化点**：`noiseDrift P 0 = 0`
   （因为 `sigmaEst P 0 = √(varOf P / 0) = 0`，**分母退化**）。

**为什么 `n = 0` 这一点值得单列**：
  它是「除以零被定义为零」的边界。
  若下游在 `n = 0` 处套用 `n > 0` 的性质（如 `sigmaEst` 的平方公式），
  会得到**错误**结论 —— 因为在 `n = 0` 处那些公式的分母为零。

  第 1 条把 `noiseDrift` 化归为 `sigmaEst`（**唯一的量**），
  于是关于 `sigmaEst` 的所有既有结论都可用；
  第 2 条标出这个化归在 `n = 0` 处的**特殊行为**。 -/
theorem drift_definition_and_degenerate_point (P : Measure ℝ) (n : ℕ) :
    (noiseDrift P n = 2 * ChainBudgetBound.sigmaEst P n)
      ∧ (noiseDrift P 0 = 0) :=
  ⟨noiseDrift_eq_two_sigmaEst P n, noiseDrift_zero P⟩

/-- ⭐⭐⭐ **复用观测时噪声不累积（与「新样本累积」形成对照）**。

在 `Corrects A φ`、`r = |1-η| < 1` 下，
对**恒定观测** `fun _ => ϑ`：
`limsup (fun n => ‖A (noisyIter A φ η (fun _ => ϑ) n θ) - ϑ‖) atTop ≤ 0`。

**为什么这条必须与「新样本累积」并置 —— 这是本模块最重要的对照**：
  同一个迭代公式 `noisyIter`，在两种观测模式下行为**相反**：
  - **复用**（本条）：`limsup = 0` —— 噪声**收敛到零**；
  - **新样本**（源文件 `noise_fresh_accumulation`）：
    噪声**累积**到 `d/(1-r)` —— 有非零稳态。

  **只看到任一条都会得出错误的一般结论**：
  - 只看复用 ⟹ 以为噪声总会消失（过度乐观）；
  - 只看新样本 ⟹ 以为噪声必然积累（过度悲观）。

  正确陈述：**噪声行为取决于观测的"新鲜度"**，不是迭代本身的性质。

  ⚠ 前提 `hr1 : r < 1` 不可省 —— `r ≥ 1` 时迭代不收缩，
  `limsup ≤ 0` 一般不成立。 -/
theorem reuse_does_not_accumulate {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (η : ℝ) (ϑ : F) (θ : E)
    (h : BoundWriteBack.Corrects A φ) {r : ℝ} (hr : r = |1 - η|) (hr1 : r < 1) :
    limsup (fun n : ℕ => ‖A (noisyIter A φ η (fun _ => ϑ) n θ) - ϑ‖) atTop ≤ 0 :=
  noise_reuse_nonaccumulation A φ η ϑ θ h hr hr1

/-- ⭐⭐ **`est` 的 `L¹` 幅度上界（噪声的不衰减证据）**。

`∫ ω, |est (1/n) ω - ∫ y, y ∂P| ∂(π P) ≤ 2 * √(varOf P / n)`。

**为什么这条与「不衰减」相关**：
  源文件在本定理附近说明「`est` 噪声的 `L¹` 幅度**不**随迭代步衰减」。
  右端 `2√(varOf P / n)` 只依赖**样本量 `n`**，不依赖**迭代步**。

  即：**即使迭代走得更远，每次估计的噪声幅度不变** ——
  这正是「新样本累积」的来源：噪声不随时间衰减，于是会累积。

  与上一条对照：**复用观测时噪声不进入系统**（所以不累积），
  **新样本时每次都引入不衰减的噪声**（所以累积）。 -/
theorem est_noise_does_not_decay {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp (fun x : ℝ => x) 2 P) (n : ℕ) (hn : 0 < n) :
    ∫ ω, |GaussMarkovScalar.est (fun _ : Fin n => 1 / (n : ℝ)) ω - ∫ y, y ∂P|
        ∂(Measure.pi (fun _ : Fin n => P))
      ≤ 2 * Real.sqrt (GaussMarkovScalar.varOf P / n) :=
  est_abs_integral_le_sigmaEst hP n hn

end NoiseNS

/-! ---------------------------------------------------------------------------
  §2  四算子：标准 γ 相容，任意 γ 不相容
  --------------------------------------------------------------------------- -/

namespace FourOpsNS

open FateV2.Model
open FateV2.Modeling
open Set
open FateV2.Rules
open FateV2.Rules.AlphaInstance
open FateV2.Rules.AlphaInstance.Wiring
open FateV2.Rules.AlphaInstance
open FateV2.Rules.AlphaInstance.Wiring.Step

universe u v

/-- ⭐⭐⭐ **标准 `γ` 下四算子联合相容 + 共同不动点**。

1. **联合相容**：`α (γ (υ (α (γ (υ B))))) = υ B`（在 `gammaK` 下）；
2. **共同不动点**：`IsClosedAttr (υ B) ∧ IsClosedAttr (α B)
   ∧ IsClosedAttr (combClosure (υ B) B)`。

**为什么这两条都属于「正向」结论**：
  它们说明在**标准泛化**下，四算子可以协同工作：
  相容式给出「反复作用会稳定」，共同不动点给出「稳定点存在且一致」。

  ⚠ **但两条都带前件**：「`γ` 是 `gammaK`（标准泛化）」。
  这个前件**不可省** —— 见下一条。 -/
theorem four_operators_work_with_standard_gamma (B : Set K3.MFCA) :
    (alphaK (OrderDual.ofDual (gammaK (OrderDual.toDual
        (upsilonK (alphaK (OrderDual.ofDual (gammaK (OrderDual.toDual
          (upsilonK B))))))))) = upsilonK B)
      ∧ (K3.IsClosedAttr (upsilonK B) ∧ K3.IsClosedAttr (alphaK B)
          ∧ K3.IsClosedAttr (combClosure (upsilonK B) B)) :=
  ⟨four_operators_joint_compatibility B, four_operators_common_fixed_point B⟩

/-- ⭐⭐⭐ **任意 `γ` 不联合相容 —— 反例证明前件不可省（本模块核心）**。

存在 `B : Set K3.MFCA` 使
`α (γTop B) ≠ α B`（取 `B = ∅`）。

**为什么反例是必需的**：
  上一条带前件「`γ` 是标准泛化 `gammaK`」。
  若去掉这个前件（声称**任意** `GenOp` 与 `α`、`υ` 相容），命题为**假** ——
  源文件明确登记了这一点。

  **反例把「前件不可省」变成可验证的事实**：
  取 `γTop`（把一切映到 `univ`）：
  - `α (γTop ∅) = closureOp univ = univ`；
  - `α ∅ = closureOp ∅ = ∅`；
  - `univ ≠ ∅`（在非空类型上），故不相等。

  **这与第 35 轮 `Decomposition`（凸性不保证唯一）、
  第 143 轮 `BridgeZipA`（`dSep` 不保证 `Split`）是同一模式**：
  **正定理（带前件）+ 反例（去前件后为假）= 前件必要性的完整证明**。 -/
theorem arbitrary_gamma_fails :
    ∃ B : Set K3.MFCA,
      alphaK (OrderDual.ofDual (gammaTop (OrderDual.toDual B))) ≠ alphaK B :=
  gammaTop_breaks_joint_compatibility

end FourOpsNS

end Layer1FourOpsCapstone

end FateV2.Integration