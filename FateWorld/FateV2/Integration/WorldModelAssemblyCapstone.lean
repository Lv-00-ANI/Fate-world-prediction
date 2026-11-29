import FateWorld.FateV2.Loop.WorldModelAssembly

/-!
# Integration · Loop · 噪声下 `η = 1` 的最优性与层偏置下限

## 本文件做什么

`Loop/WorldModelAssembly.lean` 有 **12 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

它讨论两件相关但不同的事：
**（A）噪声如何改变 `η = 1` 的最优性**，以及
**（B）层偏置如何设定稳态误差的下限**。

本文件消费其中六条：

| 主题 | 定理 | 内容 |
|---|---|---|
| 稳态 | `steadyErr_eq_div_one_sub_c` | `steadyErr η d = d / (1 - c η)`（闭式） |
| **A** | `assembly_optimal_eta_noisy` | `d > 0` 且 `η ≠ 1` ⟹ `steadyErr η d **>** steadyErr 1 d` |
| A | `assembly_steadyErr_zero_consistent` | 无噪声时稳态恒为 `0` |
| A | `assembly_eta_one_zero_vs_floor` | `η = 1`：迭代误差归零，但稳态**是 `d`** |
| **B** | `layer_bias_eq_half` | 层分离偏置恰为 `1/2` |
| B | `assembly_layer_bias_sets_steady_floor` | 偏置 `1/2` 使稳态 `limsup ≤ steadyErr η (1/2)` |

## 组合的实质

**主题 A 揭示一个「看似矛盾」的图景**：

- `assembly_optimal_eta_noisy`：**有噪声**时，`η = 1` **严格优于**其它（`>`，非 `≤`）；
- `assembly_eta_one_zero_vs_floor`：但 `η = 1` 时**迭代误差归零**，
  **稳态却等于 `d`**（噪声幅度本身）。

**这两条必须并置**：
  只引前者 ⟹ 以为「`η = 1` 让误差消失」；
  只引后者 ⟹ 以为「`η = 1` 也没好处」（稳态是 `d > 0`）。

  合起来才是精确结论：**`η = 1` 消除了误差中的"学习项"，
  但"噪声项"作为稳态下限无法消除**。这正是
  `assembly_steadyErr_zero_consistent`（无噪声时下限为 `0`）
  与有噪声情形（下限为 `d`）的对比所刻画的 ——
  **下限来自噪声，不是来自学习**。

**主题 B 是主题 A 的「升级版」**：
  主题 A 说噪声设下限；主题 B 说**层分离偏置**也设下限，
  且这个偏置是一个**具体数 `1/2`**（来自 `T35.M` 这个混淆模型）。

`assembly_layer_bias_sets_steady_floor` 把两者合起来：
偏置 `= 1/2`，且稳态 `limsup ≤ steadyErr η (1/2)` ——
即**把偏置当作噪声幅度代入稳态公式**。

**这就是「组装」的含义**：把不同来源的误差（学习项、噪声项、层分离偏置）
**逐项装进同一个界**。本文件的六条正是这个组装的各个环节。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace WorldModelAssemblyCapstone

open FateV2.Modeling
open FateV2.Predict
open FateV2.Model
open FateV2.Error
open FateV2.Loop
open Filter Topology
open scoped Topology
open FateV2.Loop.WorldModelAssembly

universe u

/-- ⭐⭐⭐ **有噪声时 `η = 1` 的最优性，与它无法消除的噪声下限**。

1. **严格最优**：`d > 0`、`η ≠ 1`、`|1-η| < 1` 时
   `steadyErr η d > steadyErr 1 d`（**严格**大于，不是 `≥`）；
2. **无噪声一致**：`steadyErr η 0 = 0`（对**所有** `η`）。

**为什么这两条必须并置 —— 这是本文件最关键的对照**：
  第 1 条说「有噪声时 `η = 1` 最好」；
  第 2 条说「完全没有噪声时，任何 `η` 都给零稳态」。

  两者合起来才说明：**`η = 1` 的优势只在"有噪声"时才显现** ——
  若 `d = 0`，`η = 1` 与其它 `η` 在稳态上**并列最优**（都是 `0`）。
  这与第 153 轮 `OptimalityChainCapstone` 的「非严格 vs 强化」是同一辩题，
  只是这一轮的对比对象是**噪声**而非 `c η`。

  ⚠ 第 1 条的严格性依赖 `hd : 0 < d`：`d = 0` 时退化为相等。 -/
theorem noisy_optimal_and_noiseless_flat {d η : ℝ} (hd : 0 < d) (hne : η ≠ 1)
    (hwin : |1 - η| < 1) :
    (ClosedLoopNoisy.steadyErr η d > ClosedLoopNoisy.steadyErr 1 d)
      ∧ (ClosedLoopNoisy.steadyErr η 0 = 0) :=
  ⟨assembly_optimal_eta_noisy hd hne hwin,
   assembly_steadyErr_zero_consistent η⟩

/-- ⭐⭐⭐ **`η = 1` 的双重面貌：迭代归零，稳态是 `d`**。

在 `Corrects A φ` 与 `n > 0` 下：
1. **迭代误差归零**：`errA A x' (iterMap A φ 1 x' n θ) = 0`；
2. **稳态是 `d`**：`steadyErr 1 d = d`。

**为什么这条与上一条合起来才是完整图景**：
  第 1 项看起来「误差完全消失」；第 2 项却说明「稳态等于噪声幅度」。

  **这不矛盾**：第 1 项说的是**学习误差**（`errA`，即参数与目标的差），
  第 2 项说的是**含噪稳态偏差**。`η = 1` 一步消除学习误差，
  但每次观测都被噪声扰动，因此稳态偏差恰好等于噪声幅度 `d`。

  只引第 1 项 ⟹ 会得出「闭环完美」（错误：忽略了噪声下限）；
  只引第 2 项 ⟹ 会得出「`η = 1` 也没好处」（错误：忽略了学习项已归零）。

  并置后读者必须**区分这两种误差**，这正是源文件把它们放在同一条
  定理里的用意。 -/
theorem eta_one_two_faces {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (φ : F →ₗ[ℝ] E) (x' : F) (θ : E)
    (h : BoundWriteBack.Corrects A φ) (d : ℝ) {n : ℕ} (hn : 0 < n) :
    (ClosedLoopNoisy.steadyErr 1 d = d)
      ∧ (BoundWriteBack.errA A x' (WiringConvergence.iterMap A φ 1 x' n θ) = 0) :=
  assembly_eta_one_zero_vs_floor A φ x' θ h d hn

/-- ⭐⭐⭐ **层分离偏置 = `1/2`，且它直接设定稳态下限**。

1. **偏置值**：`|doProb T35.M 0 1 - obsProb T35.M 0 1| = 1/2`
   —— 干预概率与观测概率在该模型上恰好差 `1/2`；
2. **设下限**：在 `|1-η| < 1` 下，带偏置 `(k/2)` 的噪声迭代，
   其稳态偏差的 `limsup` **不超过** `steadyErr η (1/2)`。

**为什么这两条必须并置**：
  第 1 条给出**偏置的数值**（`1/2`，来自具体混淆模型）；
  第 2 条把这个数值**代入稳态公式**作为噪声幅度。

  合起来才是「组装」的实质：**不同来源的误差被逐项纳入同一个界** ——
  学习项（`errA`）、噪声项（`d`）、层分离偏置（`1/2`）。

  只引第 1 条知道偏置存在但不知其后果；
  只引第 2 条不知道那个 `1/2` 从何而来（它是具体模型的分离偏置）。 -/
theorem layer_bias_and_floor (η : ℝ) (hη : |1 - η| < 1) :
    (|FateV2.Predict.CausalRouteDo.doProb FateV2.Predict.T35.M (0 : Fin 2) (1 : Fin 2)
        - FateV2.Predict.CausalRouteDo.obsProb FateV2.Predict.T35.M (0 : Fin 2) (1 : Fin 2)|
      = 1 / 2)
      ∧ (limsup (fun n : ℕ =>
            ‖ClosedLoopNoisy.noisyIter (ContinuousLinearMap.id ℝ ℝ)
                (LinearMap.id : ℝ →ₗ[ℝ] ℝ) η (fun k : ℕ => (k : ℝ) * (1 / 2)) n 0
              - ((n : ℝ) * (1 / 2))‖) atTop
          ≤ ClosedLoopNoisy.steadyErr η (1 / 2))
      ∧ (1 / 2 ≤ ClosedLoopNoisy.steadyErr η (1 / 2)) :=
  assembly_layer_bias_sets_steady_floor η hη

end WorldModelAssemblyCapstone

end FateV2.Integration