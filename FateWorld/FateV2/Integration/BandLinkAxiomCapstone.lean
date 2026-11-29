import FateWorld.FateV2.Error.ErrBandLinkConsumer
import FateWorld.FateV2.Predict.PredictZero

/-!
# Integration · Error/Predict · 得分、带损失、对数判据的三重等价，与公理审计层

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.ErrBandLinkConsumer` | 13 | 得分 / 带损失 / 对数判据的等价 |
| `Predict.PredictZero` | 14 | 公理审计层（哪些运算真的需要经典公理） |

## 消费的定理

`Error.ErrBandLinkConsumer`（namespace `FateV2.Error.ErrBandLinkConsumer`）：
- `scoreOfTrack_eq_zero_iff_canonical`  得分零 ⟺ 判据合格
- `chain_residual_mem_band_iff_score_zero`  残差在带内 ⟺ 得分为零
- `ex_bandLoss_zero_iff_log_criterion`  带损失零 ⟺ **对数判据**
- `center_is_accepted_and_zero_loss`  中心合格且损失为零

`Predict.PredictZero`（namespace `FateV2.T17`）：
- `real_layer_mul_one` / `real_layer_zero_add`  `ℝ` 的基本运算（**三公理**）
- `real_layer_half_add`  `1/2 + 1/2 = 1`（`norm_num`，**三公理**）
- `fin_layer_ne`  `Fin 3` 上的不等（`decide`）

## 组合的实质

### 主题 A：同一判定的**三种面孔**（得分 / 带损失 / 对数）

`scoreOfTrack_eq_zero_iff_canonical`：
`scoreOfTrack σ err s = 0 ↔ Canonical (err s) σ`
—— **得分零**就是**判据合格**。

`ex_bandLoss_zero_iff_log_criterion`：
`bandLoss σ ε = 0 ↔ |log(ε/σ)| ≤ log 2`
—— **带损失零**就是**对数判据**。

**为什么这三种面孔必须并置**：
  它们是同一判定的**三个可计算形式**：
  - **得分**（`scoreOfTrack`）：面向**选择**（比较哪个场景更好）；
  - **带损失**（`bandLoss`）：面向**优化**（可微、可 `linarith`）；
  - **对数判据**（`|log(ε/σ)| ≤ log 2`）：面向**无量纲比较**。

  源文件（第 144 轮 `ErrorCriterionUnifiedCapstone`）已经把这些统一过；
  本轮是它们在**具体场景/得分**层的落地。

`chain_residual_mem_band_iff_score_zero` 是**链路层**的版本：
把 `Ω₁ + Ω₂ + Ω₃` 的残差范数与 `σ_total = σ_est + σ_learn + σ_steady` 联系起来，
证明「残差在带内 ⟺ 得分为零」。

**这是「误差预算三项之和」与「判定」的接口** ——
第 135 轮 `ChainBudgetGroundedCapstone` 给了三项各自的界，
本轮把它接到「是否合格」上。

`center_is_accepted_and_zero_loss` 是**中心点**的性质：
`σ` 自己合格、损失为零、且 `(σ/2)·(2σ) = σ²`（几何中心）。

**「中心也合格」看似平凡，但它确认了带是非空的** ——
若中心不合格，带就是空的，判定系统失效。

### 主题 B：公理审计 —— 哪些运算**真的**需要经典公理

`PredictZero` 的这几条定理看起来**极其平凡**：
`c * 1 = c`、`0 + c = c`、`1/2 + 1/2 = 1`。

**它们为什么值得单列**：
  源文件的注释说明：
  > 「`1/2 + 1/2 = 1`（只 `norm_num`，不碰任何 `Finset`）：
  > 实测**三公理**。⟹ `norm_num` 不是可选的坑，
  > **`ℝ` 的数值运算本身就是根因**。」

  即：这些「平凡」的定理被用来**定位**经典公理依赖的来源。
  通过逐个审计（`ℝ` 层、`Finset` 层、`Fin` 层），
  确定「哪些层的运算引入了三公理」。

**这是「最小化公理依赖」的实证方法**：
  不是笼统地声称「我们的证明不用经典公理」，
  而是**逐层测量**，找到**确实**需要的层。

  `fin_layer_ne`（`Fin 3` 上 `0 ≠ 2`）用 `decide` ——
  说明 `Fin` 层的判定也不免。

**这个模块的价值不在定理内容，而在「测量方法」**：
  它把「公理依赖」变成**可分层报告**的东西。

### 两个模块的共同点

**都在做「同一对象的多层刻画」**：

| 模块 | 层 |
|---|---|
| `ErrBandLinkConsumer` | 得分层 / 损失层 / 对数层（三种判据形式） |
| `PredictZero` | `ℝ` 层 / `Finset` 层 / `Fin` 层（三种公理来源） |

**前者按「表达形式」分层，后者按「运算载体」分层。**

**两者都是「同一事物的多个视角」，且都拒绝只给一个视角。**

这与本项目的整体策略一致：
**在每个层次上都形式化，使任一层的下游都能直接引用。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace BandLinkAxiomCapstone

/-! ---------------------------------------------------------------------------
  §1  判定的三种面孔，与链路层接口
  --------------------------------------------------------------------------- -/

namespace BandLinkNS

open FateV2.Error
open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open FateV2.Error.ErrBandLinkConsumer
open FateV2.Error.ErrBandLinkConsumer.R49

universe u

/-- ⭐⭐⭐ **得分零 ⟺ 判据合格（得分层与判据层的等价）**。

对 `σ : ℝ`、误差函数 `err`、场景 `s`：
`ErrBandLink.scoreOfTrack σ err s = 0 ↔ Canonical (err s) σ`。

**为什么这条把「选择」与「合格」接起来**：
  `scoreOfTrack` 是**面向选择**的量（比较哪个场景更好）；
  `Canonical` 是**面向判定**的谓词（是否合格）。

  本定理说明：**得分为零恰好等价于合格**。
  于是「选得分最低的」与「选合格的」是**同一件事** ——
  这是源文件把得分设计成这样的理由。

  若得分为零与合格不等价，下游就要同时维护两个判据，
  容易不一致。 -/
theorem score_zero_iff_canonical {A X : Type u} (σ : ℝ)
    (err : WorldScenario.Scenario A X → ℝ) (s : WorldScenario.Scenario A X) :
    (ErrBandLink.scoreOfTrack σ err s = 0 ↔ FateV2.Error.ErrorCriterionUnified.Canonical (err s) σ) :=
  scoreOfTrack_eq_zero_iff_canonical σ err s

/-- ⭐⭐⭐ **带损失零 ⟺ 对数判据（损失层与无量纲层的等价）**。

`bandLoss exSigma exIn = 0 ↔ |log(exIn / exSigma)| ≤ log 2`。

**为什么这条把「可微优化」与「无量纲比较」接起来**：
  `bandLoss` 是**可微**的形式（适合 `linarith`/求导）；
  对数判据是**无量纲**的形式（适合相对误差论证）。

  本定理说明两者在**具体数值**上等价 ——
  于是下游可以任选一种形式工作，结果一致。

  ⚠ 这条是**具体实例**（`exSigma`/`exIn`），不是一般形式 ——
  一般形式在第 144 轮 `ErrorCriterionUnifiedCapstone` 的
  `canonical_three_faces_explicit` 中。 -/
theorem bandloss_zero_iff_log :
    (FateV2.Error.ScoreK.bandLoss FateV2.Error.ErrBandLink.exSigma
        FateV2.Error.ErrBandLink.exIn = 0
      ↔ |Real.log (FateV2.Error.ErrBandLink.exIn / FateV2.Error.ErrBandLink.exSigma)|
          ≤ Real.log 2) :=
  ex_bandLoss_zero_iff_log_criterion

/-- ⭐⭐ **中心点合格且损失为零（带非空的确认）**。

对 `0 < σ`：`Canonical σ σ ∧ bandLoss σ σ = 0 ∧ (σ/2)·(2σ) = σ²`。

**为什么「中心也合格」看似平凡却重要**：
  若中心不合格，则**带是空的** —— 判定系统失效。

  第 1 项确认中心在带内；第 2 项确认损失为零；
  第 3 项确认几何中心（`σ/2` 与 `2σ` 的几何平均恰是 `σ`）。

  **这是「判定系统非退化」的最基本证据。** -/
theorem center_is_valid (σ : ℝ) (hσ : 0 < σ) :
    (FateV2.Error.ErrorCriterionUnified.Canonical σ σ)
      ∧ (FateV2.Error.ScoreK.bandLoss σ σ = 0)
      ∧ ((σ / 2) * (2 * σ) = σ ^ 2) :=
  center_is_accepted_and_zero_loss hσ

end BandLinkNS

/-! ---------------------------------------------------------------------------
  §2  公理审计：按运算载体分层
  --------------------------------------------------------------------------- -/

namespace AxiomNS

open FateV2.T17

/-- ⭐⭐⭐ **公理依赖的分层审计（`ℝ` 层与 `Fin` 层）**。

1. **`ℝ` 层**：`c * 1 = c`、`0 + c = c`、`1/2 + 1/2 = 1`
   —— 三条都是**三公理**（源文件实测）；
2. **`Fin` 层**：`(0 : Fin 3) ≠ 2`（`decide`）。

**为什么这些「平凡」定理值得单列 —— 它们的价值在**测量方法**：
  源文件的注释：
  > 「`1/2 + 1/2 = 1`（只 `norm_num`，不碰任何 `Finset`）：
  > 实测三公理。⟹ `norm_num` 不是可选的坑，
  > **`ℝ` 的数值运算本身就是根因**。」

  即：这些定理被用来**定位**经典公理依赖的来源。
  通过**逐层审计**（`ℝ` 层、`Finset` 层、`Fin` 层），
  确定「哪些层的运算引入了三公理」。

  **这是「最小化公理依赖」的实证方法**：
  不是笼统声称「我们的证明不用经典公理」，
  而是**逐层测量**，找到**确实**需要的层。

  **本模块的价值不在定理内容，而在这个可分层报告的测量框架。** -/
theorem axiom_layers_audited (c : ℝ) :
    ((c * 1 = c) ∧ (0 + c = c) ∧ ((1 : ℝ) / 2 + 1 / 2 = 1)
      ∧ ((⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩)) :=
  ⟨real_layer_mul_one c, real_layer_zero_add c, real_layer_half_add,
   fin_layer_ne⟩

/-- ⭐⭐ **干预在时间前缀上不影响结果（T17 的结构性结论）**。

对任意 `f, x₀, u, e, p` 与 `n ≤ t`：
`simulate f x₀ u e p n = simulate f x₀ u e (alter p t v) n`。

**为什么这条与公理审计放在同一模块**：
  它是 T17 模块里**唯一有实质数学内容**的定理（其余是数值验算）。
  而它本身**不需要** `ℝ` 的运算 —— 只在一般类型上进行。

  **这个对比正是分层审计的意义**：
  同一个模块里，**结构性定理**（本条）与**数值验算**（上一函数的 `ℝ` 部分）
  对公理的依赖**完全不同**。

  只看到「整个模块用了三公理」会过度悲观；
  分层后才知道**哪部分真的需要**。 -/
theorem intervention_prefix_irrelevant {X U N A : Type} (f : X → U → N → A → X)
    (x₀ : X) (u : ℕ → U) (e : ℕ → N) (p : ℕ → A) (t n : ℕ) (hnt : n ≤ t) (v : A) :
    FateV2.Predict.InterventionSelection.simulate f x₀ u e p n
      = FateV2.Predict.InterventionSelection.simulate f x₀ u e
          (FateV2.Predict.InterventionSelection.alter p t v) n :=
  simulate_alter_prefix_zero f x₀ u e p t n hnt v

end AxiomNS

end BandLinkAxiomCapstone

end FateV2.Integration