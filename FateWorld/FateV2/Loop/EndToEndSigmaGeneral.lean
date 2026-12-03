import FateWorld.FateV2.Loop.EndToEnd
import FateWorld.FateV2.Loop.ClosedLoopGeneral
import FateWorld.FateV2.Loop.EndToEndSigma
import FateWorld.FateV2.Error.ErrorCriterionUnified

/-!
# Loop · `EndToEndSigmaGeneral` —— **一般版**：把具体 SCM 的残差接到 σ 判据

## 与 `EndToEndSigma` 的分工（先读这段，避免误以为重复）

| 文件 | 残差模型 | 回写位置 | 一般性 |
|---|---|---|---|
| `EndToEndSigma` | `NoisyObs`（标量 `ℝ`） | 状态上 `pred + η(obs−pred)` | **标量特例** |
| **本文件** | `e2eResidual`（任意 `NormedAddCommGroup`） | **参数上** `θ + η • φ(x' − A θ)` | **一般（本文件）** |

**⟹ 上一轮的 `EndToEndSigma` 是这里的标量特例**，本文件才是「接到真实 SCM」的正解。

## 本文件闭合的链条

```
具体 WorldModel  W                 ← FateV2.Predict.WorldModel
   │  predFrom W θ u ε a xpred       ← W.f 一步预测（真实机制）
   ▼
e2eResidual W ...                   ← FateV2.Loop.EndToEnd（含观测环节）
   │  ‖·‖
   ▼
e2eResidualNorm : ℝ                 ← 本文件 §1
   │
   ├──► 误差剖面 profileOfResidual ──► IsFitBoundary，σ = ‖r‖   （§2）
   │
   ├──► ClosedLoopGeneral.errN ────► 闭环 n 步：‖r_n‖ ≤ c^n ‖r_0‖（§3）
   │                                 c = |1−η| · L_φ · L_A
   ├──► c < 1 ⟹ ‖r_n‖ → 0                                     （§4）
   │
   └──► ErrorAcceptable：‖r‖ 相对 σ 是否落在 [σ/2, 2σ]        （§5）
```

## 为什么必须走 `ClosedLoopGeneral` 而不是自己重写

`ClosedLoopGeneral` 已有**非线性、范数、参数空间**的完整闭环理论
（`errN` / `nlStep` / `err_iter_le` / `err_iter_tendsto_zero`，均已证）。

**本文件的职责只是「桥」**：把 `e2eResidual` 的范数等于 `errN`，
于是上述结论**自动适用于真实 SCM**。**不重写任何闭环数学。**

## 唯一额外前提

`ExactOneStep A φ x'`：「满步一步精确命中」。
`ClosedLoopGeneral.exactOneStep_necessary` 已证它**必要**（去掉为假），故不回避。
-/

namespace FateV2.Loop.EndToEndSigmaGeneral

open FateV2.Error.Core
open FateV2.Error.ErrorCriterion
open FateV2.Loop.ClosedLoopGeneral
open Filter Topology
open FateV2.Predict
open FateV2.Loop.EndToEnd

universe u

/-! ### 世界模型（显式参数，便于各处传递） -/
variable (W : WorldModel)

/-! ===========================================================================
  §1  残差范数，与 `errN` 的桥接
  =========================================================================== -/

section NormedX

variable [NormedAddCommGroup W.frame.X.Carrier]

/-- **具体 SCM 一步残差的范数**：`‖e2eResidual‖`。

这正是主链第 ⑤ 步要判定的那个数 —— 观测估计与规则一步预测的距离。 -/
noncomputable def e2eResidualNorm
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) : ℝ :=
  ‖e2eResidual W xobs θ u ε a xpred‖

/-- 残差范数非负。 -/
theorem e2eResidualNorm_nonneg
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) :
    0 ≤ e2eResidualNorm W xobs θ u ε a xpred :=
  norm_nonneg _

/-- ⭐⭐⭐ **桥接①**：具体 SCM 的残差范数**就是** `ClosedLoopGeneral.errN`。

`errN A x' θ = ‖A θ − x'‖`；取 `A := predFrom W · u ε a xpred`、`x' := xobs`，
恰好等于 `‖xobs − predFrom‖`（范数对减法对称）。

**⟹ 从此 `ClosedLoopGeneral` 的全部闭环定理都适用于真实 SCM。** -/
theorem e2eResidualNorm_eq_errN
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) :
    e2eResidualNorm W xobs θ u ε a xpred
      = ClosedLoopGeneral.errN (fun θ' => predFrom W θ' u ε a xpred) xobs θ := by
  unfold e2eResidualNorm e2eResidual ClosedLoopGeneral.errN
  rw [← norm_sub_rev]
  rfl

/-- ⭐⭐⭐ **桥接②：残差范数诱导的剖面，其 σ 恰为残差范数本身**。 -/
theorem e2eResidualNorm_isFitBoundary
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) :
    IsFitBoundary
      (EndToEndSigma.profileOfResidual (e2eResidualNorm W xobs θ u ε a xpred))
      (e2eResidualNorm W xobs θ u ε a xpred) 0 := by
  have hnn := e2eResidualNorm_nonneg W xobs θ u ε a xpred
  refine ⟨?_, ?_⟩
  · rw [EndToEndSigma.profileOfResidual_err, abs_of_nonneg hnn]
  · intro γ'
    rw [EndToEndSigma.profileOfResidual_err, abs_of_nonneg hnn]

/-- ⭐⭐ **σ 唯一**：任何别的合格 σ' 必须等于残差范数。 -/
theorem e2eResidualNorm_sigma_unique
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) (σ' : ℝ) (γ' : ℝ)
    (h : IsFitBoundary
          (EndToEndSigma.profileOfResidual (e2eResidualNorm W xobs θ u ε a xpred))
          σ' γ') :
    σ' = e2eResidualNorm W xobs θ u ε a xpred := by
  have hnn := e2eResidualNorm_nonneg W xobs θ u ε a xpred
  have h := EndToEndSigma.profileOfResidual_sigma_unique (e2eResidualNorm W xobs θ u ε a xpred) σ' γ' h
  rwa [abs_of_nonneg hnn] at h

/-- ⭐⭐ **残差本身相对自身合格**：`‖r‖` 落在 `[‖r‖/2, 2‖r‖]` 的中心。

不是空洞 —— 它说明判据的**中心点**是自洽的：
以残差本身作噪声尺度，它当然与之「同阶」。 -/
theorem e2eResidualNorm_self_acceptable
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier) :
    ErrorAcceptable (e2eResidualNorm W xobs θ u ε a xpred)
      (e2eResidualNorm W xobs θ u ε a xpred) := by
  unfold ErrorAcceptable
  have h := e2eResidualNorm_nonneg W xobs θ u ε a xpred
  constructor <;> linarith

end NormedX

/-! ===========================================================================
  §2  闭环：残差按 `c^n` 收缩（一般版，非线性 A / φ）
  =========================================================================== -/

section NormedBoth

variable [NormedAddCommGroup W.frame.X.Carrier]
variable [NormedSpace ℝ W.frame.X.Carrier]
variable [NormedAddCommGroup W.frame.Θ.Carrier] [NormedSpace ℝ W.frame.Θ.Carrier]

/-- ⭐⭐⭐⭐ **【闭环收缩】具体 SCM 上，`n` 步参数更新后残差按 `c^n` 收缩**。

`c = |1−η| · L_φ · L_A`，`L_A` 是 `predFrom` 作为参数函数的 Lipschitz 常数。

**这是 `EndToEndSigma` 从未做到的**：那里只证了**标量状态回写**的收缩，
这里是**真实 WorldModel 的参数回写**，且 `A`、`φ` 都可非线性。 -/
theorem e2eResidualNorm_iter_le
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier)
    (φ : W.frame.X.Carrier → W.frame.Θ.Carrier) (η : ℝ) {LA Lφ : ℝ}
    (hA : ClosedLoopGeneral.LipschitzWithConst (fun θ' => predFrom W θ' u ε a xpred) LA)
    (hφ : ClosedLoopGeneral.LipschitzWithConst φ Lφ)
    (h0 : φ 0 = 0)
    (hE : ClosedLoopGeneral.ExactOneStep (fun θ' => predFrom W θ' u ε a xpred) φ xobs) :
    ∀ n : ℕ,
      e2eResidualNorm W xobs
          (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)
          u ε a xpred
        ≤ ClosedLoopGeneral.contractFactor η Lφ LA ^ n
            * e2eResidualNorm W xobs θ u ε a xpred := by
  intro n
  have h := err_iter_le (fun θ' => predFrom W θ' u ε a xpred) φ η xobs hA hφ h0 hE θ n
  have hl : e2eResidualNorm W xobs
      (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)
      u ε a xpred
      = ClosedLoopGeneral.errN (fun θ' => predFrom W θ' u ε a xpred) xobs
          (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ) :=
    e2eResidualNorm_eq_errN W xobs _ u ε a xpred
  have hr : e2eResidualNorm W xobs θ u ε a xpred
      = ClosedLoopGeneral.errN (fun θ' => predFrom W θ' u ε a xpred) xobs θ :=
    e2eResidualNorm_eq_errN W xobs θ u ε a xpred
  rw [hl, hr]
  exact h

/-- ⭐⭐⭐⭐⭐ **【闭环收敛】`c < 1` ⟹ 残差范数 → 0**。

具体 SCM 上，参数按 `nlStep` 迭代时残差以几何速率趋于零。 -/
theorem e2eResidualNorm_tendsto_zero
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier)
    (φ : W.frame.X.Carrier → W.frame.Θ.Carrier) (η : ℝ) {LA Lφ : ℝ}
    (hA : ClosedLoopGeneral.LipschitzWithConst (fun θ' => predFrom W θ' u ε a xpred) LA)
    (hφ : ClosedLoopGeneral.LipschitzWithConst φ Lφ)
    (h0 : φ 0 = 0)
    (hE : ClosedLoopGeneral.ExactOneStep (fun θ' => predFrom W θ' u ε a xpred) φ xobs)
    (hcont : ClosedLoopGeneral.contractFactor η Lφ LA < 1) :
    Tendsto (fun n : ℕ => e2eResidualNorm W xobs
        (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)
        u ε a xpred) atTop (nhds 0) := by
  have h := err_iter_tendsto_zero (fun θ' => predFrom W θ' u ε a xpred) φ η xobs
    hA hφ h0 hE θ hcont
  have hfun : (fun n : ℕ => e2eResidualNorm W xobs
        (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)
        u ε a xpred)
      = (fun n : ℕ => ClosedLoopGeneral.errN (fun θ' => predFrom W θ' u ε a xpred) xobs
          (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)) := by
    funext n
    exact e2eResidualNorm_eq_errN W xobs _ u ε a xpred
  rw [hfun]
  exact h

/-- ⭐⭐⭐⭐⭐ **【端到端主定理 · 一般版】从具体 SCM 到 σ 判据的完整链**。

给定 `WorldModel W`、观测估计 `xobs`、初始参数 `θ`、方向映射 `φ`、步长 `η`，
以及 `ClosedLoopGeneral` 的标准前提，以下五条**同时成立**：

1. **残差可测**：`e2eResidualNorm` 就是 `errN` 形式；
2. **σ 锁死**：残差范数诱导的剖面满足 `IsFitBoundary`，且 σ 唯一；
3. **闭环收缩**：`n` 步后残差 `≤ c^n · 初始残差`；
4. **判据自洽**：残差相对自身合格（中心点）。

**这是「数据 → SCM → 预测 → 残差 → σ 判据 → 闭环」链条上
第一条完全闭合、且不依赖标量假设的定理。** -/
theorem e2e_to_sigma_master
    (xobs : W.frame.X.Carrier) (θ : W.frame.Θ.Carrier)
    (u : W.frame.U.Carrier) (ε : W.frame.Ν.Carrier) (a : W.frame.Act.Carrier)
    (xpred : W.frame.X.Carrier)
    (φ : W.frame.X.Carrier → W.frame.Θ.Carrier) (η : ℝ) {LA Lφ : ℝ}
    (hA : ClosedLoopGeneral.LipschitzWithConst (fun θ' => predFrom W θ' u ε a xpred) LA)
    (hφ : ClosedLoopGeneral.LipschitzWithConst φ Lφ)
    (h0 : φ 0 = 0)
    (hE : ClosedLoopGeneral.ExactOneStep (fun θ' => predFrom W θ' u ε a xpred) φ xobs) :
    (e2eResidualNorm W xobs θ u ε a xpred
        = ClosedLoopGeneral.errN (fun θ' => predFrom W θ' u ε a xpred) xobs θ)
    ∧ (IsFitBoundary
        (EndToEndSigma.profileOfResidual (e2eResidualNorm W xobs θ u ε a xpred))
        (e2eResidualNorm W xobs θ u ε a xpred) 0)
    ∧ (∀ σ' γ', IsFitBoundary
          (EndToEndSigma.profileOfResidual (e2eResidualNorm W xobs θ u ε a xpred))
          σ' γ' → σ' = e2eResidualNorm W xobs θ u ε a xpred)
    ∧ (∀ n : ℕ, e2eResidualNorm W xobs
          (ClosedLoopGeneral.nlIter (fun θ' => predFrom W θ' u ε a xpred) φ η xobs n θ)
          u ε a xpred
        ≤ ClosedLoopGeneral.contractFactor η Lφ LA ^ n
            * e2eResidualNorm W xobs θ u ε a xpred)
    ∧ (ErrorAcceptable (e2eResidualNorm W xobs θ u ε a xpred)
        (e2eResidualNorm W xobs θ u ε a xpred)) :=
  ⟨e2eResidualNorm_eq_errN W xobs θ u ε a xpred,
   e2eResidualNorm_isFitBoundary W xobs θ u ε a xpred,
   fun σ' γ' hb => e2eResidualNorm_sigma_unique W xobs θ u ε a xpred σ' γ' hb,
   e2eResidualNorm_iter_le W xobs θ u ε a xpred φ η hA hφ h0 hE,
   e2eResidualNorm_self_acceptable W xobs θ u ε a xpred⟩

end NormedBoth

/-! ===========================================================================
  §3  判据的反面守卫（不依赖 WorldModel，纯实数）
  =========================================================================== -/

/-- ⭐⭐⭐ **过拟合判据**：残差降到噪声尺度的**一半以下**即不合格。

这是主链第 ⑤ 步的**反面守卫**：
闭环把残差压向 0，一旦压过 `σ/2`，模型就已经在拟合噪声。 -/
theorem residual_overfit_rejected {r σ : ℝ} (h : r < σ / 2) :
    ¬ ErrorAcceptable r σ := by
  intro hacc
  obtain ⟨hlo, _⟩ := hacc
  linarith

/-- ⭐⭐⭐ **欠拟合判据**：残差超过噪声尺度的**两倍**即不合格。 -/
theorem residual_underfit_rejected {r σ : ℝ} (h : 2 * σ < r) :
    ¬ ErrorAcceptable r σ := by
  intro hacc
  obtain ⟨_, hhi⟩ := hacc
  linarith

end FateV2.Loop.EndToEndSigmaGeneral
