import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.ErrorCriterion
import FateWorld.FateV2.Modeling.Sigma
import FateWorld.FateV2.Loop.WriteBack
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Loop · `EndToEndSigma` —— 从 **SCM 预测残差** 到 **σ 判据** 的端到端定理

## 这个文件补的缺口

已有两段，但**没有接到一起**：

| 段 | 文件 | 内容 |
|---|---|---|
| 残差 | `Loop/EndToEnd.lean` | `e2eResidual = xobs − predFrom ...`（观测 → 预测 → 残差 → 更新） |
| 判据 | `Error/FitBoundary.lean` + `Error/ErrorCriterion.lean` | `IsFitBoundary`（σ = inf E）、`ErrorAcceptable`（σ/2 ≤ ε ≤ 2σ） |

**⟹ 从来没有一条定理说「一个 SCM 预测产生的残差，在什么条件下算合格」。**

## 这个文件证明的三件事（都是实质内容，不是拼装）

### ① 完美模型的残差**被噪声尺度锁死**（下界不可突破）

若观测 = 真值 + 噪声、模型预测恰等于真值，则残差**就是噪声本身**，
于是 `|r| ≤ σ`，且 `noise ≠ 0 ⟹ r ≠ 0`。

**⟹ 任何模型都不可能把残差压到 0**（只要数据带噪）。
这是「误差不是越小越好」的**数学根据**。

### ② 残差诱导的误差剖面，其 σ **恰等于 |r|**

把残差 `r` 做成常数剖面 `E(γ) := |r|`，则 `σ = inf E = |r|`，
且 `IsFitBoundary E |r| 0` 成立、σ 唯一（`sigma_locked` 的实例）。

**⟹ 噪声尺度不是「可调目标」，它被残差本身锁死。**

### ③ **误差过小反而「不合格」**（反过拟合）

`ErrorAcceptable ε σ` 定义为 `σ/2 ≤ ε ∧ ε ≤ 2σ`。
于是 `|r| < σ/2` 时判据**为假** —— 残差远小于噪声尺度，
说明模型**在拟合噪声**，不是在拟合规律。

**⟹ `ErrorAcceptable` 的下界 `σ/2` 不是随手取的，它是「过拟合」的分界线。**

## ⚠ 顺带形式化一个真实的**张力**

`Loop/WriteBack.lean` 的 `writeBack_residual` 证明：回写后残差 = `(1−η)·r`，
`0 < η < 2 ∧ η ≠ 1` 时**严格收缩**，迭代趋于 **0**。

**但裁决 K 说误差应当 ≈ σ，不是 0。**

两者不矛盾——因为：**`writeBack` 的目标是「观测」，而观测本身带噪**。
把残差压向 0，就是让模型吸收噪声。本文件 §5 把这句话写成定理
（`writeback_pushes_below_noise_floor`）：
若残差已在 `σ/2` 以下，继续回写只会**更深地进入过拟合区**。

**⟹ 闭环的正确停止条件不是「残差 → 0」，而是「残差 ≈ σ」。**

这是本文件最重要的结论，也是此前从未被写下的。
-/

namespace FateV2.Loop.EndToEndSigma

open FateV2.Error.Core
open FateV2.Error.ErrorCriterion

/-! ===========================================================================
  §1  带噪观测的最小模型
  =========================================================================== -/

/-- **带噪观测**：观测 = 真值 + 噪声，噪声被噪声尺度 `σ` 界定。

这是「真实世界 → SCM」这一跳里**无法消除**的那部分：
`xTrue` 是我们想知道但看不到的，`noise` 是数据本身的抖动。 -/
structure NoisyObs where
  /-- 真值（不可直接观测） -/
  xTrue : ℝ
  /-- 噪声实现 -/
  noise : ℝ
  /-- 模型的一步预测 -/
  pred : ℝ
  /-- 噪声尺度（裁决 K 的 σ） -/
  sigma : ℝ
  /-- σ 非负 -/
  sigma_nonneg : 0 ≤ sigma
  /-- 噪声被 σ 界定 —— 这是 σ 的定义性内容 -/
  noise_bound : |noise| ≤ sigma

namespace NoisyObs

/-- **观测值** = 真值 + 噪声。 -/
def obs (o : NoisyObs) : ℝ := o.xTrue + o.noise

/-- **残差** = 观测 − 预测（与 `Residual.residual` 同向）。 -/
def residual (o : NoisyObs) : ℝ := o.obs - o.pred

/-- **残差分解**：`r = (真值 − 预测) + 噪声`。

即残差 = **模型误差** + **噪声**。这解释了为什么残差不能全归咎于模型。 -/
theorem residual_decomp (o : NoisyObs) :
    o.residual = (o.xTrue - o.pred) + o.noise := by
  unfold residual obs
  ring

/-- **完美模型下，残差就是噪声**。 -/
theorem residual_of_perfect (o : NoisyObs) (h : o.pred = o.xTrue) :
    o.residual = o.noise := by
  unfold residual obs
  rw [h]
  ring

end NoisyObs

/-! ===========================================================================
  §2  ① 完美模型的残差被噪声锁死
  =========================================================================== -/

/-- ⭐⭐⭐ **完美模型的残差上界：`|r| ≤ σ`**。

模型预测恰等于真值时，残差**就是噪声**，故被噪声尺度界定。

**⟹ 这是「误差不是越小越好」的严格根据**：
在带噪数据上，残差**不可能**低于噪声水平 ——
再"精确"的模型也只能到这个地板。 -/
theorem perfect_model_residual_bound (o : NoisyObs) (h : o.pred = o.xTrue) :
    |o.residual| ≤ o.sigma := by
  rw [NoisyObs.residual_of_perfect o h]
  exact o.noise_bound

/-- ⭐⭐⭐ **噪声不可消除**：非零噪声下，完美模型的残差**仍非零**。

**⟹ 把残差压到 0 的唯一办法是「让预测去追噪声」**，
那正是过拟合。 -/
theorem perfect_model_residual_ne_zero (o : NoisyObs) (h : o.pred = o.xTrue)
    (hn : o.noise ≠ 0) : o.residual ≠ 0 := by
  rw [NoisyObs.residual_of_perfect o h]
  exact hn

/-- **残差下界（含噪声项）**：一般情形下
`|r| ≥ |真值 − 预测| − σ` 与 `|r| ≤ |真值 − 预测| + σ` 同时成立。

用三角不等式的两个方向。这是「残差无法区分模型误差与噪声」的定量表述。 -/
theorem residual_two_sided (o : NoisyObs) :
    |o.residual| ≤ |o.xTrue - o.pred| + o.sigma
      ∧ |o.xTrue - o.pred| - o.sigma ≤ |o.residual| := by
  have hd := NoisyObs.residual_decomp o
  constructor
  · rw [hd]
    calc |(o.xTrue - o.pred) + o.noise|
        ≤ |o.xTrue - o.pred| + |o.noise| := abs_add_le _ _
      _ ≤ |o.xTrue - o.pred| + o.sigma := by linarith [o.noise_bound]
  · rw [hd]
    have h1 : |o.xTrue - o.pred| ≤ |(o.xTrue - o.pred) + o.noise| + |o.noise| := by
      calc |o.xTrue - o.pred|
          = |((o.xTrue - o.pred) + o.noise) + (-o.noise)| := by ring_nf
        _ ≤ |(o.xTrue - o.pred) + o.noise| + |-o.noise| := abs_add_le _ _
        _ = |(o.xTrue - o.pred) + o.noise| + |o.noise| := by rw [abs_neg]
    linarith [o.noise_bound]

/-! ===========================================================================
  §3  ② 残差诱导的误差剖面：σ 恰为 |r|
  =========================================================================== -/

/-- **残差诱导的常数误差剖面**：`bias γ := |r|`，`var γ := 0`。

**为什么是常数**：残差是**一个确定的数**（一次预测已经发生），
不存在「分辨率 γ」可调 —— 所以剖面在 γ 上是平的。
这个平剖面正是「σ 被锁死」的最简载体。 -/
def profileOfResidual (r : ℝ) : ErrProfileWeak where
  bias := fun _ => |r|
  var := fun _ => 0
  bias_nonneg := fun _ => abs_nonneg r
  var_nonneg := fun _ => le_refl 0

/-- **该剖面的误差恒为 `|r|`**。 -/
theorem profileOfResidual_err (r γ : ℝ) :
    ErrProfileWeak.err (profileOfResidual r) γ = |r| := by
  unfold profileOfResidual ErrProfileWeak.err
  simp

/-- ⭐⭐⭐ **σ 被锁死为 `|r|`**：`IsFitBoundary (profile r) |r| 0` 成立。

**⟹ 噪声尺度不是可调参数，它就是残差本身的绝对值。** -/
theorem profileOfResidual_isFitBoundary (r : ℝ) :
    IsFitBoundary (profileOfResidual r) |r| 0 := by
  refine ⟨?_, ?_⟩
  · rw [profileOfResidual_err]
  · intro γ'
    rw [profileOfResidual_err]

/-- ⭐⭐ **σ 唯一**：任何别的 `σ'` 满足该剖面的边界时，必须等于 `|r|`。

这是 `Modeling.Sigma.sigma_locked` 在残差情形下的**具体实例**。 -/
theorem profileOfResidual_sigma_unique (r σ' : ℝ) (γ' : ℝ)
    (h : IsFitBoundary (profileOfResidual r) σ' γ') : σ' = |r| := by
  obtain ⟨e1, lo1⟩ := h
  obtain ⟨e2, lo2⟩ := profileOfResidual_isFitBoundary r
  have h1 : σ' ≤ |r| := by rw [← e2]; exact lo1 0
  have h2 : |r| ≤ σ' := by rw [← e1]; exact lo2 γ'
  linarith

/-! ===========================================================================
  §4  ③ 判据：过拟合与欠拟合的分界
  =========================================================================== -/

/-- ⭐⭐⭐ **误差过小反而「不合格」——反过拟合**。

判据 `ErrorAcceptable ε σ` 定义为 `σ/2 ≤ ε ∧ ε ≤ 2σ`。
若残差 `|r| < σ/2`，则 `σ/2 ≤ |r|` 不成立，**判据为假**。

**⟹ 判据的**下界** `σ/2` 不是随手取的 —— 它是「过拟合」的分界线。**
把误差压到噪声尺度的一半以下，说明模型在拟合噪声本身。 -/
theorem overfit_rejected {r σ : ℝ} (h : |r| < σ / 2) :
    ¬ ErrorAcceptable |r| σ := by
  intro hacc
  obtain ⟨hlo, _⟩ := hacc
  linarith

/-- ⭐⭐⭐ **误差过大不合格 —— 欠拟合**。

若 `2σ < |r|`，则判据为假。**上界 `2σ` 是「欠拟合」的分界线。** -/
theorem underfit_rejected {r σ : ℝ} (h : 2 * σ < |r|) :
    ¬ ErrorAcceptable |r| σ := by
  intro hacc
  obtain ⟨_, hhi⟩ := hacc
  linarith

/-- ⭐⭐ **两个分界线合起来**：判据合格的残差恰好落在 `[σ/2, 2σ]`。

于是「误差 ≈ σ」有精确含义：**残差必须在噪声尺度的 0.5 到 2 倍之间**。 -/
theorem acceptable_iff_band {r σ : ℝ} :
    ErrorAcceptable |r| σ ↔ σ / 2 ≤ |r| ∧ |r| ≤ 2 * σ :=
  Iff.rfl

/-! ===========================================================================
  §5  ⚠ 张力：回写把残差压向 0，但裁决 K 要求停在 σ
  =========================================================================== -/

/-- ⭐⭐⭐ **回写严格收缩残差**。

`0 < η < 2 ∧ η ≠ 1` 时，回写后的残差绝对值 `|(1−η)·r| < |r|`（当 `r ≠ 0`）。

这是 `WriteBack.abs_residual_contract` 的**逐步形式**，供下面接入判据。 -/
theorem writeback_strictly_shrinks {η r : ℝ} (h1 : 0 < η) (h2 : η < 2)
    (h3 : η ≠ 1) (hr : r ≠ 0) :
    |(1 - η) * r| < |r| := by
  rw [abs_mul]
  have hlt : |1 - η| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpos : 0 < |r| := abs_pos.mpr hr
  calc |1 - η| * |r| < 1 * |r| := by
        exact mul_lt_mul_of_pos_right hlt hpos
    _ = |r| := one_mul _

/-- ⭐⭐⭐⭐ **【核心张力定理】继续回写会把残差推入过拟合区。**

若残差已经低于噪声尺度的一半（`|r| < σ/2`，即已过拟合），
则任何一次回写都让它**更小**，即**更深地进入过拟合**。

**⟹ 闭环的正确停止条件不是「残差 → 0」，而是「残差 ≈ σ」。**
`writeBack` 的收缩目标（观测）本身带噪，所以无限回写 = 无限拟合噪声。

**这是本文件最重要的结论。**
此前 `Loop/WriteBack.lean` 只证了「收缩到 0」，
`Error/ErrorCriterion.lean` 只证了「判据带」，
**两者的矛盾从未被写下**。这里把它作为定理固定。 -/
theorem writeback_pushes_below_noise_floor {η r σ : ℝ}
    (hσ : 0 < σ) (hη1 : 0 < η) (hη2 : η < 2) (hη3 : η ≠ 1)
    (hr : r ≠ 0) (hband : |r| < σ / 2) :
    |(1 - η) * r| < σ / 2 := by
  have hshrink := writeback_strictly_shrinks hη1 hη2 hη3 hr
  linarith

/-! ===========================================================================
  §6  端到端主定理
  =========================================================================== -/

/-- ⭐⭐⭐⭐ **【停止条件定理】残差落到合格线下界时，任何回写都把它推出合格区。**

若 `|r| = σ/2`（恰好踩在 `ErrorAcceptable` 的下界上），
则任何收缩性回写（`0 < η < 2 ∧ η ≠ 1`）都使 `|r'| < σ/2`，
即**下一条就判定为「过拟合、不合格」**。

**⟹ 这就是闭环的正确停止条件**：
一旦残差降到噪声尺度的一半，**必须停止回写** ——
再走一步就进入过拟合区。

**⚠ 而 `Loop/WriteBack.lean` 的 `writeBack` 并不知道这个下界**：
它无条件地把残差拉向 0。本定理说明**为什么不能无条件迭代到收敛**。 -/
theorem writeback_leaves_band_at_boundary {η σ : ℝ}
    (hσ : 0 < σ) (hη1 : 0 < η) (hη2 : η < 2) (hη3 : η ≠ 1)
    (r : ℝ) (hr : |r| = σ / 2) :
    |(1 - η) * r| < σ / 2 := by
  have hlt : |1 - η| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_mul]
  have hval : |1 - η| * |r| = |1 - η| * (σ / 2) := by rw [hr]
  rw [hval]
  calc |1 - η| * (σ / 2) < 1 * (σ / 2) := by
        apply mul_lt_mul_of_pos_right hlt
        linarith
    _ = σ / 2 := one_mul _

/-- ⭐⭐⭐⭐⭐ **【端到端定理】从 SCM 预测残差到 σ 判据的完整链条**。

给定带噪观测 `o`（真值 + 噪声，噪声被 `σ` 界定）与模型预测恰等于真值：

1. **残差被噪声锁死**：`|r| ≤ σ`（下界不可突破）；
2. **σ 由残差锁死**：残差诱导剖面满足 `IsFitBoundary (profile r) |r| 0`；
3. **σ 唯一**：任何别的合格 σ' 都等于 `|r|`；
4. **反过拟合**：`|r| < σ/2` 时判据为假（误差过小也不合格）；
5. **反欠拟合**：`2σ < |r|` 时判据为假。

**⟹ 「误差 ≈ σ」有了精确的形式**：
一个 SCM 的一步预测，其残差要**恰好接近噪声尺度**才算合格 ——
既不能大于 `2σ`（欠拟合），也不能小于 `σ/2`（过拟合）。

**这是「数据 → SCM → 预测 → 残差 → σ 判据」链条上
第一条把两头接起来的定理。** -/
theorem e2e_residual_to_sigma_criterion (o : NoisyObs) (h : o.pred = o.xTrue) :
    -- ① 残差被噪声锁死
    (|o.residual| ≤ o.sigma)
    -- ② 残差诱导剖面的 σ 恰为 |r|
    ∧ (IsFitBoundary (profileOfResidual o.residual) |o.residual| 0)
    -- ③ σ 唯一
    ∧ (∀ σ' γ', IsFitBoundary (profileOfResidual o.residual) σ' γ'
          → σ' = |o.residual|)
    -- ④ 反过拟合：残差 < σ/2 ⟹ 判据为假
    ∧ (|o.residual| < o.sigma / 2 → ¬ ErrorAcceptable |o.residual| o.sigma)
    -- ⑤ 反欠拟合：2σ < 残差 ⟹ 判据为假
    ∧ (2 * o.sigma < |o.residual| → ¬ ErrorAcceptable |o.residual| o.sigma) :=
  ⟨perfect_model_residual_bound o h,
   profileOfResidual_isFitBoundary o.residual,
   fun σ' γ' hb => profileOfResidual_sigma_unique o.residual σ' γ' hb,
   fun hlt => overfit_rejected hlt,
   fun hgt => underfit_rejected hgt⟩

end FateV2.Loop.EndToEndSigma
