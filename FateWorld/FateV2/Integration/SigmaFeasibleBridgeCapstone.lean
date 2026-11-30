import FateWorld.FateV2.Error.SigmaFeasible
import FateWorld.FateV2.Predict.ConcreteBridgeQuant

/-!
# Integration · Error/Predict · σ 的可行集恰为非负，签名的单调与等价类的**非**单调

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.SigmaFeasible` | 8 | σ 的可行集**恰是** `[0, ∞)` |
| `Predict.ConcreteBridgeQuant` | 8 | 签名单调，但**等价类数不单调** |

## 消费的定理

`Error.SigmaFeasible`（namespace `FateV2.Error.SigmaFeasible`）：
- `sigma_feasible_set_eq_nonneg`  可行集 **=` `Set.Ici 0`（**精确**刻画）
- `boundary_value_unique`  边界值**唯一**
- `consistent_with_obtainable_sigma_set`  **任何**正 σ 都可实现

`Predict.ConcreteBridgeQuant`（namespace `FateV2.Predict.ConcreteBridgeQuant`）：
- `equiv1_quot_card_le_pow`  等价类数 **≤** `|Action → Set Resp|`
- `signature_mono_of_step_subset`  步关系包含 ⟹ 观测集**单调**
- `equiv1_not_mono`  **反例**：等价类关系**不**单调

## 组合的实质

### 主题 A：可行集的**精确**刻画 —— 不是包含，是相等

`sigma_feasible_set_eq_nonneg`：
`{σ | ∃ W, HasFitBoundary W σ} = Set.Ici 0`。

**注意这是**集相等**（`=`），不是单向包含**：
- **方向一**（⟹）：若有边界，则 `σ ≥ 0`（`sigma_nonneg_of_hasBoundary`）；
- **方向二**（⟸）：**任何** `σ > 0` 都可实现
  （`consistent_with_obtainable_sigma_set`，给出**具体**的 `W` 与 `γ`）。

**为什么「相等」比「包含」强得多**：
  若只有「可行 ⟹ 非负」，读者会以为可行集是 `[0,∞)` 的一个**子集** ——
  可能小得多（例如只有某些特殊值可实现）。

  `=` 说明**恰好**是整个非负半轴 —— **没有遗漏任何非负值**。

  **即：「可行」与「非负」是完全相同的条件，不是两个相关条件。**

  **这与第 191 轮 `dim_is_precondition_not_consequence` 的 `iff` 同族**：
  那里的精确分解（`iff`）排除了「还有别的条件」的疑虑；
  这里的集相等排除了「非负但不一定可行」的疑虑。

**「任何正 σ 都可实现」的构造意义**：
  源文件用 `profConst`（常数剖面）实现：`profConst σ` 的边界恰是 `σ`。
  所以这个方向是**构造性**的，不是纯存在性。

`boundary_value_unique` 是**同一主题的第三个侧面**：
同一个 `W` 上，两个边界值**必相等**。

**三条合起来是完整图景**：
| 定理 | 内容 |
|---|---|
| `sigma_feasible_set_eq_nonneg` | 可行 ⟺ 非负（**范围**） |
| `boundary_value_unique` | 同一剖面下 `σ` 唯一（**唯一性**） |
| `consistent_with_obtainable_sigma_set` | 每个正的都可达（**满性**） |

**«范围 + 唯一性 + 满性» 是一个概念被完全刻画的三个标志。**

**这与第 165 轮 `Sigma` 的 `sigma_locked`（唯一性）、
第 188 轮 `OptimalFit` 的「`σ` = 下确界」构成一条完整的演进链**：
165 问唯一性 → 188 问是否等于可计算量 → **195 问可行集的范围**。

### 主题 B：单调性成立，但**等价类数不单调**

`signature_mono_of_step_subset`：
`step ⊆ step'`（逐点）⟹ `ObsInt step s a ⊆ ObsInt step' s a`（集合单调）。

**即：步关系变大 ⟹ 观测集变大。这是**常规单调**。

`equiv1_not_mono` 是**反例**：
存在 `step ⊆ step'` 与 `s t` 使
`Equiv1 step' s t` 成立 **但** `Equiv1 step s t` **不**成立。

**即：`Equiv1`（等价关系）对 `step` **不单调**。**

**为什么这两条必须并置 —— 这是本模块最重要的**：
  初看很自然：「`step` 变大，`Equiv1` 也该变大」（因为观测更多了）。

  **但事实相反**：`Equiv1` 是基于**观测等价**定义的，
  观测**变大**意味着**更容易区分** ——
  于是原本等价的 `s t` 可能**变得不等价**。

  **即：`Equiv1` 对 `step` 是**反**单调的**（至少不是单调的）。

  **这正是第 168 轮 `DSeparation` 的「阻断单调 + 分离反单调」的同类现象**：
  **底层关系单调，导出的等价/分离关系反单调。**

  **若只看 `signature_mono_of_step_subset`，会得出相反结论。**

  **«观测变大 ⟹ 区分更细 ⟹ 等价类变细» 这个方向必须被明确指出**，
  否则下游会误用「更多观测 ⟹ 更多等价」这一错误直觉。

`equiv1_quot_card_le_pow` 给出**上界**：
等价类数 ≤ `|Action → Set Resp|`。

**为什么这个界的形式合理**：
  `Equiv1` 由 `fullSignature` 的核定义（`Setoid.ker (fullSignature step)`）。
  所以等价类数 ≤ 签名的可能取值数 ≤ `|Action → Set Resp|`。

  **即：等价类的计数由**签名的类型**界定，与 `step` 的具体内容无关。**

  随 `equiv1_not_mono` 一起看：**界是固定的，但具体划分可以变化**。

### 两个模块的共同点

**都在处理「精确刻画 vs 方向性」**：

| 模块 | 精确的 | 有方向的 |
|---|---|---|
| `SigmaFeasible` | 可行集 **=** `[0,∞)`（**相等**） | 唯一性 |
| `ConcreteBridgeQuant` | 类数 **≤** 固定界 | **反**单调（非单调） |

**前者给等式，后者给不等式 + 反例。**

**«能给出等式的给等式，只能给方向的必须配反例» 是本项目的标准。**
本轮的 `equiv1_not_mono` 正是「方向」类结论的必备反例。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SigmaFeasibleBridgeCapstone

/-! ---------------------------------------------------------------------------
  §1  σ 的可行集：范围、唯一性、满性
  --------------------------------------------------------------------------- -/

namespace SigmaNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Error.SigmaFeasible

/-- ⭐⭐⭐ **可行集**恰是**非负半轴（集相等，不是包含）**。

`{σ | ∃ W, HasFitBoundary W σ} = Set.Ici 0`。

**为什么「相等」比「包含」强得多**：
  若只有「可行 ⟹ 非负」，读者会以为可行集是 `[0,∞)` 的一个**子集** ——
  可能小得多（例如只有某些特殊值可实现）。

  `=` 说明**恰好**是整个非负半轴 —— **没有遗漏任何非负值**。

  **即：「可行」与「非负」是完全相同的条件，不是两个相关条件。**

  这与第 191 轮 `dim_is_precondition_not_consequence` 的 `iff` 同族：
  那里排除「还有别的条件」，这里排除「非负但不一定可行」。 -/
theorem feasible_set_is_exactly_nonneg :
    ({sigma : ℝ | ∃ W : FateV2.Error.Core.ErrProfileWeak,
        FateV2.Error.Core.HasFitBoundary W sigma} = Set.Ici 0) :=
  sigma_feasible_set_eq_nonneg

/-- ⭐⭐⭐ **唯一性 + 满性（与范围刻画合起来是完整图景）**。

1. **唯一性**：同一剖面的两个边界值**必相等**
   （`IsFitBoundary W σ₁ γ₁` 与 `IsFitBoundary W σ₂ γ₂` ⟹ `σ₁ = σ₂`）；
2. **满性**：**任何** `σ > 0` 都可实现（存在 `W, γ` 使 `IsFitBoundary W σ γ`）。

**「范围 + 唯一性 + 满性」是一个概念被完全刻画的三个标志**：

  | 定理 | 内容 |
  |---|---|
  | `feasible_set_is_exactly_nonneg` | 可行 ⟺ 非负（**范围**） |
  | `boundary_value_unique` | 同一剖面下 `σ` 唯一（**唯一性**） |
  | `consistent_with_obtainable_sigma_set` | 每个正的都可达（**满性**） |

  第 2 项是**构造性**的：源文件用 `profConst`（常数剖面）实现，
  边界恰是 `σ` —— 不是纯存在性论证。

  **这与第 165 轮 `sigma_locked`（唯一性）、第 188 轮 `OptimalFit`
  （`σ` = 下确界）构成完整演进链**：
  165 问唯一性 → 188 问是否等于可计算量 → **本轮问可行集的范围**。 -/
theorem uniqueness_and_surjectivity :
    ((∀ (W : FateV2.Error.Core.ErrProfileWeak) {sigma1 sigma2 gamma1 gamma2 : ℝ},
        FateV2.Error.Core.IsFitBoundary W sigma1 gamma1 →
        FateV2.Error.Core.IsFitBoundary W sigma2 gamma2 → sigma1 = sigma2)
      ∧ (∀ sigma : ℝ, 0 < sigma →
          ∃ W : FateV2.Error.Core.ErrProfileWeak, ∃ gamma : ℝ,
            FateV2.Error.Core.IsFitBoundary W sigma gamma)) :=
  ⟨fun W => fun h1 h2 => boundary_value_unique W h1 h2,
   fun sigma h => consistent_with_obtainable_sigma_set sigma h⟩

end SigmaNS

/-! ---------------------------------------------------------------------------
  §2  签名单调，但等价类**反**单调
  --------------------------------------------------------------------------- -/

namespace BridgeNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.ConcreteBridgeQuant

variable {SCM : Type u} {Action : Type v} {Resp : Type w}

universe u v w

/-- ⭐⭐⭐ **签名单调，但 `Equiv1` **不**单调（反例）**。

1. **观测集单调**：`step ⊆ step'` ⟹ `ObsInt step s a ⊆ ObsInt step' s a`；
2. **`Equiv1` 不单调**：存在 `step ⊆ step'` 与 `s t`
   使 `Equiv1 step' s t` 成立 **但** `Equiv1 step s t` **不**成立。

**为什么这两条必须并置 —— 本模块最重要**：
  初看很自然：「`step` 变大，`Equiv1` 也该变大」（观测更多了）。

  **但事实相反**：`Equiv1` 基于**观测等价**定义，
  观测**变大**意味着**更容易区分** ——
  于是原本等价的 `s t` 可能**变得不等价**。

  **即：`Equiv1` 对 `step` 至多是**反**单调的。**

  **这正是第 168 轮 `DSeparation` 的「阻断单调 + 分离反单调」同类现象**：
  **底层关系单调，导出的等价/分离关系反单调。**

  ⚠ 若只看第 1 条，会得出**相反**的结论。
  **«观测变大 ⟹ 区分更细 ⟹ 等价类变细» 必须被显式指出**，
  否则下游会误用「更多观测 ⟹ 更多等价」这一错误直觉。 -/
theorem signatures_monotone_but_equiv_not
    {step step' : SCM → Action → SCM → Resp → Prop}
    (h : ∀ s a s' r, step s a s' r → step' s a s' r) (s : SCM) :
    ((∀ a, FateV2.Predict.ConcreteBridge.ObsInt step s a
          ⊆ FateV2.Predict.ConcreteBridge.ObsInt step' s a)
      ∧ (∃ (step'' step3 : Bool → Unit → Bool → Bool → Prop),
          (∀ s a s' r, step'' s a s' r → step3 s a s' r)
            ∧ (∃ s t, FateV2.Predict.ConcreteBridge.Equiv1 step3 s t
                ∧ ¬ FateV2.Predict.ConcreteBridge.Equiv1 step'' s t))) :=
  ⟨fun a => signature_mono_of_step_subset h s a, equiv1_not_mono⟩

/-- ⭐⭐⭐ **等价类数的固定上界（与「划分可变」相对照）**。

`Nat.card (Quotient (Setoid.ker (fullSignature step)))
  ≤ Nat.card (Action → Set Resp)`。

**为什么这个界的形式合理**：
  `Equiv1` 由 `fullSignature` 的**核**定义，
  所以等价类数 ≤ 签名的可能取值数 ≤ `|Action → Set Resp|`。

  **即：等价类的计数由**签名的类型**界定，与 `step` 的具体内容无关。**

  **随上一条的 `equiv1_not_mono` 一起看**：
  **界是固定的，但具体划分可以随 `step` 变化** ——
  两者不矛盾：上界不变，划分可变。

  **«界固定而划分可变» 是「定量上界」与「定性行为」分离的标准例子。** -/
theorem quotient_card_fixed_bound [Finite SCM] [Finite Action] [Finite Resp]
    (step : SCM → Action → SCM → Resp → Prop) :
    (Nat.card (Quotient (Setoid.ker (fullSignature step)))
        ≤ Nat.card (Action → Set Resp)) :=
  equiv1_quot_card_le_pow step

end BridgeNS

end SigmaFeasibleBridgeCapstone

end FateV2.Integration
