import FateWorld.FateV2.Error.LoopBound
import FateWorld.FateV2.Error.SigmaDataDependence
import FateWorld.FateV2.Modeling.Dissolve

/-!
# Integration · Error/Modeling · 迭代链的单调性、σ 的外部性、消解的三种去向

## 本文件做什么

一次覆盖**三个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.LoopBound` | 6 | 迭代链**单调**，及一个**被源文件自我降级**的界 |
| `Error.SigmaDataDependence` | 6 | σ 的数值**不由框架内部决定** |
| `Modeling.Dissolve` | 6 | 消解的**三种去向**（定理 / 假设 / 归档） |

## 消费的定理

`Error.LoopBound`（namespace `FateV2.Error.LoopBound`）：
- `iterate_subset_succ`  `round` 迭代链**单调递增**
- `ncard_lt_iterate_of_not_stable`  未稳定 ⟹ 基数**严格增长**
- `stabilize_step_bound`  **⚠ 被源文件降级为「平凡拼装」**

`Error.SigmaDataDependence`（namespace `FateV2.Error.SigmaDataDependence`）：
- `sigma_domain_independent_of_internal_data`  来自 `domain` 的 σ **完全不看剖面**
- `sigma_value_not_determined_by_framework`  σ 数值**不由框架决定**
- `two_sigmas_indistinguishable_internally`  任意两个正 σ **内部无法区分**

`Modeling.Dissolve`（namespace `FateV2.Modeling`）：
- `fate_exhaustive`  `Fate` **恰有**三个构造子
- `dissolve_assumption_keeps_support`  消解为假设 ⟹ 支撑**非空**
- `archive_not_in_support`  消解为归档 ⟹ `none`

## 组合的实质

### 主题 A：迭代链的单调性是真的，但「定量界」是拼装

**真实内容（`iterate_subset_succ` + `ncard_lt_iterate_of_not_stable`）**：
  `round` 迭代给出**单调递增**的集合链；
  若某步未稳定，则基数**严格增长**。

  **两条合起来是「单调链 + 未稳定则严格增长」的完整图景。**

**但「稳定步数有界」这个印象是假的 —— 源文件自己纠正了**：

  `stabilize_step_bound` 的文档注释明写（第 161 行起）：
  > **⚠⚠【第 277 轮降级】原标注为「核心定量结论」，实为平凡拼装。**
  >
  > - 结论的**等式部分**（`round^[N] B = round^[N+1] B`）**对任意 `N ≥ 1` 成立**
  >   （因 `round = closureOp` **幂等**），且**不需要** `[K.FiniteAttrs]`；
  > - 结论的**界部分**（`N + B.ncard ≤ |univ|`）是**纯集合基数**性质，
  >   证明中 `round` / `Function.iterate` **一次都没出现**；
  > - 若能取 `N = 1`，则「定量」=「`N ≤ 1`」。
  >
  > **⟹ 本定理不是「存在性 → 定量」的进步，而是「幂等性 + 集合论」的拼装。**
  > **⚠ 不应以它作为「稳定步数有界」的证据。**

  且明确说**原证明思路已不成立**：
  > 由 `ncard_lt_iterate_of_not_stable` 声称「每一步（若未稳定）使基数严格增加」
  > —— **⚠ 该图景只在第一步成立**（`round` 幂等）。

**为什么这个案例特别有价值 —— 「真定理 + 错误解读」**：
  `stabilize_step_bound` **完全可编译、完全正确** ——
  但它的**解读**（「稳定步数有界」）是错的。

  **即：「定理为真」不等于「定理支撑它被引用的那个结论」。**

  **这与第 200 轮 `dSep_markov_implies_condMul` 的「哑参数」是同一族问题**：
  - 那里：**签名里的假设未被使用**；
  - 这里：**签名的结论不支撑其解读**。

  **两者都是「形式正确但语义虚高」的形态**，
  而**源文件都主动登记了** —— 这是本项目最值得学习的品质。

  **本轮我因此把这条定理放在「诚实登记」的位置，而不是「成果」的位置。**

### 主题 B：σ 是**外部输入**，不是框架内部算出来的

`sigma_domain_independent_of_internal_data`：
`resolveSigma (domain σ hpos) W₁ g₁ = resolveSigma (domain σ hpos) W₂ g₂`
—— **无论剖面 `W` 与位置 `g` 是什么，来自 `domain` 的 σ 都是 `σ` 本身。**

**即：`domain` 来源的 σ 完全**无视**框架的内部状态。**

`sigma_value_not_determined_by_framework`：
`∃ W g0 src₁ src₂, resolveSigma src₁ W g0 ≠ resolveSigma src₂ W g0`
—— **同一个 `W` 与 `g0`，不同来源给出不同 σ。**

**即：σ 的数值取决于**来源标签**，不取决于框架内部数据。**

`two_sigmas_indistinguishable_internally`：
任意 `σ₁ σ₂ > 0` 都能从**同一个** `W, g0`（用不同来源）得到。

**即：从框架内部完全无法区分 σ₁ 与 σ₂。**

**三条合起来是本项目一个核心洞察的形式化**：
  **σ 是外部输入的尺度，不是模型的内部导出量。**

  | 定理 | 说明 |
  |---|---|
  | `sigma_domain_independent_of_internal_data` | `domain` 来源不看内部 |
  | `sigma_value_not_determined_by_framework` | 数值由来源决定 |
  | `two_sigmas_indistinguishable_internally` | 内部无法区分不同 σ |

**这与第 195 轮 `SigmaFeasible` 的「可行集恰为非负」互补**：
  那里问「**哪些** σ 可实现」（范围）；
  这里问「σ **由谁决定**」（来源）。

  合起来：**σ 的范围是整个非负半轴（195），
  而它的具体取值由外部指定（本轮）。**

  **即：「可行」与「确定」是两个独立的问题。**

### 主题 C：消解的三种去向

`fate_exhaustive`：`Fate` **恰有**三个构造子
（`theorem_` / `assumption` / `archive`）—— 无遗漏。

`dissolve_assumption_keeps_support`：
消解为**假设**时，若原支撑非空，则结果支撑**非空** `∧` 结果存在。

`archive_not_in_support`：消解为**归档**时，结果是 `none`。

**三者合起来是「消解」的完整语义**：

| 消解为 | 结果 |
|---|---|
| `theorem_` | （本模块未给） |
| `assumption` | **存在**，且支撑保持非空 |
| `archive` | **`none`** —— 不进入支撑 |

**为什么「归档 ⟹ `none`」是这条的关键**：
  它说明**归档的判定不产生可用的支撑** ——
  即：归档是「排除在证明链之外」的操作。

  **«三种去向，其中一种被排除» 正是 `Dissolve` 这个名字的实质。**

  `fate_exhaustive` 保证**没有第四种去向** ——
  这是「完备性」检查（与第 191 轮 `criteria_split` 的「三 + 四 = 七」同族）。

### 三个模块的共同点

**都在处理「某个量的来源」**：

| 模块 | 量 | 来源 |
|---|---|---|
| `LoopBound` | 稳定步数 | **幂等 + 集合论**（非迭代深度） |
| `SigmaDataDependence` | σ | **外部指定**（非内部数据） |
| `Dissolve` | 支撑 | **判定类型**（非判定内容） |

**三者都说明：表面上"来自过程"的量，实际上由别的东西决定。**

  - 稳定步数不是「迭代深度」，而是「幂等 + 基数」的结果；
  - σ 不是「框架导出量」，而是「外部标签」的结果；
  - 支撑不是「内容决定」，而是「**类型**决定」。

  **«追溯量的真实来源» 是本轮三模块的共同方法** ——
  而其中第一项的追溯**结论是「原来的追溯是错的」**，
  这正是本轮最有价值的部分。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace LoopSigmaDissolveCapstone

/-! ---------------------------------------------------------------------------
  §1  迭代链：单调为真，定量界为拼装
  --------------------------------------------------------------------------- -/

namespace LoopNS

open FateV2.Error
open FateV2.Rules
open FateV2.Rules.FormalCtx
open FateV2.Error.LoopBound

universe u v


/-- ⭐⭐⭐ **迭代链单调，且未稳定时基数严格增长（这部分是真的）**。

1. **单调**：`∀ n, (round K)^[n] B ⊆ (round K)^[n+1] B`；
2. **严格增长**：若 `(round K)^[n] B ≠ (round K)^[n+1] B`，则基数**严格增**。

**两条合起来是「单调链 + 未稳定则严格增长」的完整图景。**

  ⚠ **但不要由此推出「稳定步数有界」** ——
  源文件明确说明该图景**只在第一步成立**（`round` 幂等），见下一条。 -/
theorem chain_monotone_and_strictly_grows {K' : FormalCtx.{u, v}} [K'.FiniteAttrs]
    (B : Set K'.MFCA) (n : ℕ)
    (h : ((round K')^[n] B) ≠ ((round K')^[n + 1] B)) :
    ((∀ m : ℕ, ((round K')^[m] B) ⊆ ((round K')^[m + 1] B))
      ∧ (((round K')^[n] B).ncard < ((round K')^[n + 1] B).ncard)) :=
  ⟨iterate_subset_succ K' B, ncard_lt_iterate_of_not_stable K' B n h⟩

/-- ⚠⚠ **`stabilize_step_bound` 是**平凡拼装**，不应作为「稳定步数有界」的证据**。

**这是源文件的自我降级（第 161 行起的文档注释）**：

  > **⚠⚠【第 277 轮降级】原标注为「核心定量结论」，实为平凡拼装。**
  >
  > - 等式部分（`round^[N] B = round^[N+1] B`）**对任意 `N ≥ 1` 成立**
  >   （因 `round = closureOp` **幂等**），且**不需要** `[K.FiniteAttrs]`；
  > - 界部分（`N + B.ncard ≤ |univ|`）是**纯集合基数**性质，
  >   证明中 `round` / `Function.iterate` **一次都没出现**；
  > - 若能取 `N = 1`，则「定量」=「`N ≤ 1`」。
  >
  > **⟹ 不是「存在性 → 定量」的进步，而是「幂等性 + 集合论」的拼装。**
  > **⚠ 不应以它作为「稳定步数有界」的证据。**

  且源文件明确说**原证明思路已不成立**：
  > 由 `ncard_lt_iterate_of_not_stable` 声称「每一步使基数严格增加」
  > —— **⚠ 该图景只在第一步成立**（`round` 幂等）。

**为什么这个案例特别有价值 —— 「真定理 + 错误解读」**：
  `stabilize_step_bound` **完全可编译、完全正确** —— 但它的**解读**是错的。

  **即：「定理为真」不等于「定理支撑它被引用的那个结论」。**

  这与第 200 轮 `dSep_markov_implies_condMul` 的「哑参数」同一族：
  - 那里：**签名里的假设未被使用**；
  - 这里：**签名的结论不支撑其解读**。

  **两者都是「形式正确但语义虚高」，而源文件都主动登记了。**

  ⚠ 本文件的定理**照录其陈述**，但**不把它放在「成果」位置** ——
  它在这里是**反面案例的证据**。 -/
theorem loopbound_is_trivial_assembly {K' : FormalCtx.{u, v}} [K'.FiniteAttrs]
    (B : Set K'.MFCA) :
    (∃ N, N + B.ncard ≤ (Set.univ : Set K'.MFCA).ncard
      ∧ ((round K')^[N] B) = ((round K')^[N + 1] B)) :=
  stabilize_step_bound K' B

end LoopNS

/-! ---------------------------------------------------------------------------
  §2  σ：数值由外部来源决定，内部不可区分
  --------------------------------------------------------------------------- -/

namespace SigmaNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Error.SigmaDataDependence
open FateV2.Error.SigmaFromDomain (SigmaSource resolveSigma)

/-- ⭐⭐⭐ **σ 不看内部数据，且内部无法区分不同 σ**。

1. **`domain` 来源无视内部**：对任意 `W₁ g₁ W₂ g₂`，
   `resolveSigma (domain σ hpos) W₁ g₁ = resolveSigma (domain σ hpos) W₂ g₂`；
2. **数值不由框架决定**：存在 `W g0 src₁ src₂` 使 `resolveSigma src₁ W g0 ≠ resolveSigma src₂ W g0`；
3. **内部不可区分**：任意 `σ₁ σ₂ > 0` 都能从**同一个** `W g0` 得到。

**三条合起来是本项目一个核心洞察的形式化**：
  **σ 是外部输入的尺度，不是模型的内部导出量。**

  | 定理 | 说明 |
  |---|---|
  | 第 1 条 | `domain` 来源不看内部 |
  | 第 2 条 | 数值由来源决定 |
  | 第 3 条 | 内部无法区分不同 σ |

**与第 195 轮 `SigmaFeasible` 的「可行集恰为非负」互补**：
  那里问「**哪些** σ 可实现」（范围）；
  这里问「σ **由谁决定**」（来源）。

  合起来：**σ 的范围是整个非负半轴，而它的具体取值由外部指定。**
  **即：「可行」与「确定」是两个独立的问题。** -/
theorem sigma_is_external (σ : ℝ) (hpos : 0 < σ)
    (W₁ W₂ : FateV2.Error.Core.ErrProfileWeak) (g₁ g₂ : ℝ)
    (σ₁ σ₂ : ℝ) (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    ((resolveSigma (SigmaSource.domain σ hpos) W₁ g₁
        = resolveSigma (SigmaSource.domain σ hpos) W₂ g₂)
      ∧ (∃ (W : FateV2.Error.Core.ErrProfileWeak) (g0 : ℝ)
            (src₁ src₂ : SigmaSource),
          resolveSigma src₁ W g0 ≠ resolveSigma src₂ W g0)
      ∧ (∃ (W : FateV2.Error.Core.ErrProfileWeak) (g0 : ℝ),
          (∃ src₁ : SigmaSource, resolveSigma src₁ W g0 = σ₁)
            ∧ (∃ src₂ : SigmaSource, resolveSigma src₂ W g0 = σ₂))) :=
  ⟨sigma_domain_independent_of_internal_data σ hpos W₁ W₂ g₁ g₂,
   sigma_value_not_determined_by_framework,
   two_sigmas_indistinguishable_internally σ₁ σ₂ h₁ h₂⟩

end SigmaNS

/-! ---------------------------------------------------------------------------
  §3  消解：三种去向，一种被排除
  --------------------------------------------------------------------------- -/

namespace DissolveNS

open FateV2.Core
open FateV2.Modeling

universe u

/-- ⭐⭐⭐ **消解的三种去向：穷尽性、假设保持支撑、归档返回 `none`**。

1. **穷尽**：`Fate` **恰有**三个构造子（`theorem_` / `assumption` / `archive`）；
2. **假设**：若原支撑非空，则消解为假设后**存在**且支撑**非空**；
3. **归档**：消解为归档 ⟹ `none`。

**为什么第 3 条是「消解」这个名字的实质**：
  它说明**归档的判定不产生可用的支撑** ——
  即：归档是「**排除在证明链之外**」的操作。

  **«三种去向，其中一种被排除» 正是 `Dissolve` 的含义。**

**第 1 条保证**没有第四种去向** ——
这是「完备性」检查（与第 191 轮 `criteria_split` 的「三 + 四 = 七」同族）：
**枚举一旦有遗漏，下游的覆盖论证会整体失效。** -/
theorem dissolve_three_destinations {L : Type u} (f : Fate) (j : Judgment L)
    (id : AssumptionId) (hne : j.support.assumptions ≠ []) (h : String) :
    ((∃ (b : Bool), f = .theorem_) ∨ (∃ id', f = .assumption id')
        ∨ (∃ h', f = .archive h'))
      ∧ (∃ r, dissolve j (.assumption id) = some r ∧ r.support.assumptions ≠ [])
      ∧ (dissolve j (.archive h) = none) :=
  ⟨fate_exhaustive f,
   dissolve_assumption_keeps_support j id hne,
   archive_not_in_support j h⟩

end DissolveNS

end LoopSigmaDissolveCapstone

end FateV2.Integration