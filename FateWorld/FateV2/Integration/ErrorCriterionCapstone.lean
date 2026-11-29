import FateWorld.FateV2.Error.ErrorCriterion

/-!
# Integration · Error · 误差合格判据的四种刻画

## 本文件做什么

`Error/ErrorCriterion.lean` 有 **19 条真实定理**、被 **4 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中六条，围绕「**同一个判据的多种等价刻画**」：

| 刻画 | 定理 | 形式 |
|---|---|---|
| 集合 | `errorAcceptable_iff_mem_Icc` | `ε ∈ Icc (σ/2) (2σ)` |
| 分量 | `lower` | `σ/2 ≤ ε` |
| 比值 | `iff_ratio` | `1/2 ≤ ε/σ ≤ 2` |
| 下闭 | `downward_closed` | 对 `ε` 单调 |
| 自合格 | `self_acceptable` | `σ` 合格于自身 |
| 伸缩 | `scale_invariant` | 对 `(ε,σ)` 同乘 `c>0` 不变 |

## 组合的实质

**四种刻画是同一判据的不同「接口」**：

- **集合形式**适合作前提（`∈ Icc` 可直接被 `simp`/`omega` 消费）
- **分量形式**适合拆解（`h.1`/`h.2`）
- **比值形式**适合**无量纲**论证（在 `σ > 0` 时把判据化成 `[1/2, 2]` 区间）

**下闭性 + 自合格性**是判据作为「区间」的两个结构事实：
`self_acceptable` 说明区间**非空**（`σ` 自己在里面），
`downward_closed` 说明它的**下界一侧是封闭的**。

**伸缩不变性是最强的一条**：它说明判据**不含绝对尺度** ——
这正是「同阶误差」这一概念的形式化。没有它，判据说不出「相对」含义。

**为什么必须组合**：单看集合形式不知道怎么做无量纲推理；
单看比值形式不知道 `σ = 0` 时怎么办（`iff_ratio` 要求 `σ > 0`）；
单看伸缩性不知道判据的具体形状。
六条一起才构成「判据是什么」的完整答案。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ErrorCriterionCapstone

open FateV2.Error
open FateV2.Error.ErrorCriterion

/-- ⭐⭐⭐ **判据的三种等价刻画并置**。

在 `σ > 0` 时，以下三者**等价**：
1. `ErrorAcceptable_iff_mem_Icc`：`ε ∈ Icc (σ/2) (2σ)`（集合形式）；
2. `ErrorAcceptable ε σ` 的两个分量：`σ/2 ≤ ε` 且 `ε ≤ 2σ`（分量形式）；
3. `1/2 ≤ ε/σ ≤ 2`（比值形式，**无量纲**）。

**为什么必须并置**：三种形式各有适用场景 ——
集合形式喂给 `simp`/`omega`，分量形式用来拆 `h.1`/`h.2`，
比值形式把判据化成**与尺度无关**的 `[1/2, 2]`。
只引任一种都会在别的场景里卡住；并置后下游可按语境切换。

**注意比值形式的前提 `hσ : 0 < σ`**：这是三种刻画中**唯一**带额外
假设的一个，缺了它除法无意义。这一点在分开引用时极易漏掉。 -/
theorem criterion_three_forms (ε σ : ℝ) (hσ : 0 < σ) :
    (ErrorAcceptable ε σ ↔ ε ∈ Set.Icc (σ / 2) (2 * σ))
      ∧ (ErrorAcceptable ε σ → (σ / 2 ≤ ε ∧ ε ≤ 2 * σ))
      ∧ (ErrorAcceptable ε σ ↔ (1 / 2 : ℝ) ≤ ε / σ ∧ ε / σ ≤ 2) :=
  ⟨errorAcceptable_iff_mem_Icc ε σ,
   fun h => ⟨lower h, upper h⟩,
   iff_ratio hσ⟩

/-- ⭐⭐ **判据区间的非空性与下闭性**。

1. `0 ≤ σ` 时 `σ` 自身合格（`self_acceptable`，区间**非空**）；
2. 合格集对 `ε` **下闭**（`downward_closed`：`ε` 合格且 `ε' ≤ ε`
   且 `σ/2 ≤ ε'` 时，`ε'` 也合格）。

**为什么并置**：这两条共同说明「合格集是一个**含 σ 的、下侧封闭的区间**」。
只给非空性不知道区间形状；只给下闭性不知道它是否为空。
并置后「区间」这一几何直观在库内成立。

**注意下闭性的条件**：`downward_closed` 需要 `σ/2 ≤ ε'` ——
它**不是**「`ε' ≤ ε` 就合格」，还要求 `ε'` 不低于下界。
这个细节是「下闭」与「随便缩小都行」的分界。 -/
theorem criterion_interval_properties (σ : ℝ) (hσ : 0 ≤ σ) :
    ErrorAcceptable σ σ
      ∧ (∀ ε ε', ErrorAcceptable ε σ → σ / 2 ≤ ε' → ε' ≤ ε → ErrorAcceptable ε' σ) :=
  ⟨self_acceptable hσ, downward_closed (σ := σ)⟩

/-- ⭐⭐⭐ **判据的伸缩不变性 —— 「同阶」的形式化**。

对 `c > 0`：`ErrorAcceptable (c·ε) (c·σ) ↔ ErrorAcceptable ε σ`。

**为什么这条最重要**：它是判据**不含绝对尺度**的精确陈述 ——
把误差与基准**同时**放大或缩小，合格性不变。
这正是「**同阶**」这一概念在库内的形式化落点。

**它与前两条的关系**：非空性/下闭性只描述**单个** `σ` 下的区间形状，
伸缩性则描述**不同 `σ` 之间**的关系。三者合起来才是
「判据是一个尺度无关的区间型阈值」的完整刻画。

**⚠ 条件 `hc : 0 < c` 不可省**：`c = 0` 时两边都退化，
`c < 0` 时不等号翻转，只有 `c > 0` 才保持结构。 -/
theorem criterion_scale_invariant (ε σ : ℝ) :
    ∀ c : ℝ, 0 < c → (ErrorAcceptable (c * ε) (c * σ) ↔ ErrorAcceptable ε σ) :=
  fun c hc => scale_invariant hc

end ErrorCriterionCapstone

end FateV2.Integration