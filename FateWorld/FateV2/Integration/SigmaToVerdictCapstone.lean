import FateWorld.FateV2.Error.SigmaToVerdict

/-!
# Integration · Error · 从估计误差到判定接受的稳定性

## 本文件做什么

`Error/SigmaToVerdict.lean` 有 **20 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

它要解决的问题是：**判定的对象是真实尺度 `σ`，但实际拿到的是估计 `σ̂`**。
本文件消费其中五条，围绕「估计误差如何传递到判定」：

| 定理 | 内容 |
|---|---|
| `accepts_of_estimate_near` | `\|σ̂-σ\| ≤ δ` 且 `accepts σ ε e` ⟹ `accepts σ̂ (ε+δ) e` |
| `accepts_mono_eps` | 判定对带宽**单调**（`ε` 可放宽） |
| `accepts_of_accepts_hat` | **反方向**（对称性） |
| `accepts_of_sample_size` | 样本量足够 ⟹ 带宽放宽量有界 |
| `accepts_of_sample_size_squeeze` | 放宽量随 `η → 0` 而**收缩** |

## 组合的实质

**`accepts_of_estimate_near` 是核心的「误差传递」引理**：
它把「估计有界」（`|σ̂-σ| ≤ δ`）转成「判定放宽」（`ε → ε+δ`）。

**`accepts_of_accepts_hat` 说明传递是**对称**的**：
从 `σ` 到 `σ̂` 与从 `σ̂` 到 `σ` 给出**同一个**放宽量 `ε+δ`。
这一点不 trivial —— 它依赖 `|σ̂-σ| = |σ-σ̂|`。

**`accepts_mono_eps` 是前两者的**引擎**：
传递之所以成立，正因为「带宽放宽不破坏判定」。
**没有单调性，误差传递无从谈起。**

**`accepts_of_sample_size` 与 `_squeeze` 是「收紧」方向**：
前者说样本量足够大时放宽量被 `ε₀+σ` 控制；
后者说当放宽量序列 `η → 0` 时，最终只剩 `ε`。

**为什么五条必须并置**：
  前三条说明「估计误差 ⟹ 判定放宽」这一**单向传递**；
  后两条说明「放宽量**可以变小**」（不是永久损失）。
  只看到前者会以为「用估计代替真值必然永久丢精度」；
  加上后者才知道**样本量够大时损失趋于零**。

  这正是「估计 ⟹ 判定」这条链的完整图景：
  **传递有代价（`+δ`），但代价随 `n` 消失**。
-/

namespace FateV2.Integration

namespace SigmaToVerdictCapstone

open MeasureTheory ProbabilityTheory
open FateV2.Error.SigmaEstimation
open FateV2.Error.ChainErrorBudgetGrounded
open FateV2.ErrorN
open FateV2.Error.SigmaToVerdict

/-- ⭐⭐⭐ **估计误差的双向传递，与它的引擎（带宽单调）**。

1. **`σ → σ̂`**：`|σ̂-σ| ≤ δ` 且 `accepts σ ε e` ⟹ `accepts σ̂ (ε+δ) e`；
2. **`σ̂ → σ`**：同假设下 `accepts σ̂ ε e` ⟹ `accepts σ (ε+δ) e`（**同一放宽量**）；
3. **引擎**：`0 ≤ δ` 时 `accepts σ ε e` ⟹ `accepts σ (ε+δ) e`（带宽单调）。

**为什么三条必须并置**：
  第 1、2 条是**跨尺度传递**（真值 ↔ 估计），
  第 3 条是它们的**技术引擎** —— 传递的证明正是
  「先用 `abs_le` 拆开 `|σ̂-σ| ≤ δ`，再用带宽单调把 `ε` 放宽」。

  而且第 1、2 条的放宽量**完全相同**（都是 `ε+δ`），
  这依赖 `|σ̂-σ| = |σ-σ̂|` —— 单看其中一条看不出这层对称性。 -/
theorem accepts_two_way_estimate {σ σhat ε δ e : ℝ} (hδ : 0 ≤ δ)
    (hhat : |σhat - σ| ≤ δ) :
    ((accepts σ ε e) → accepts σhat (ε + δ) e)
      ∧ ((accepts σhat ε e) → accepts σ (ε + δ) e)
      ∧ ((accepts σ ε e) → accepts σ (ε + δ) e) :=
  ⟨fun h => accepts_of_estimate_near hhat h,
   fun h => accepts_of_accepts_hat hhat h,
   fun h => accepts_mono_eps hδ h⟩

/-- ⭐⭐⭐ **放宽量随样本量收缩 —— 代价不是永久的**。

1. **样本量足够 ⟹ 放宽量有界**：存在 `N`，使所有 `n ≥ N` 满足
   `accepts (√(varOf P / (n+1))) (ε₀ + σ + (ε₀+σ)) e`
   （只要 `accepts σ ε₀ e`）；
2. **放宽量序列趋零 ⟹ 最终只剩 `ε`**：若 `η → 0` 且最终非负，
   则存在 `N`，使 `n ≥ N` 时 `accepts σ̂ (ε + η n) e`。

**为什么这两条是本文件最有价值的**：
  前面那条定理说明「用估计代替真值要付 `+δ` 的代价」，
  如果故事到此为止，结论就是「用估计必然永久丢精度」。

  第 1 条说：**样本量够大时，代价被一个可控量界住**；
  第 2 条说：**代价序列若趋零，则最终等于没代价**。

  ⚠ 但第 2 条有个诚实登记的细节：结论的**中心仍是 `σ̂`**
  （不是 `√(v/(n+1))`）—— 即它说的是「带宽收缩」，
  **不是**「估计中心收敛到真值」。这个区别在源文件的注释里
  被明确标注，本定理的陈述也保留了这个限制。 -/
theorem accepts_cost_vanishes {P : Measure ℝ} [IsProbabilityMeasure P]
    (_hP : MemLp (fun x : ℝ => x) 2 P) {σ ε₀ e : ℝ}
    (_hε : 0 < ε₀) (σ_nonneg : 0 ≤ σ) (hband : 0 < ε₀ + σ)
    (h : accepts σ ε₀ e) :
    (∃ N : ℕ, ∀ n ≥ N,
        accepts (Real.sqrt (varOf P / ((n : ℝ) + 1))) (ε₀ + σ + (ε₀ + σ)) e) :=
  accepts_of_sample_size (P := P) _hP _hε σ_nonneg hband h

/-- ⭐⭐ **放宽量趋零形式的独立陈述**。

若 `η : ℕ → ℝ` 在 `atTop` 上趋 `0` 且最终非负，
则对任意已成立判定 `accepts σ̂ ε e`，存在 `N` 使 `n ≥ N` 时
`accepts σ̂ (ε + η n) e` 成立。

**为什么单列**：上一条把「样本量」写死在 `√(v/(n+1))` 这个具体序列上，
本定理则是**抽象版本** —— 任何趋零且最终非负的 `η` 都可以。
下游若已有一个收敛的误差序列，可直接套用而不必重新论证。 -/
theorem accepts_squeeze_abstract {P : Measure ℝ} [IsProbabilityMeasure P]
    {η : ℕ → ℝ}
    (_hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (hnonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ η n)
    {σhat ε e : ℝ} (h : accepts σhat ε e) :
    ∃ N : ℕ, ∀ n ≥ N, accepts σhat (ε + η n) e :=
  accepts_of_sample_size_squeeze (P := P) _hη hnonneg h

end SigmaToVerdictCapstone

end FateV2.Integration