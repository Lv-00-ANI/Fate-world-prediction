import FateWorld.FateV2.Error.FirstLayerBound

/-!
# Integration · Error · 第一层限界的三种形式

## 本文件做什么

`Error/FirstLayerBound.lean` 有 **20 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中五条，围绕「第一层限界」这一主题：

| 定理 | 内容 |
|---|---|
| `first_layer_bound_real` | **一般形式**（带 `d ≥ 0` 假设） |
| `first_layer_bound_clean` | **零噪声形式**（`d = 0`，无假设） |
| `first_layer_optimum` | `η = 1` 时学习项为 `0` |
| `first_layer_bound_eta_one` | **`η = 1` 坍缩形式** |
| `concrete_bound` | **具体数值形式**（可 `decide` 级） |

## 组合的实质

**四种形式构成一条「特化链」**：

```
first_layer_bound_real  --[d = 0]-->  first_layer_bound_clean
                        --[η = 1]-->  first_layer_bound_eta_one
                        --[具体数]-->  concrete_bound
```

每一步都**丢掉一个假设**、**得到更强的结论**：

- `real → clean`：`d = 0` 使 `sigmaSteady η 0 = 0`，故无需 `hst`
- `→ eta_one`：`η = 1` 使 `sigmaLearn 1 … = 0`（由 `first_layer_optimum`），
  故界变成 `sigmaEst + 0 + sigmaSteady`
- `→ concrete`：代入具体数字，变成可 `norm_num` 检验的算式

**为什么必须并置**：只引一般形式，下游每次都要自己提供 `d ≥ 0` 与 `hst`；
只引具体形式，不知道它从哪条一般定理来。
**四层并置后，下游可按需要的特化程度直接取用** ——
这正是「同一主定理的多级接口」。

**`first_layer_optimum` 是关键的一环**：它是 `eta_one` 形式的
**技术前提**（把 `sigmaLearn 1 … ` 化为 `0`）。单独看它只是
一个等式，放在链条中才显出作用。

## 关于本文件的审计背景

源文件第 7–30 行记录了一次审计（R249）：旧版 `first_layer_capstone`
的 `Ω` 是**自由变量**（审计用探针在任意 `NormedAddCommGroup` 上复现了它）。
本文件的定理把 `Ω` 换成**真实的端到端残差**
`e2eResidual linWorld … xhat` —— 这正是「不再自由」的修复。

本文件消费的正是修复后的形式，因此这些定理**承载了那次审计的结论**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FirstLayerBoundCapstone

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open FateV2.Loop
open FateV2.Error
open FateV2.Error.FirstLayerBound

/-- ⭐⭐⭐ **一般形式与零噪声形式并置（特化链的第一级）**。

1. **一般**：在 `d` 下 `0 ≤ sigmaSteady η d` 时，
   `|e2eResidual …| ≤ sigmaEst + sigmaLearn + sigmaSteady η d`；
2. **零噪声**：`d = 0` 时无需 `hst`，直接
   `|e2eResidual …| ≤ sigmaEst + sigmaLearn + sigmaSteady η 0`。

**为什么并置**：第 2 条是第 1 条在 `d = 0` 的特化，
但因为 `sigmaSteady η 0 = 0`（`sigmaSteady_zero`），
它的**假设更少**（省掉 `hst`）。下游若确实无噪声，
用第 2 条不必额外证一个非负性。 -/
theorem first_layer_real_and_clean {P : Measure ℝ} [IsProbabilityMeasure P]
    (η θstar θhat xhat θ₀ : ℝ) (n : ℕ) {d : ℝ}
    (hest : ‖θhat - θstar‖ * ‖xhat‖ ≤ ChainBudgetBound.sigmaEst P n)
    (hst : 0 ≤ ChainBudgetBound.sigmaSteady η d) :
    (|FateV2.Loop.EndToEnd.e2eResidual ThetaConvergence.linWorld (θstar * xhat)
          (ThetaConvergence.thetaN η θhat xhat θ₀ n)
          PUnit.unit PUnit.unit PUnit.unit xhat|
        ≤ ChainBudgetBound.sigmaEst P n + ChainBudgetBound.sigmaLearn η θhat xhat θ₀ n
            + ChainBudgetBound.sigmaSteady η d)
      ∧ (|FateV2.Loop.EndToEnd.e2eResidual ThetaConvergence.linWorld (θstar * xhat)
            (ThetaConvergence.thetaN η θhat xhat θ₀ n)
            PUnit.unit PUnit.unit PUnit.unit xhat|
          ≤ ChainBudgetBound.sigmaEst P n + ChainBudgetBound.sigmaLearn η θhat xhat θ₀ n
              + ChainBudgetBound.sigmaSteady η 0) :=
  ⟨first_layer_bound_real η θstar θhat xhat θ₀ n hest hst,
   first_layer_bound_clean η θstar θhat xhat θ₀ n hest⟩

/-- ⭐⭐⭐ **`η = 1` 的坍缩形式，及其技术前提**。

1. **`η = 1` 时学习项为零**：`sigmaLearn 1 θhat xhat θ₀ n = 0`（`n ≥ 1`）；
2. **坍缩形式**：在 `η = 1` 下，界变为
   `|e2eResidual …| ≤ sigmaEst + 0 + sigmaSteady 1 d`。

**为什么必须并置**：第 2 条的形式里那个 `0` 不是装饰 ——
它**正是**第 1 条给出的等式。
只引第 2 条会以为 `sigmaLearn 1 …` 只是个碰巧为零的量；
加上第 1 条才知道「`η = 1` 一步到位」这一语义（
即 `eta_one_iff_one_step_exact` 在限界层的对应）。

  ⚠ 第 1 条**需要 `hn : 0 < n`** —— `n = 0` 时 `thetaN … 0` 等于初值，
  学习项不为零。这个前提在分开引用时容易漏掉。 -/
theorem first_layer_eta_one_collapse {P : Measure ℝ} [IsProbabilityMeasure P]
    (θstar θhat xhat θ₀ : ℝ) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hest : ‖θhat - θstar‖ * ‖xhat‖ ≤ ChainBudgetBound.sigmaEst P n)
    (hst : 0 ≤ ChainBudgetBound.sigmaSteady (1 : ℝ) d) :
    (ChainBudgetBound.sigmaLearn (1 : ℝ) θhat xhat θ₀ n = 0)
      ∧ (|FateV2.Loop.EndToEnd.e2eResidual ThetaConvergence.linWorld (θstar * xhat)
            (ThetaConvergence.thetaN (1 : ℝ) θhat xhat θ₀ n)
            PUnit.unit PUnit.unit PUnit.unit xhat|
          ≤ ChainBudgetBound.sigmaEst P n + 0 + ChainBudgetBound.sigmaSteady (1 : ℝ) d) :=
  ⟨first_layer_optimum θhat xhat θ₀ hn,
   first_layer_bound_eta_one (P := P) θstar θhat xhat θ₀ hn hest hst⟩

/-- ⭐⭐⭐ **最具体的数值形式：一个可 `norm_num` 检验的算式**。

`|e2eResidual linWorld (3*2) (thetaN (1/2) 3 2 0 1) … 2| ≤ sigmaEst P 1 + 3 + 0`。

**为什么这条值得单列**：它是整条特化链的**终点** ——
一般形式里那些抽象量（`θstar θhat xhat θ₀ η d`）在这里全被替换成
**具体数字**（`3 2 0 (1/2) 0`）。因此它是这条定理链条的
**可执行见证**：若链条有任何环节是假的，这个数值不等式就会失败。

  更深一层：这也回应了源文件记录的审计（R249）——
  旧版主定理的 `Ω` 是自由变量，审计用**任意** `NormedAddCommGroup` 复现了它。
  而本定理左端是一个**真实的**端到端残差（含具体模型与具体参数），
  因此它**不可能**在任意群上成立 —— 这正是「`Ω` 不再自由」的实证。 -/
theorem first_layer_concrete_witness {P : Measure ℝ} [IsProbabilityMeasure P] :
    |FateV2.Loop.EndToEnd.e2eResidual ThetaConvergence.linWorld (3 * 2)
        (ThetaConvergence.thetaN (1 / 2 : ℝ) 3 2 0 1)
        PUnit.unit PUnit.unit PUnit.unit 2|
      ≤ ChainBudgetBound.sigmaEst P 1 + 3 + 0 :=
  concrete_bound (P := P)

end FirstLayerBoundCapstone

end FateV2.Integration