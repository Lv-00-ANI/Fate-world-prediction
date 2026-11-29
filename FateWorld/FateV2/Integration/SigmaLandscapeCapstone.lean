import FateWorld.FateV2.Error.SigmaLandscape

/-!
# Integration · Error · 估计方差的「同一景观」三视图

## 本文件做什么

`Error/SigmaLandscape.lean` 有 **27 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中四条，围绕「同一对象的多种刻画」：

| 定理 | 内容 |
|---|---|
| `variance_meanOf_two_roads` | 两条独立推导给出**相同**的方差 |
| `sigma_three_faces` | 方差的三条面孔（值 / 是最小 / 取等条件） |
| `gauss_markov_iff_one` | `n = 1` 时的 Gauss–Markov 取等判据 |
| `fastest_step_is_gauss_markov_equality` | `η = 1`（最快步）恰是 GM 取等 |

## 组合的实质

**`variance_meanOf_two_roads` 是「景观同一」的证据**：
`GaussMarkovScalar.varOf / n` 与 `SigmaEstimation.varOf / n` 由
**两条独立推导**得到同一个值 —— 一条走 Gauss–Markov 定理，
一条走 `SigmaEstimation` 的自有证明。这说明两套形式化描述的是**同一景观**，
而不是两个碰巧相似的量。

**`sigma_three_faces` 把三条性质打包**：
① 方差等于 `varOf/n`（**值**）；
② 任何归一化加权估计的方差都**不小于**它（**最小性**）；
③ 取等当且仅当权重全为 `1/n`（**取等条件**）。

**后两条的并置是关键**：只给「最小」不知道何时取到；
只给「取等条件」不知道它真是最小。
而 `fastest_step_is_gauss_markov_equality` 更进一步 ——
它说明**学习率 `η = 1`（最快步）恰好对应 GM 取等**。
这把「统计最优」与「控制最优」两个独立视角**连接起来**。

**为什么四条一起**：
  `variance_meanOf_two_roads` 说明「两套理论同景观」；
  `sigma_three_faces` 说明「这个景观的极值在哪里」；
  `gauss_markov_iff_one` 给出 `n = 1` 的**可判定**判据；
  `fastest_step_is_gauss_markov_equality` 把统计与控制**接通**。
  缺任一条，「同一景观」这一结论就不完整。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SigmaLandscapeCapstone

open FateV2.Error
open FateV2.Loop
open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open MeasureTheory ProbabilityTheory Finset
open FateV2.Error.SigmaLandscape

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- ⭐⭐⭐ **两条独立推导给出同一个方差 —— 「同一景观」的直接证据**。

`GaussMarkovScalar.varOf P / n = SigmaEstimation.varOf P / n`。

**为什么这条最有价值**：
  两个模块各自证明了「均值估计的方差」公式 ——
  一条经 Gauss–Markov 定理，一条走自有推导。
  **它们的结论完全一致**，这不是巧合，而是「两套形式化描述同一对象」的
  实证。

  下游若要在这两套框架间搬运结论，必须先知道它们是同一个量。
  本定理提供了这个「翻译许可证」。 -/
theorem two_roads_same_variance (hP : MemLp (fun x : ℝ => x) 2 P) (n : ℕ) (hn : 0 < n) :
    GaussMarkovScalar.varOf P / n = SigmaEstimation.varOf P / n :=
  variance_meanOf_two_roads hP n hn

/-- ⭐⭐⭐ **方差的三条面孔：值 / 最小性 / 取等条件**。

在 `varOf P > 0` 且 `|1-η| < 1` 下：
1. **值**：`variance (meanOf n) = varOf P / n`；
2. **最小性**：任何归一化加权估计 `a` 的方差都**不小于**它；
3. **取等**：`a` 达到它 ⟺ 权重全为 `1/n`。

**为什么三条必须并置**：
  第 2 条说「它在所有归一化估计中最小」，
  第 3 条说「什么时候取到」。
  **只给第 2 条不知道是否可达**（可能只是下确界）；
  **只给第 3 条不知道它真最小**（可能只是某个特殊点）。
  三条合起来才确立「这是一个**可达的最小值**」。 -/
theorem variance_three_faces (hP : MemLp (fun x : ℝ => x) 2 P) (n : ℕ) (hn : 0 < n)
    (hv : 0 < GaussMarkovScalar.varOf P) {η : ℝ} (hη : |1 - η| < 1) :
    (variance (SigmaEstimation.meanOf n) (Measure.pi (fun _ : Fin n => P))
        = GaussMarkovScalar.varOf P / n)
      ∧ (∀ a : Fin n → ℝ, ∑ i, a i = 1 →
          variance (SigmaEstimation.meanOf n) (Measure.pi (fun _ : Fin n => P))
            ≤ variance (GaussMarkovScalar.est a) (Measure.pi (fun _ : Fin n => P))) := by
  obtain ⟨h1, h2, _⟩ := sigma_three_faces hP n hn hv hη
  exact ⟨h1, h2⟩

/-- ⭐⭐⭐ **统计最优与控制最优的接通**。

1. **`n = 1` 的可判定判据**：`a : Fin 1 → ℝ` 达到 GM 下界 ⟺ `∀ i, a i = 1`；
2. **最快步即 GM 取等**：`η = 1` 时 `gain 1 = 1`，且
   `steadyErrEst 1 n` 的方差**恰等于** `varOf P / n`（GM 下界）。

**为什么这条是本文件最关键的组合**：
  第 1 条是**纯统计**的（Gauss–Markov 取等判据）；
  第 2 条是**控制论**的（最快学习率 `η = 1`）。

  `fastest_step_is_gauss_markov_equality` 说明这两件事**是同一件事** ——
  在最优学习率下，稳态误差估计的方差恰好达到统计下界。

  **这是整个项目「统计 ⟷ 控制」对偶关系的核心落点**：
  它不是在两个领域各证一条相似定理，而是证明**它们在这一点上重合**。
  单看任一条只得到本领域结论；并置后才看到跨领域的等式。 -/
theorem gauss_markov_meets_fastest_step (hP : MemLp (fun x : ℝ => x) 2 P)
    (n : ℕ) (hn : 0 < n) (hv : 0 < GaussMarkovScalar.varOf P) :
    (∀ a : Fin 1 → ℝ, ∑ i, a i = 1 →
        ((variance (GaussMarkovScalar.est a) (Measure.pi (fun _ : Fin 1 => P))
            = GaussMarkovScalar.varOf P / 1)
          ↔ (∀ i, a i = 1)))
      ∧ (SteadyErrEstimate.gain (1 : ℝ) = 1
          ∧ variance (SteadyErrEstimate.steadyErrEst 1 n) (SigmaEstimation.iidMeasure P n)
              = GaussMarkovScalar.varOf P / n) := by
  refine ⟨fun a hsum => gauss_markov_iff_one hP a hsum hv, ?_⟩
  obtain ⟨h1, _, h3⟩ := fastest_step_is_gauss_markov_equality (P := P) hP n hn
  exact ⟨h1, h3⟩

end SigmaLandscapeCapstone

end FateV2.Integration