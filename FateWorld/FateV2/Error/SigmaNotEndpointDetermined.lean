import FateWorld.FateV2.Error.SigmaFromSequence
import FateWorld.FateV2.Modeling.CoreBasics

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Sigma/SigmaNotEndpointDetermined.lean`（v3 结构化重构版）
  - 动作：import 重定向；`ProperFit.*` → `FateV2.Error.*`；补 `open FateV2.Modeling`
  - 状态：待编译验证
-/

/-
# SigmaNotEndpointDetermined —— 估计量不由序列端点决定（强形式）

## 内容

本模块把 `SigmaFromSequence.estimate_not_determined_by_endpoint_stats` 升级为强形式。
既有定理证明的是：存在两条序列，其**端点统计量** `gradForce` 与 `histInertia` 相同，
而估计量 `sigmaHat` 不同。该形式有一个可被挑剔的弱点——它只断言两个派生量相同，
读者无法排除「端点统计量相同只是巧合，而序列本身的端点其实不同」这一可能。

本模块证明的强形式是：

$$\bigl(d_0 = d'_0\bigr) \;\wedge\; \bigl(d_n = d'_n\bigr) \;\wedge\;
  \bigl(\hat\sigma_d(n) \ne \hat\sigma_{d'}(n)\bigr),$$

即**两条序列的首项与末项逐个相等**，而估计量不同。由于 `gradForce` 与 `histInertia`
只经首末两点定义（`CoreBasics` 的定义式），本形式自动蕴含既有定理的结论，故它是严格更强
的陈述，且其证明完全避开 `gradForce` 与 `histInertia` 的内部形式。

§1 给出两条显式序列与它们的三项事实，§2 证明端点逐个相等，§3 证明估计量相异并把
`gradForce`/`histInertia` 的相同性作为推论给出，§4 说明 $\sqrt{1/3} \ne 0$ 的数值前提。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `zero_hat` | 零序列在 $n = 2$ 处的估计量为零 | `fluct` 的定义 |
| `bump_hat` | 仅在 $k = 1$ 取一的序列在 $n = 2$ 处估计量为 $\sqrt{1/3}$ | 上条的同一展开 |
| `sqrt_third_ne_zero` | $\sqrt{1/3} \ne 0$ | `Real.sqrt_pos` |
| `endpoints_equal` | 两条序列的首项与末项逐个相等 | 定义 |
| `estimate_differs` | 两条序列的估计量不同 | 上三条 |
| `estimate_not_determined_by_endpoints` | **强形式**：端点逐个相等而估计量不同 | 上两条 |
| `endpoint_stats_from_endpoints` | 由强形式推出既有定理的端点统计量形式 | `gradForce`、`histInertia` 的定义 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Sigma.SigmaFromSequence`（估计量、去趋势与既有定理）与
`FateV2.Error.Basic.CoreBasics`（`gradForce`、`histInertia` 的定义）。它对应「尺度量不能由
端点读出」这一可辨识性结论的最强形式，是 `Identifiability/SigmaDataDependence` 中
「$\hat\sigma$ 依赖序列内部」这一主张的定量落点。

## 口径与约定

两条序列都取 $n = 2$：此时去趋势线由 $d_0$ 与 $d_2$ 确定，故中间点 $d_1$ 的偏离不被趋势吸收，
估计量对 $d_1$ 敏感。两条序列在 $k = 0$ 与 $k = 2$ 处都取零，故端点逐个相等；
在 $k = 1$ 处分别取零与一，故估计量不同。取 $n = 2$ 而非更大的 $n$ 只是为使数值最简；
同样的构造对任意 $n \ge 2$ 成立，本模块只落一例。本模块不主张估计量本身有任何统计最优性，
只主张它不是端点数据的函数。
-/


namespace FateV2.Error.SigmaFromSequence

open FateV2.Modeling   -- 迁移补充：`gradForce`/`histInertia` 在 `FateV2.Modeling`

noncomputable section

/-! ===========================================================================
  §1  两条显式序列的估计量
  =========================================================================== -/

/-- 零序列在 $n = 2$ 处的估计量为零。 -/
theorem zero_hat : sigmaHat (fun _ : ℕ => (0 : ℝ)) 2 = 0 := by
  unfold sigmaHat fluct detrended trendAt gradForce
  norm_num [Finset.sum_range_succ, Real.sqrt_zero]

/-- 仅在 $k = 1$ 处取一的序列在 $n = 2$ 处的估计量为 $\sqrt{1/3}$。 -/
theorem bump_hat :
    sigmaHat (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 = Real.sqrt (1 / 3) := by
  unfold sigmaHat fluct detrended trendAt gradForce
  norm_num [Finset.sum_range_succ]

/-- $\sqrt{1/3} \ne 0$。 -/
theorem sqrt_third_ne_zero : Real.sqrt (1 / 3 : ℝ) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  exact ne_of_gt (Real.sqrt_pos.2 hpos)

/-! ===========================================================================
  §2  端点逐个相等
  =========================================================================== -/

/-- 两条序列在 $k = 0$ 与 $k = 2$ 处取值相同（都为零）。 -/
theorem endpoints_equal :
    (fun _ : ℕ => (0 : ℝ)) 0 = (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 0 ∧
    (fun _ : ℕ => (0 : ℝ)) 2 = (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 := by
  constructor <;> simp

/-! ===========================================================================
  §3  强形式与推论
  =========================================================================== -/

/-- 两条序列在 $n = 2$ 处的估计量不同。 -/
theorem estimate_differs :
    sigmaHat (fun _ : ℕ => (0 : ℝ)) 2 ≠
      sigmaHat (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 := by
  rw [zero_hat, bump_hat]
  exact fun h => sqrt_third_ne_zero h.symm

/-- **强形式：端点逐个相等而估计量不同**。

  与 `estimate_not_determined_by_endpoint_stats` 相比，本条只断言首末两点的取值相等，
  不借助 `gradForce` 与 `histInertia`；由于这两个量只由首末两点决定，本形式严格更强。 -/
theorem estimate_not_determined_by_endpoints :
    ∃ d d' : ℕ → ℝ,
      d 0 = d' 0 ∧ d 2 = d' 2 ∧ sigmaHat d 2 ≠ sigmaHat d' 2 := by
  refine ⟨fun _ => 0, fun k => if k = 1 then 1 else 0, by simp, by simp, ?_⟩
  exact estimate_differs

/-- **由强形式推出端点统计量形式**：两条序列的 `gradForce` 与 `histInertia` 在 $n = 2$ 处相同。 -/
theorem endpoint_stats_from_endpoints :
    gradForce (fun _ : ℕ => (0 : ℝ)) 2 =
      gradForce (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 ∧
    histInertia (fun _ : ℕ => (0 : ℝ)) 2 =
      histInertia (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 := by
  constructor
  · unfold gradForce
    norm_num
  · unfold histInertia
    norm_num

/-- **强形式蕴含既有定理**：既有 `estimate_not_determined_by_endpoint_stats` 的结论由本模块的
  三条更初等的结论拼出，说明强形式确实覆盖了它。 -/
theorem stronger_implies_endpoint_stats :
    gradForce (fun _ : ℕ => (0 : ℝ)) 2 =
        gradForce (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 ∧
      histInertia (fun _ : ℕ => (0 : ℝ)) 2 =
        histInertia (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 ∧
      sigmaHat (fun _ : ℕ => (0 : ℝ)) 2 ≠
        sigmaHat (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2 :=
  ⟨endpoint_stats_from_endpoints.1, endpoint_stats_from_endpoints.2, estimate_differs⟩

end

end FateV2.Error.SigmaFromSequence
