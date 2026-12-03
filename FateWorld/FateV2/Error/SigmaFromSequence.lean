import FateWorld.FateV2.Modeling.CoreBasics
import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.OptimalFit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Sigma/SigmaFromSequence.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# SigmaFromSequence —— 由残差序列估计 $\sigma$ 并考察边界判据

## 内容

本模块以残差的历史序列为数据来源估计 $\sigma$。设 $d : \mathbb{N} \to \mathbb{R}$ 为残差序列，
以首末偏差的平均增量确定线性趋势 $\mathrm{trendAt}(d,n,k) = d(0) + k\cdot\Delta(d,n)$，
去趋势残差为 $\mathrm{detrended}(d,n,k) = d(k) - \mathrm{trendAt}(d,n,k)$。估计量取去趋势
残差的均方根

$$\hat\sigma = \sqrt{\frac{1}{n+1}\sum_{k=0}^{n}\mathrm{detrended}(d,n,k)^2},$$

另定义同型的平均绝对值版本 $(\sum_k \lvert\mathrm{detrended}\rvert)/(n+1)$ 作为对照。

本模块证明：去趋势残差在首、末两点均为零，故趋势线由端点确定，估计量只度量内部点对趋势
的偏离；两个波动量均非负，从而估计量非负。以 $\hat\sigma$ 替换边界判据中的 $\sigma$ 得到
变体判据 `VariantBoundary`，本模块证明该判据一旦成立，则误差的下确界必等于 $\hat\sigma$；
因此当二者不等时不存在满足变体判据的分辨率。带宽取 $\sigma/\sqrt{2m}$，非负，且任一点
落在以自身为中心、该带宽为半径的带内。最后一节给出分离结论：存在两条序列，其端点统计量
相同而估计量不同，故估计量不能由端点统计量算出。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `detrended_zero` | 去趋势残差在 $k=0$ 处为零 | 趋势线的定义 |
| `detrended_last` | $n>0$ 时去趋势残差在 $k=n$ 处为零 | `gradForce` 在 $n \ne 0$ 时的取值 |
| `fluct_nonneg` | 均方根波动量非负 | 平方根非负 |
| `fluctAbs_nonneg` | 平均绝对值波动量非负 | 绝对值非负与求和 |
| `sigmaHat_nonneg` | 估计量 $\hat\sigma$ 非负 | `fluct_nonneg` |
| `variant_forces_inf` | 变体判据成立时误差的下确界等于 $\hat\sigma$ | `sInf_range_err_eq_of_isFitBoundary` |
| `variant_unsat_of_estimate_ne` | 下确界与估计值不等时不存在变体边界 | `variant_forces_inf` |
| `hasVariantBoundary_iff` | 变体边界的存在性等价于以 $\hat\sigma$ 为参数的边界存在性 | 定义展开 |
| `bandWidth_nonneg` | 带宽非负 | 平方根非负 |
| `withinBand_self` | 任一点落在以自身为中心、带宽为半径的带内 | `bandWidth_nonneg` |
| `estimate_not_determined_by_endpoint_stats` | 存在端点统计量相同而估计量不同的序列对 | 显式反例 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Basic.CoreBasics`（序列变换与端点统计量）、
`FateV2.Error.Boundary.FitBoundary`（误差剖面与边界判据）与 `FateV2.Error.Basic.OptimalFit`
（边界判据的下确界刻画），库内无其他模块引用本模块。它在理论整体中对应尺度量来源问题中
「由残差序列估计」一条路线，与另两条路线（领域给定、信息增益判据）并列，其区别在于参数
$\sigma$ 由序列数据而非外部知识或增益函数确定。

## 口径与约定

去趋势采用首末偏差的线性趋势，故估计量只度量内部点的平均绝对偏离，不读取端点斜率，
`estimate_not_determined_by_endpoint_stats` 即以此为内容。估计量取绝对值后再平均，故非负，
本模块不主张其无偏性；平均绝对值版本存在系统性偏差，仅作对照，不作估计量使用。变体判据
不替换边界判据本身，只替换其参数的来源，其与原判据的区别在于额外要求估计值与误差的下确界
一致。带宽与在带内的关系是几何的：`IsWithinBand` 以带宽为半径。退化情形为 $n = 0$：
此时 `detrended_last` 不适用，其前提 $0 < n$ 不可去掉。
-/


namespace FateV2.Error

namespace SigmaFromSequence

open FateV2.Error.Core
open FateV2.Modeling   -- 迁移补充：`gradForce`/`histInertia` 在 v3 的根 `ProperFit`，对应 FateV2 的 `FateV2.Modeling`
open Set
open scoped BigOperators

noncomputable section

/-! ## 去趋势与波动估计量
-/

/-- 趋势线：以首末偏差的平均增量 `gradForce` 为斜率、过 $d(0)$ 的直线。

  取 `gradForce` 而非最小二乘斜率，是为了与边界判据共用同一种趋势概念；
  估计量的选择属统计层，本定义只固定其类型。 -/
def trendAt (d : ℕ → ℝ) (n k : ℕ) : ℝ :=
  d 0 + (k : ℝ) * gradForce d n

/-- 去趋势残差：原序列减去趋势线。 -/
def detrended (d : ℕ → ℝ) (n k : ℕ) : ℝ :=
  d k - trendAt d n k

/-- 波动幅度，取去趋势残差的均方根。

  该量是标定过的噪声尺度估计量：残差近似高斯时它估计 $\sigma$ 本身。
  平均绝对值版本见 `fluctAbs`，该版本存在系统性偏差，不作估计量使用。 -/
def fluct (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), detrended d n k ^ 2)

/-- 平均绝对值版本，保留作对照，不作估计量使用。

  残差近似高斯时该量估计的是 $\sigma\sqrt{2/\pi} \approx 0.798\,\sigma$，存在系统性低估，
  且其比例随数据集而变，不能用统一常数校正。故 `sigmaHat` 采用 `fluct` 的均方根版本。 -/
def fluctAbs (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), |detrended d n k|

/-- $\sigma$ 的序列估计量。 -/
def sigmaHat (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  fluct d n

/-- 去趋势序列在起点处为零，因趋势线过 $d(0)$。 -/
theorem detrended_zero (d : ℕ → ℝ) (n : ℕ) : detrended d n 0 = 0 := by
  unfold detrended trendAt
  simp

/-- 去趋势序列在终点处亦为零。

  趋势线由首末两点确定，故两端残差恒为零，估计量只读取内部点的偏离。
  此性质是估计量与端点型估计量（如 `histInertia`）的结构性差别。 -/
theorem detrended_last (d : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : detrended d n n = 0 := by
  have hn0 : n ≠ 0 := hn.ne'
  unfold detrended trendAt gradForce
  rw [if_neg hn0]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  field_simp
  ring

/-- 波动幅度非负。 -/
theorem fluct_nonneg (d : ℕ → ℝ) (n : ℕ) : 0 ≤ fluct d n :=
  Real.sqrt_nonneg _

/-- 平均绝对值版本非负，作对照用。 -/
theorem fluctAbs_nonneg (d : ℕ → ℝ) (n : ℕ) : 0 ≤ fluctAbs d n := by
  unfold fluctAbs
  have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), |detrended d n k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  exact mul_nonneg h1 h2

/-- 估计量非负。 -/
theorem sigmaHat_nonneg (d : ℕ → ℝ) (n : ℕ) : 0 ≤ sigmaHat d n :=
  fluct_nonneg d n

/-! ## 以估计量替换尺度的变体判据
-/

/-- 变体判据：边界判据不变，仅把其中的 $\sigma$ 换为序列估计量 $\hat\sigma$。

  该定义不改变判据的形式，只改变其参数的来源。 -/
def VariantBoundary (W : ErrProfileWeak) (d : ℕ → ℝ) (n : ℕ) (γ : ℝ) : Prop :=
  IsFitBoundary W (sigmaHat d n) γ

/-- 变体判据成立时，估计值等于误差剖面的下确界。

  估计量一旦与边界点配对，即被误差剖面的下确界所确定。 -/
theorem variant_forces_inf {W : ErrProfileWeak} {d : ℕ → ℝ} {n : ℕ} {γ : ℝ}
    (h : VariantBoundary W d n γ) :
    sInf (range W.err) = sigmaHat d n :=
  sInf_range_err_eq_of_isFitBoundary h

/-- 估计值与下确界不等时不存在变体边界。

  该结论把尺度量由不可检验的约定变为可被数据否定的假设：若估计值与误差剖面的下确界
  不一致，则变体判据无解。 -/
theorem variant_unsat_of_estimate_ne {W : ErrProfileWeak} {d : ℕ → ℝ} {n : ℕ}
    (hne : sInf (range W.err) ≠ sigmaHat d n) :
    ¬ HasFitBoundary W (sigmaHat d n) := by
  rintro ⟨γ, hγ⟩
  exact hne (variant_forces_inf hγ)

/-- 变体边界的存在性等价于以 $\hat\sigma$ 为参数的边界存在性。 -/
theorem hasVariantBoundary_iff {W : ErrProfileWeak} {d : ℕ → ℝ} {n : ℕ} :
    HasFitBoundary W (sigmaHat d n) ↔ ∃ γ, VariantBoundary W d n γ :=
  Iff.rfl

/-! ## 带宽
-/

/-- 带宽：$m$ 个有效样本时，噪声估计的相对标准误约为 $1/\sqrt{2m}$，
  故带宽取 $\sigma/\sqrt{2m}$。带端点由此具有明确的来源。 -/
def bandWidth (σ : ℝ) (m : ℕ) : ℝ :=
  σ / Real.sqrt (2 * (m : ℝ))

/-- 带宽非负。 -/
theorem bandWidth_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) : 0 ≤ bandWidth σ m := by
  unfold bandWidth
  positivity

/-- 落在带内：误差 $\varepsilon$ 与尺度 $\sigma$ 之差不超过带宽。 -/
def IsWithinBand (ε σ : ℝ) (m : ℕ) : Prop :=
  |ε - σ| ≤ bandWidth σ m

/-- 任一点落在以自身为中心、该带宽为半径的带内，因带宽非负。 -/
theorem withinBand_self {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) : IsWithinBand σ σ m := by
  unfold IsWithinBand
  rw [sub_self, abs_zero]
  exact bandWidth_nonneg hσ m

/-! ## 估计量与端点统计量的分离

边界判据中的停止判据只经由 `gradForce` 与 `histInertia` 读取序列，而这两个量只由首末
两点确定。本节的定理说明，估计量 `fluct` 在同一对端点下可取不同值，故它不能由这两个
统计量算出；这正是以估计量替换尺度时多读入了数据的确切含义。 -/

/-- `fluct` 不由端点统计量决定。

  构造取 $d \equiv 0$ 与仅在 $k = 1$ 处取 $1$ 的 $d'$：两者首末均为零，故 `gradForce`
  与 `histInertia` 相同，但估计量一为 $0$、一为 $\sqrt{1/3}$。 -/
theorem estimate_not_determined_by_endpoint_stats :
    ∃ d d' : ℕ → ℝ,
      gradForce d 2 = gradForce d' 2 ∧
      histInertia d 2 = histInertia d' 2 ∧
      sigmaHat d 2 ≠ sigmaHat d' 2 := by
  refine ⟨fun _ => 0, fun k => if k = 1 then 1 else 0, ?_, ?_, ?_⟩
  · -- gradForce 相同：两端均为零
    unfold gradForce
    norm_num
  · -- histInertia 相同：两端均为零
    unfold histInertia
    norm_num
  · -- 估计量不同：0 与 √(1/3)
    have h1 : sigmaHat (fun _ : ℕ => (0 : ℝ)) 2 = 0 := by
      unfold sigmaHat fluct detrended trendAt gradForce
      norm_num [Finset.sum_range_succ, Real.sqrt_zero]
    have h2 : sigmaHat (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 2
        = Real.sqrt (1 / 3) := by
      unfold sigmaHat fluct detrended trendAt gradForce
      norm_num [Finset.sum_range_succ]
    have h3 : Real.sqrt (1 / 3 : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / 3 := by norm_num
      exact ne_of_gt (Real.sqrt_pos.2 hpos)
    rw [h1, h2]
    exact fun h => h3 h.symm

end

end SigmaFromSequence

end FateV2.Error

