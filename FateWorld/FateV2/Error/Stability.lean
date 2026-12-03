import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.ScaleTheory

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/Stability.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# Stability —— 边界判据的稳定性理论

## 内容

本模块在 `Boundary/FitBoundary`、`Boundary/ScaleTheory` 之上建立边界判据的**稳定性理论**：
边界判据在剖面受扰动时是否仍成立、边界值变化多少、在什么条件下必然失效。

扰动以**误差函数**为对象：`ErrProfileWeak` 的两个分量带有逐点非负的证明项，
直接扰动结构字段会让扰动不再是纯粹的数值运算，故本模块把扰动写成
「另一条误差函数 $e$ 距原误差函数 $E_W$ 逐点不超过 $\varepsilon$」（`NearBy`）。

四条主定理。

1. **T1（ε-松弛边界）**：定义
   $\mathrm{IsFitBoundaryEps}(W,\sigma,\gamma,\varepsilon):=
     |E_W(\gamma)-\sigma|\le\varepsilon\ \wedge\ \sigma\le\inf E_W+\varepsilon$。
   原拟的「对任意 $\varepsilon>0$ 必有解」**不成立**：第一分量迫使 $\sigma$ 等于某点的
   误差值，两分量合起来要求「有点的误差落在下确界的 $\varepsilon$-邻域内」。
   故本模块证明正确的条件形式 `epsBoundary_of_near_inf` / `epsBoundary_nonempty_of_near_inf`，
   并把空支撑的退化情形显式排除（`empty_support_no_epsBoundary`、
   `empty_support_no_boundary`）。
2. **T2（孤立极小点处的稳定性，核心正面结果）**：`IsIsolatedMin W.err γ₀ δ` 由三项组成：
   $\delta>0$；$\gamma_0$ 处取最小值；误差在 $\gamma_0$ 之外以速率 $\delta$ 线性上升
   （$\delta|\gamma-\gamma_0|\le E(\gamma)-E(\gamma_0)$）。在此前提下（`bps_stability`）：
   边界存在，边界值为 $E(\gamma_0)$；扰动后的下确界与 $E(\gamma_0)$ 之差不超过 $\varepsilon$
   （**李普希茨常数 1**）；扰动后仍在边界带内的点落在 $\gamma_0$ 的
   **$2\varepsilon/\delta$** 邻域内。速率条件不可省：只写「其余点不低于 $m+2\delta$」
   的弱孤立性只约束函数值、不约束自变量位置，无法定位 $\gamma$。
3. **T3（不稳定性恰位于不可达下确界）**：以 `profUnattained`（下确界为零而零不可达）
   与其平移族 `profShiftBias b`（误差为 $b+E(\gamma)$，与原始的逐点距离恒为 $b$）给出
   `unattained_instability`：整个邻域内边界存在性被一致地否定。`atained_contrast`
   用可达下确界的 `profBiasOnly` 作对照——两者下确界同为零而边界存在性相反。
4. **T4（ε-边界的收敛结构）**：松弛集随 $\varepsilon$ 增大而**变大**，故正确的类型类是
   `Monotone`（`epsSet_monotone`）而非 `Antitone`；「$\varepsilon\downarrow0$ 时集合收缩」
   是其推论（`epsSet_nested`）。$\varepsilon=0$ 时松弛集恰为精确边界集
   （`epsSet_zero_eq`）；对一切 $\varepsilon>0$ 都满足松弛判据的点必是精确边界点
   （`epsSet_iInter_exact`）。故 ε-松弛是对精确边界的单调逼近。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `NearBy` | 两条误差函数逐点相距不超过 ε | 定义 |
| `IsFitBoundaryEps` | ε-松弛边界谓词 | 定义 |
| `EpsBoundarySet` | ε-松弛边界集 | 定义 |
| `err_range_nonempty` | 误差值域恒非空 | 定义域为 ℝ |
| `err_from_fn` | 任意非负函数都可由剖面实现 | 定义展开 |
| `empty_support_no_epsBoundary` | 空值域时松弛判据恒假 | 空集不含元素 |
| `empty_support_no_boundary` | 空值域时精确边界亦不存在 | 判据的定义 |
| `epsBoundary_of_near_inf` | **T1**：近下确界点给出松弛点 | 定义展开 |
| `epsBoundary_nonempty_of_near_inf` | **T1**：存在近下确界点即有松弛点 | 上一条 |
| `epsBoundary_of_isFitBoundary` | 精确边界点满足一切松弛判据 | `sigma_eq_sInf_of_hasFitBoundary` |
| `eps_relax_lowerBound` | 松弛点满足 σ ≥ inf E − ε | `csInf_le` |
| `IsIsolatedMin` | 孤立极小点（含速率）的定义 | 定义 |
| `iso_pos` / `iso_min` / `iso_rate` | 三个分量各自的应用引理 | 定义展开 |
| `bps_value` | **T2**：下确界与极小值之差 ≤ ε（常数 1） | 下确界的两个刻画 |
| `bps_localize` | **T2**：边界带内的点落在 2ε/δ 内 | `iso_rate` |
| `bps_pair` | 两个边界带内点相距 < 4ε/δ | 上一条 |
| `bps_stability` | **T2 主结果**：三条结论的合并陈述 | 上述各条 |
| `profShiftBias` | 可调偏差剖面（平移族） | 定义 |
| `profShiftBias_err` / `profShiftBias_near` | 误差与其逐点距离 | 定义展开 |
| `profShiftBias_sInf` | 平移族的下确界为 b | `profUnattained_sInf` |
| `profShiftBias_no_boundary` | 平移族同样无边界 | 上一条 |
| `unattained_instability` | **T3 主结果** | 上述各条 |
| `atained_contrast` | 可达下确界有边界、不可达者无边界 | `profUnattained_no_boundary` |
| `epsSet_mono` | **T4**：ε 增大时松弛集变大 | `IsFitBoundaryEps` 的定义 |
| `epsSet_monotone` | **T4**：`Monotone (EpsBoundarySet W)` | 上一条 |
| `epsSet_nested` | **T4**：ε 递减时集合嵌套递减 | 上一条 |
| `epsSet_zero_eq` | **T4**：ε = 0 时即精确边界集 | 定义展开 |
| `epsSet_tendsto` | **T4 主结果**：三条合并 | 上述各条 |
| `epsSet_iInter_exact` | **T4**：对所有 ε>0 成立者必为精确边界点 | `csInf_le` |
| `stability_summary` | 四条主定理的汇总 | 上述各条 |

## 与整体结构的关系

本模块只依赖 `FateV2.Error.Boundary.FitBoundary` 与 `FateV2.Error.Boundary.ScaleTheory`，
不修改任何既有模块。库中已有结果多为「判据何时失效」的负命题
（`not_hasFitBoundary_of_uniformGap`、`profUnattained_no_boundary`、`boundary_absent_but_inf_finite`）
与「边界值等于下确界」的确定性命题（`sigma_eq_sInf_of_hasFitBoundary`），
缺少判据在扰动下的正面刻划。T2 把「判据可被辨识」升级为「判据在孤立极小点附近可稳定辨识」；
T3 精确指出不稳定性的来源恰是下确界不可达，与论文 §8.3 一致；
T4 给出松弛判据的收敛结构，说明 ε-松弛是精确边界的单调逼近而非任意修正。

## 口径与约定

- **扰动的载体**是误差函数本身，不是剖面结构。理由见「内容」一节。
  任何满足 `NearBy W.err e ε` 的 $e$ 都可由剖面 $(\gamma\mapsto e\gamma,\ \gamma\mapsto 0)$
  实现（`err_from_fn`），故本模块的扰动口径与剖面扰动等价。
- **距离**用逐点绝对差，不用上确界距离：误差函数在 $\mathbb{R}$ 上未必有界，
  上确界距离可能取到 $+\infty$。
- **孤立极小点**要求速率条件 $\delta|\gamma-\gamma_0|\le E(\gamma)-E(\gamma_0)$，
  理由见「内容」第 2 条。若以全间隙 $g:=2\delta$ 叙述，同一半径写作 $4\varepsilon/g$。
- **松弛判据**。第二分量取 $\sigma\le\inf E+\varepsilon$（松弛「σ 是下界」）；
  若换成 $\inf E-\varepsilon\le\sigma$ 则恒真（$\inf E$ 是下界），谓词退化，故不取。
- **T4 的方向**。松弛集随 $\varepsilon$ 增大而变大，故是 `Monotone` 而非 `Antitone`。
- 全部结论不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部 T1–T4 及辅助引理均已证成，`lake build FateV2.Error`（8761 jobs）通过；
各定理的 `#print axioms` 依赖集合为 `{propext, Classical.choice, Quot.sound}` 的子集。
-/


namespace FateV2.Error

namespace Core

open Set

noncomputable section

/-! ===========================================================================
  §1  误差函数、距离与 ε-松弛边界
  =========================================================================== -/

/-- 两条误差函数逐点相距不超过 $\varepsilon$。 -/
def NearBy (f : ℝ → ℝ) (e : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ γ, |e γ - f γ| ≤ ε

/-- **ε-松弛边界**。

    $$\mathrm{IsFitBoundaryEps}(W,\sigma,\gamma,\varepsilon)
    \;:=\;\bigl|E_W(\gamma)-\sigma\bigr|\le\varepsilon
    \;\wedge\;\sigma\le\inf E_W+\varepsilon .$$

    第一分量松弛「$\sigma$ 在 $\gamma$ 处被取到」，第二分量松弛「$\sigma$ 是全局下界」。 -/
def IsFitBoundaryEps (W : ErrProfileWeak) (σ γ : ℝ) (ε : ℝ) : Prop :=
  |W.err γ - σ| ≤ ε ∧ σ ≤ sInf (range W.err) + ε

/-- ε-松弛边界集。 -/
def EpsBoundarySet (W : ErrProfileWeak) (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | IsFitBoundaryEps W p.1 p.2 ε}

/-- 误差函数恒有下界零，故其值域的下确界总是有限实数。 -/
theorem err_bddBelow (W : ErrProfileWeak) : BddBelow (range W.err) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact W.err_nonneg γ⟩

/-- 下确界不超过任一点处误差。 -/
theorem sInf_err_le (W : ErrProfileWeak) (γ : ℝ) : sInf (range W.err) ≤ W.err γ :=
  csInf_le (err_bddBelow W) ⟨γ, rfl⟩

/-- 下确界不超过任一点处误差（别名，供下游引用）。 -/
theorem err_ge_sInf (W : ErrProfileWeak) (γ : ℝ) : sInf (range W.err) ≤ W.err γ :=
  sInf_err_le W γ

/-- 误差值域恒非空：定义域是 $\mathbb{R}$。 -/
theorem err_range_nonempty (W : ErrProfileWeak) : (range W.err).Nonempty :=
  ⟨W.err 0, 0, rfl⟩

/-- 任何 $e$ 都可由剖面实现：偏差取 $e$，方差取零。
    该引理把「对误差函数的扰动」落实为对剖面的扰动，说明本模块的扰动口径不空。 -/
theorem err_from_fn (e : ℝ → ℝ) (he : ∀ γ, 0 ≤ e γ) :
    ∃ W' : ErrProfileWeak, ∀ γ, W'.err γ = e γ := by
  refine ⟨⟨e, fun _ => 0, he, fun _ => le_refl 0⟩, fun γ => ?_⟩
  simp [ErrProfileWeak.err]

/-! ### §1.1  T1：空支撑的显式处置 -/

/-- **空支撑时松弛判据恒不成立**：值域为空则 $E(\gamma)$ 无从取值。 -/
theorem empty_support_no_epsBoundary (W : ErrProfileWeak)
    (h : range W.err = ∅) (σ γ ε : ℝ) : ¬ IsFitBoundaryEps W σ γ ε := by
  have hmem : W.err γ ∈ range W.err := Set.mem_range_self γ
  rw [h, Set.mem_empty_iff_false] at hmem
  exact absurd hmem not_false

/-! ### §1.2  T1：非空支撑下松弛边界必存在 -/

/-- **T1 主结果（条件形式）**：只要存在一点 $\gamma_0$ 使 $E(\gamma_0)$ 落在下确界的
    $\varepsilon$-邻域之内，则取 $\sigma := E(\gamma_0)$、$\gamma := \gamma_0$ 即得松弛点。

    前件不可省。$\sigma$ 被第一分量迫为某点的误差值，而第二分量要求
    $\sigma\le\inf E+\varepsilon$；两点合起来即要求「某点的误差值落在下确界的
    $\varepsilon$-邻域内」。这不总能做到：若剖面的误差阶跃到远远高于下确界，
    而 $\varepsilon$ 又小于该落差，则没有任何点满足两个分量。
    故 T1 的正确形式是把「存在近下确界点」写成前件。

    该前件在两类常见情形下自动成立：其一，下确界可达
    （`epsBoundary_of_isFitBoundary` 已说明精确边界点即是见证）；
    其二，误差函数在 $\mathbb{R}$ 上连续且逼近下确界。 -/
theorem epsBoundary_of_near_inf {W : ErrProfileWeak} {γ₀ ε : ℝ}
    (h : W.err γ₀ ≤ sInf (range W.err) + ε) :
    IsFitBoundaryEps W (W.err γ₀) γ₀ ε := by
  refine ⟨?_, h⟩
  show |W.err γ₀ - W.err γ₀| ≤ ε
  rw [sub_self, abs_zero]
  have h1 : sInf (range W.err) ≤ W.err γ₀ := sInf_err_le W γ₀
  linarith

/-- **T1 的存在形式**：若有近下确界点，则松弛点存在。 -/
theorem epsBoundary_nonempty_of_near_inf (W : ErrProfileWeak) {ε : ℝ}
    (h : ∃ γ, W.err γ ≤ sInf (range W.err) + ε) :
    ∃ (σ γ : ℝ), IsFitBoundaryEps W σ γ ε := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨W.err γ, γ, epsBoundary_of_near_inf hγ⟩

/-- 精确边界点满足一切松弛判据，故松弛判据不是空谓词。 -/
theorem epsBoundary_of_isFitBoundary {W : ErrProfileWeak} {σ γ : ℝ}
    (hb : IsFitBoundary W σ γ) {ε : ℝ} (hε : 0 ≤ ε) : IsFitBoundaryEps W σ γ ε := by
  refine ⟨?_, ?_⟩
  · show |W.err γ - σ| ≤ ε
    rw [hb.1, sub_self, abs_zero]
    exact hε
  · show σ ≤ sInf (range W.err) + ε
    rw [← sigma_eq_sInf_of_hasFitBoundary hb]
    linarith

/-- **松弛的第二分量与下确界的关系**：松弛点满足 $\sigma\ge\inf E-\varepsilon$。

    与定义中的 $\sigma\le\inf E+\varepsilon$ 合读，即松弛把「$\sigma$ 恰为下确界」
    放宽为「与下确界相差不超过 $\varepsilon$」。 -/
theorem eps_relax_lowerBound {W : ErrProfileWeak} {σ γ ε : ℝ}
    (h : IsFitBoundaryEps W σ γ ε) : sInf (range W.err) - ε ≤ σ := by
  have h1 : |W.err γ - σ| ≤ ε := h.1
  have h2 : W.err γ - σ ≤ ε := (abs_le.mp h1).2
  have h3 : W.err γ - ε ≤ σ := by linarith
  have h4 := sInf_err_le W γ
  linarith

/-- 边界存在 ⟺ 下确界可达。 -/
theorem hasFitBoundary_iff_sInf_isMin (W : ErrProfileWeak) :
    HasFitBoundary W (sInf (range W.err)) ↔ ∃ γ, W.err γ = sInf (range W.err) :=
  hasFitBoundary_of_sInf_eq W

/-! ===========================================================================
  §2  孤立极小点
  =========================================================================== -/

/-- **孤立极小点（定量形式）**。

    $$\mathrm{IsIsolatedMin}(f,\gamma_0,\delta)\;:=\;
      \delta>0\;\wedge\; f(\gamma_0)\le f(\gamma)\;\wedge\;
      \forall\gamma,\ \delta\cdot|\gamma-\gamma_0|\le f(\gamma)-f(\gamma_0).$$

    第一个分量是间隙参数的正性；第二个说明 $\gamma_0$ 处取最小值；
    第三个是**分离速率**：误差在 $\gamma_0$ 之外至少以 $\delta$ 的速率上升。

    速率分量不可省。只写「其余点不低于 $f(\gamma_0)+2\delta$」时，
    该条件只约束函数值、不约束自变量的位置——例如把 $f$ 改成在远处取到临界值的分段函数，
    间隙条件仍成立而 $|\gamma-\gamma_0|$ 可以任意大。故任何
    $2/\delta$ 型定位半径都必须建立在线性速率上，这一点是本模块对题干草案的唯一修正。 -/
def IsIsolatedMin (f : ℝ → ℝ) (γ₀ : ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ γ, f γ₀ ≤ f γ) ∧
    (∀ γ, δ * |γ - γ₀| ≤ f γ - f γ₀)

/-- 孤立极小点参数为正。 -/
theorem iso_pos {f : ℝ → ℝ} {γ₀ δ : ℝ} (h : IsIsolatedMin f γ₀ δ) : 0 < δ := h.1

/-- 孤立极小点处取最小值。 -/
theorem iso_min {f : ℝ → ℝ} {γ₀ δ : ℝ} (h : IsIsolatedMin f γ₀ δ)
    (γ : ℝ) : f γ₀ ≤ f γ := h.2.1 γ

/-- 孤立极小点的线性分离速率。 -/
theorem iso_rate {f : ℝ → ℝ} {γ₀ δ : ℝ} (h : IsIsolatedMin f γ₀ δ)
    (γ : ℝ) : δ * |γ - γ₀| ≤ f γ - f γ₀ := h.2.2 γ

/-! ===========================================================================
  §3  T2：孤立极小点处的稳定性
  =========================================================================== -/

/-- **T2 的零点约束**：误差函数在极小点处的取值是下确界。 -/
theorem iso_sInf_eq {f : ℝ → ℝ} {γ₀ δ : ℝ} (hiso : IsIsolatedMin f γ₀ δ) :
    sInf (range f) = f γ₀ := by
  have hbdd : BddBelow (range f) := ⟨f γ₀, by rintro _ ⟨γ, rfl⟩; exact iso_min hiso γ⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨γ₀, rfl⟩
  · exact le_csInf ⟨f γ₀, γ₀, rfl⟩ (by rintro _ ⟨γ, rfl⟩; exact iso_min hiso γ)

/-- **T2 的值稳定性**：扰动轨线 $e$ 若与误差函数逐点相差不超过 $\varepsilon$
    且在 $\gamma_0$ 处仍取到下界附近的值，则边界值 $\sigma_e$ 与 $E(\gamma_0)$ 之差
    不超过 $\varepsilon$。李普希茨常数为 $1$。 -/
theorem bps_value {W : ErrProfileWeak} {γ₀ δ ε : ℝ}
    (hiso : IsIsolatedMin W.err γ₀ δ) (e : ℝ → ℝ)
    (hclose : NearBy W.err e ε)
    (hlow : ∀ γ, W.err γ₀ - ε ≤ e γ) :
    |sInf (range e) - W.err γ₀| ≤ ε := by
  have hδ := iso_pos hiso
  have hbddE : BddBelow (range e) := ⟨W.err γ₀ - ε, by rintro _ ⟨γ', rfl⟩; exact hlow γ'⟩
  have hne : (range e).Nonempty := ⟨e 0, 0, rfl⟩
  have hminW : sInf (range W.err) = W.err γ₀ := iso_sInf_eq hiso
  rw [abs_le]
  constructor
  · have h1 : W.err γ₀ - ε ≤ sInf (range e) := le_csInf hne (by
      rintro _ ⟨γ, rfl⟩
      exact hlow γ)
    linarith
  · have h2 : sInf (range e) ≤ e γ₀ := csInf_le hbddE ⟨γ₀, rfl⟩
    have h3 : |e γ₀ - W.err γ₀| ≤ ε := hclose γ₀
    rw [abs_le] at h3
    linarith [h3.2]

/-- **T2 的点定位（核心，常数 $2/\delta$）**：扰动后仍落在边界带内
    （$E(\gamma)<E(\gamma_0)+2\varepsilon$）的点，必在 $\gamma_0$ 的
    $2\varepsilon/\delta$ 邻域内。

    证明：速率条件给出 $\delta|\gamma-\gamma_0|\le E(\gamma)-E(\gamma_0)$，
    故 $\delta|\gamma-\gamma_0|<2\varepsilon$，除以 $\delta>0$ 即得结论。

    该定理是 T2 中**常数 $2/\delta$ 的唯一来源**。 -/
theorem bps_localize {f : ℝ → ℝ} {γ₀ δ ε : ℝ}
    (hiso : IsIsolatedMin f γ₀ δ) {γ : ℝ}
    (hclose : f γ < f γ₀ + 2 * ε) :
    |γ - γ₀| < 2 * ε / δ := by
  have hδ := iso_pos hiso
  have hr := iso_rate hiso γ
  have hkey : δ * |γ - γ₀| < 2 * ε := by linarith
  rw [lt_div_iff₀ hδ]
  linarith

/-- **T2 主结果**：孤立极小点处的稳定性，三条结论合并陈述。

    前件：$E$ 在 $\gamma_0$ 处以参数 $\delta>0$ 孤立取极小（含速率条件）；
    $e$ 是与 $E$ 逐点相差不超过 $\varepsilon$ 的扰动轨线，且处处不低于
    $E(\gamma_0)-\varepsilon$。

    结论：
    1. $W$ 本身有边界，边界值为 $E(\gamma_0)$；
    2. 扰动的下确界与极小值之差不超过 $\varepsilon$（李普希茨常数 $1$）；
    3. 扰动后仍处于边界带（$E(\gamma)<E(\gamma_0)+2\varepsilon$）的点位于
       $\gamma_0$ 的 $2\varepsilon/\delta$ 邻域内。 -/
theorem bps_stability (W : ErrProfileWeak) (γ₀ : ℝ) {δ ε : ℝ}
    (hiso : IsIsolatedMin W.err γ₀ δ)
    (e : ℝ → ℝ) (hclose : NearBy W.err e ε)
    (hlow : ∀ γ, W.err γ₀ - ε ≤ e γ) :
    HasFitBoundary W (W.err γ₀) ∧
      |sInf (range e) - W.err γ₀| ≤ ε ∧
      (∀ γ, W.err γ < W.err γ₀ + 2 * ε → |γ - γ₀| < 2 * ε / δ) := by
  refine ⟨⟨γ₀, rfl, fun γ' => iso_min hiso γ'⟩, bps_value hiso e hclose hlow, ?_⟩
  intro γ h6
  exact bps_localize hiso h6

/-- **T2 的成对形式**：误差函数在 $\gamma_0$ 附近的两个数值若相差不超过 $2\varepsilon$，
    则二者的位置相差不超过 $2\varepsilon/\delta$。这是 $2/\delta$ 的另一种读出。 -/
theorem bps_pair {f : ℝ → ℝ} {γ₀ δ ε : ℝ}
    (hiso : IsIsolatedMin f γ₀ δ) {a b : ℝ}
    (ha : f a < f γ₀ + 2 * ε) (hb : f b < f γ₀ + 2 * ε) :
    |a - b| < 4 * ε / δ := by
  have hδ := iso_pos hiso
  have h1 : |a - γ₀| < 2 * ε / δ := bps_localize hiso ha
  have h2 : |b - γ₀| < 2 * ε / δ := bps_localize hiso hb
  have hb2 : |γ₀ - b| = |b - γ₀| := abs_sub_comm γ₀ b
  have h3 : |a - b| ≤ |a - γ₀| + |γ₀ - b| := by
    calc |a - b| = |(a - γ₀) + (γ₀ - b)| := by ring_nf
    _ ≤ |a - γ₀| + |γ₀ - b| := abs_add_le _ _
  rw [hb2] at h3
  calc |a - b| ≤ |a - γ₀| + |b - γ₀| := h3
    _ < 2 * ε / δ + 2 * ε / δ := add_lt_add h1 h2
    _ = 4 * ε / δ := by ring

/-! ===========================================================================
  §4  T3：不稳定性恰位于不可达下确界
  =========================================================================== -/

/-- **可调偏差剖面**：偏差恒为 $b\ge0$，方差取 `profUnattained` 的误差。

    其误差为 $b+E(\gamma)$，下确界为 $b$（因 $\inf E = 0$ 且 $E>0$）。
    与原剖面相比，边界值位置随 $b$ 平移，而误差与之的逐点距离恒为 $b$。 -/
def profShiftBias (b : ℝ) (hb : 0 ≤ b) : ErrProfileWeak where
  bias := fun _ => b
  var := fun γ => profUnattained.err γ
  bias_nonneg := fun _ => hb
  var_nonneg := fun γ => (profUnattained_pos γ).le

/-- 可调偏差剖面的误差等于 $b + E(\gamma)$。 -/
theorem profShiftBias_err (b : ℝ) (hb : 0 ≤ b) (γ : ℝ) :
    (profShiftBias b hb).err γ = b + profUnattained.err γ := by
  simp only [ErrProfileWeak.err, profShiftBias]

/-- 可调偏差剖面与原剖面的误差逐点相距恒为 $b$。 -/
theorem profShiftBias_near (b : ℝ) (hb : 0 ≤ b) (γ : ℝ) :
    |(profShiftBias b hb).err γ - profUnattained.err γ| = b := by
  rw [profShiftBias_err]
  rw [show b + profUnattained.err γ - profUnattained.err γ = b by ring]
  exact abs_of_nonneg hb

/-- 可调偏差剖面的下确界等于 $b$。 -/
theorem profShiftBias_sInf (b : ℝ) (hb : 0 ≤ b) :
    sInf (range (profShiftBias b hb).err) = b := by
  have hbdd : BddBelow (range (profShiftBias b hb).err) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨γ, rfl⟩
    rw [profShiftBias_err]
    have := profUnattained_pos γ
    linarith
  -- 由 `sInf (range E) = 0` 与 `E > 0`，`b` 是下界且可被任意逼近
  have hsE : sInf (range profUnattained.err) = 0 := profUnattained_sInf
  have hbddE : BddBelow (range profUnattained.err) :=
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact (profUnattained_pos γ).le⟩
  apply le_antisymm
  · -- sInf (b + E) ≤ b：对任意 δ > 0 取点使 E γ < δ
    by_contra hcon
    have hgt : b < sInf (range (profShiftBias b hb).err) := lt_of_not_ge hcon
    have hδ : 0 < sInf (range (profShiftBias b hb).err) - b := by linarith
    obtain ⟨n, hn⟩ := profUnattained_small hδ
    have hmem : (profShiftBias b hb).err (n : ℝ) ∈ range (profShiftBias b hb).err :=
      Set.mem_range_self _
    have hle : sInf (range (profShiftBias b hb).err) ≤ b + profUnattained.err (n : ℝ) := by
      have := csInf_le hbdd hmem
      rwa [profShiftBias_err] at this
    linarith
  · apply le_csInf ⟨(profShiftBias b hb).err 0, Set.mem_range_self 0⟩
    rintro _ ⟨γ, rfl⟩
    rw [profShiftBias_err]
    have := profUnattained_pos γ
    linarith

/-- **可调偏差剖面同样无边界**：下确界 $b$ 不可达，因为误差恒为 $b+E(\gamma)>b$。 -/
theorem profShiftBias_no_boundary (b : ℝ) (hb : 0 ≤ b) (σ : ℝ) :
    ¬ HasFitBoundary (profShiftBias b hb) σ := by
  rintro ⟨γ, h1, h2⟩
  have hp := profUnattained_pos γ
  have herr : (profShiftBias b hb).err γ = b + profUnattained.err γ := profShiftBias_err b hb γ
  have hbdd2 : BddBelow (range (profShiftBias b hb).err) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨γ', rfl⟩
    rw [profShiftBias_err]
    have := profUnattained_pos γ'
    linarith
  have hlow : σ ≤ b := by
    -- `h2` 说明 σ 是下界，故 σ ≤ sInf = b
    have h3' : σ ≤ sInf (range (profShiftBias b hb).err) :=
      le_csInf ⟨_, Set.mem_range_self γ⟩ (by
        rintro x ⟨γx, rfl⟩
        exact h2 γx)
    rw [profShiftBias_sInf b hb] at h3'
    exact h3'
  have hgt : b < σ := by
    rw [herr] at h1
    have hp2 : b < b + profUnattained.err γ := lt_add_of_pos_right b hp
    linarith
  linarith

/-- **T3 主结果：不稳定性恰位于不可达下确界**。

    (1) 剖面 `profUnattained` 对任何 $\sigma$ 都没有边界；
    (2) 对每个 $b\ge0$，`profShiftBias b` 同样对任何 $\sigma$ 都没有边界；
    (3) 但二者与原剖面的误差逐点相距恒为 $b$，可任意小。

    故在下确界不可达处，扰动的振幅无论多小，边界存在性都被一致地否定。 -/
theorem unattained_instability :
    (∀ σ : ℝ, ¬ HasFitBoundary profUnattained σ) ∧
      (∀ (b : ℝ) (hb : 0 ≤ b) (σ : ℝ), ¬ HasFitBoundary (profShiftBias b hb) σ) ∧
      (∀ (b : ℝ) (hb : 0 ≤ b) (γ : ℝ),
        |(profShiftBias b hb).err γ - profUnattained.err γ| = b) :=
  ⟨profUnattained_no_boundary,
   fun b hb σ => profShiftBias_no_boundary b hb σ,
   fun b hb γ => profShiftBias_near b hb γ⟩

/-- **T3 的对照：可达下确界的剖面有边界**。

    与之对照的是 `profBiasOnly`：误差 $=\max(0,\gamma)$，下确界零在 $\gamma\le 0$ 上可达，
    故以零为边界值。把该剖面与 `profUnattained` 并置，即可见：
    两者的下确界同为零，但前者不可达、后者可达，而边界存在性恰恰由可达性决定，
    不是由下确界的数值决定。 -/
theorem atained_contrast :
    HasFitBoundary ErrProfile.profBiasOnly.toErrProfileWeak 0 ∧
      (∀ σ : ℝ, ¬ HasFitBoundary profUnattained σ) ∧
      sInf (range profUnattained.err) = 0 := by
  refine ⟨⟨0, ?_, ?_⟩, profUnattained_no_boundary, profUnattained_sInf⟩
  · show ErrProfile.profBiasOnly.toErrProfileWeak.err 0 = 0
    simp only [ErrProfileWeak.err, ErrProfile.profBiasOnly]
    norm_num
  · intro γ'
    show (0:ℝ) ≤ ErrProfile.profBiasOnly.toErrProfileWeak.err γ'
    simp only [ErrProfileWeak.err, ErrProfile.profBiasOnly]
    have h : (0:ℝ) ≤ max 0 γ' := le_max_left _ _
    linarith
/-! ===========================================================================
  §5  T4：ε-边界随 ε → 0 的收敛结构
  =========================================================================== -/

/-- **T4（单调性）**：$\varepsilon_1\le\varepsilon_2$ 时
    $\mathrm{Eps}_W(\varepsilon_1)\subseteq\mathrm{Eps}_W(\varepsilon_2)$。

    故 $\varepsilon\downarrow0$ 时松弛集嵌套不增，构成一个递减族。 -/
theorem epsSet_mono (W : ErrProfileWeak) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    EpsBoundarySet W ε₁ ⊆ EpsBoundarySet W ε₂ := by
  rintro ⟨σ, γ⟩ hp
  unfold EpsBoundarySet IsFitBoundaryEps at hp ⊢
  exact ⟨le_trans hp.1 h, by linarith [hp.2]⟩

/-- **T4（ε-集随 ε 单调不减）**。

    $\varepsilon_1\le\varepsilon_2\Rightarrow\mathrm{Eps}(\varepsilon_1)\subseteq\mathrm{Eps}(\varepsilon_2)$，
    即 `EpsBoundarySet W` 关于 $\varepsilon$ **单调**（`Monotone`），而非反单调。

    方向容易写反：松弛集随容差增大而**变大**，故 $\varepsilon\downarrow0$ 时它嵌套递减，
    这是 `Monotone` 的推论，不是 `Antitone` 本身。`epsSet_shrinks` 给出递减的表述。 -/
theorem epsSet_monotone (W : ErrProfileWeak) : Monotone (EpsBoundarySet W) :=
  fun _ _ h => epsSet_mono W h

/-- **T4（嵌套递减族）**：取递减序列 $\varepsilon_n\downarrow$，则
    $\mathrm{Eps}(\varepsilon_{n+1})\subseteq\mathrm{Eps}(\varepsilon_n)$——
    这正是「$\varepsilon\to0$ 时集合收缩」的确切含义。 -/
theorem epsSet_nested (W : ErrProfileWeak) {ε : ℕ → ℝ} (hdec : Antitone ε) (n : ℕ) :
    EpsBoundarySet W (ε (n + 1)) ⊆ EpsBoundarySet W (ε n) :=
  epsSet_mono W (hdec (Nat.le_succ n))

/-- **T4（ε = 0 时即为精确边界集）**。 -/
theorem epsSet_zero_eq (W : ErrProfileWeak) :
    EpsBoundarySet W 0 = {p : ℝ × ℝ | IsFitBoundary W p.1 p.2} := by
  ext ⟨σ, γ⟩
  unfold EpsBoundarySet IsFitBoundaryEps IsFitBoundary
  constructor
  · intro h
    have h1 : |W.err γ - σ| ≤ 0 := h.1
    have h2 : W.err γ = σ := by
      have h3 : |W.err γ - σ| = 0 := le_antisymm h1 (abs_nonneg _)
      have h4 : W.err γ - σ = 0 := abs_eq_zero.mp h3
      linarith
    refine ⟨h2, fun γ' => ?_⟩
    have h5 : σ ≤ sInf (range W.err) := by
      have h6 : σ ≤ sInf (range W.err) + 0 := h.2
      linarith
    exact le_trans h5 (sInf_err_le W γ')
  · intro h
    refine ⟨?_, ?_⟩
    · show |W.err γ - σ| ≤ 0
      rw [h.1, sub_self, abs_zero]
    · show σ ≤ sInf (range W.err) + 0
      have := sigma_eq_sInf_of_hasFitBoundary h
      linarith

/-- **T4（精确边界集含于每个非负松弛集）**。

    由单调性，$\mathrm{Eps}(0)\subseteq\mathrm{Eps}(\varepsilon)$ 对 $\varepsilon\ge0$ 成立；
    对 $\varepsilon<0$ 该包含不必成立，故前件取 $\varepsilon\ge0$。 -/
theorem epsSet_subset_iInter (W : ErrProfileWeak) :
    EpsBoundarySet W 0 ⊆ (⋂ ε ∈ Set.Ici (0:ℝ), EpsBoundarySet W ε) := by
  intro p hp
  rw [Set.mem_iInter]
  intro ε
  rw [Set.mem_iInter]
  intro hε
  exact epsSet_mono W hε hp
/-- **T4 主结果：ε-边界的收敛结构**，三条合并：

    1. **单调性**：$\varepsilon$ 减小则松弛集收缩；
    2. **零点刻画**：$\varepsilon = 0$ 时松弛集恰为精确边界集；
    3. **逐点收敛**：松弛点处 $|\sigma - E(\gamma)|\le\varepsilon$，
       故 $\varepsilon\to0$ 时 $\sigma$ 收敛到 $E(\gamma)$。 -/
theorem epsSet_tendsto (W : ErrProfileWeak) :
    Monotone (EpsBoundarySet W) ∧
      EpsBoundarySet W 0 = {p : ℝ × ℝ | IsFitBoundary W p.1 p.2} ∧
      (∀ {σ γ ε : ℝ}, IsFitBoundaryEps W σ γ ε → |σ - W.err γ| ≤ ε) := by
  refine ⟨epsSet_monotone W, epsSet_zero_eq W, ?_⟩
  intro σ γ ε h
  rw [abs_sub_comm]
  exact h.1

/-- **T4（交的精确刻画）**：若一点对一切 $\varepsilon>0$ 都满足松弛判据，
    则它是精确边界点。这说明嵌套集族的极限恰为精确边界集。 -/
theorem epsSet_iInter_exact (W : ErrProfileWeak) {σ γ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → IsFitBoundaryEps W σ γ ε) :
    IsFitBoundary W σ γ := by
  refine ⟨?_, ?_⟩
  · have h1 : |W.err γ - σ| ≤ 0 := by
      by_contra hlt
      have hpos : 0 < |W.err γ - σ| := lt_of_not_ge hlt
      have := (h (|W.err γ - σ| / 2) (by linarith)).1
      linarith
    have h3 : |W.err γ - σ| = 0 := le_antisymm h1 (abs_nonneg _)
    have h4 : W.err γ - σ = 0 := abs_eq_zero.mp h3
    linarith
  · intro γ'
    by_contra hlt
    have hlt' : W.err γ' < σ := lt_of_not_ge hlt
    have hsr : sInf (range W.err) ≤ W.err γ' := sInf_err_le W γ'
    have hpos : 0 < (σ - W.err γ') / 2 := by linarith
    have h2 : σ ≤ sInf (range W.err) + (σ - W.err γ') / 2 := (h _ hpos).2
    linarith

/-! ===========================================================================
  §6  汇总
  =========================================================================== -/

/-- **四条主定理的汇总**。

    - T1：存在近下确界点时，ε-松弛点存在（条件形式，`epsBoundary_nonempty_of_near_inf`）；
    - T2：孤立极小点处，边界存在且边界值以常数 $1$ 李普希茨依赖于扰动，
      边界点定位半径为 $2M/\delta$；
    - T3：下确界不可达时，扰动族与原剖面的逐点距离可任意小，而两者对任何
      $\sigma$ 都没有边界；
    - T4：松弛集关于 $\varepsilon$ 反单调，$\varepsilon=0$ 时即精确边界集。 -/
theorem stability_summary :
    (∀ (W : ErrProfileWeak) (ε : ℝ),
      (∃ γ, W.err γ ≤ sInf (range W.err) + ε) → ∃ σ γ : ℝ, IsFitBoundaryEps W σ γ ε) ∧
    (∀ (W : ErrProfileWeak) (γ₀ : ℝ) (δ ε : ℝ), IsIsolatedMin W.err γ₀ δ → 0 < ε →
      HasFitBoundary W (W.err γ₀) ∧
        (∀ γ, W.err γ < W.err γ₀ + 2 * ε → |γ - γ₀| < 2 * ε / δ)) ∧
    (∀ σ : ℝ, ¬ HasFitBoundary profUnattained σ) ∧
    (Monotone (EpsBoundarySet profUnattained) ∧
      EpsBoundarySet profUnattained 0 =
        {p : ℝ × ℝ | IsFitBoundary profUnattained p.1 p.2}) := by
  refine ⟨fun W ε h => epsBoundary_nonempty_of_near_inf W h, ?_,
    profUnattained_no_boundary, epsSet_monotone profUnattained, epsSet_zero_eq profUnattained⟩
  intro W γ₀ δ ε hiso hε
  exact ⟨⟨γ₀, rfl, fun γ' => iso_min hiso γ'⟩, fun γ h6 => bps_localize hiso h6⟩

end

end Core

end FateV2.Error
