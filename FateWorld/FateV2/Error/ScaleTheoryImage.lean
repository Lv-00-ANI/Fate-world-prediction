import FateWorld.FateV2.Error.ScaleTheory

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/ScaleTheoryImage.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# ScaleTheoryImage —— 双正剖面的精确像集

## 内容

`Boundary/ScaleTheory` 的 `twoSided_boundary_pos` 与 `twoSided_strict_feasible_subset`
处理「两分量处处严格正」这一口径。原文诚实指出：该口径下 $\sigma = 0$ 不可达，
且只证到形如 $t^2+2$ 的值，未给出整条正半轴的刻画。

本模块补上精确刻画。记

$$\Sigma_{\text{双正}} := \{\sigma : \mathbb{R} \mid
  \exists W,\ (\forall\gamma,\ 0<W.\mathrm{bias}\,\gamma)
  \wedge (\forall\gamma,\ 0<W.\mathrm{var}\,\gamma)
  \wedge \mathrm{HasFitBoundary}\ W\ \sigma\}.$$

§1 给出通用构造 `profBothPosGen`：偏差 $\sigma + \gamma^2$、方差 $v$（$\sigma>0,\ v>0$），
其误差为 $\sigma+\gamma^2+v$、边界值 $\sigma+v$。
§2 证明像集**恰为**正半轴：$\Sigma_{\text{双正}} = (0,\infty)$，而非仅为其子集。
原文的 $\{t^2+2\}$ 恰是 $[2,\infty)$，覆盖不到 $(0,2)$。
§3 证明 $\sigma = 0$ 的不可达是结构性的而非构造的局限。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `profBothPosGen` | 偏差 $\sigma+\gamma^2$、方差 $v$ 的剖面 | 定义 |
| `profBothPosGen_err` | 其误差为 $\sigma+\gamma^2+v$ | 定义展开 |
| `profBothPosGen_boundary` | 其边界值为 $\sigma+v$，边界点在原点 | 上一条 |
| `profBothPosGen_strict` | $\sigma>0,\ v>0$ 时两分量处处严格正 | 定义 |
| `twoSidedImage` | 双正口径下的可行尺度集 | 定义 |
| `twoSided_image_subset_pos` | 左含：双正剖面的边界值严格为正 | `twoSided_boundary_pos` |
| `profBothPosGen_hits` | 每个 $\sigma>0$ 都被某个双正剖面达到 | `profBothPosGen` |
| `twoSided_image_contains_pos` | 右含：$(-\infty)$ 侧即 $(0,\infty)$ 全被覆盖 | 上一条 |
| `twoSided_image_eq_pos` | **主定理**：像集 $=(0,\infty)$ | 上两条 |
| `zero_not_in_twoSided_image` | $0$ 不在像集内 | 左含 |
| `twoSided_image_eq_positive_reals` | 主定理的另一种写法 | 上一条 |
| `image_comparison` | 误差口径 $[0,\infty)$ 与双正口径 $(0,\infty)$ 只差一点 | 主定理与 `sigma_feasible_set_eq_nonneg'` |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Boundary.ScaleTheory`，不修改其中任何内容，只在其旁新增。
`ScaleTheory` 的 `sigma_feasible_set_eq_nonneg` 给出「误差口径可行集 $=[0,\infty)$」；
本模块给出「双正口径可行集 $=(0,\infty)$」。二者说明口径的收紧恰好丢弃一个点，且只能是 $0$。

## 口径与约定

- 「两分量严格正」的口径与 `ScaleTheory` §3.1 完全一致：
  $\forall\gamma,\ 0<\mathrm{bias}\,\gamma$ 且 $\forall\gamma,\ 0<\mathrm{var}\,\gamma$。
- 边界判据沿用 `IsFitBoundary` / `HasFitBoundary` 的定义，不改动。
- 主定理陈述为集合等式，而非「子集 + 例子」。原文只证
  $\{t^2+2 : t\} = [2,\infty) \subseteq \Sigma_{\text{双正}}$；
  本模块把 $\subseteq$ 升级为 $=$，即补上 $(0,2)$ 这一段。
- 本文件不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部定理已证，`lake build FateV2.Error` 通过。
-/


namespace FateV2.Error

namespace Core

open Set

noncomputable section

/-! ===========================================================================
  §1  通用双正剖面
  =========================================================================== -/

/-- **通用双正剖面**：偏差 $= \sigma + \gamma^2$，方差恒为 $v$。

  与原文 `profTwoSidedPos` 的差别：那里偏差是 $\sigma'^2 + \gamma^2 + 1$、方差为一，
  边界值只能取 $t^2 + 2$；这里偏差以 $\sigma$ 本身为常数项、方差取任意 $v>0$，
  故边界值 $\sigma + v$ 可覆盖 $(0,\infty)$ 的每一点。

  非负性字段：$\sigma>0$ 时偏差由 `add_nonneg` 给出；方差由 $v>0$ 给出。 -/
def profBothPosGen (σ v : ℝ) (hσ : 0 ≤ σ) (hv : 0 ≤ v) : ErrProfileWeak where
  bias := fun γ => σ + γ ^ 2
  var := fun _ => v
  bias_nonneg := fun γ => add_nonneg hσ (sq_nonneg γ)
  var_nonneg := fun _ => hv

/-- 通用双正剖面的误差等于 $\sigma + \gamma^2 + v$。 -/
theorem profBothPosGen_err (σ v : ℝ) (hσ : 0 ≤ σ) (hv : 0 ≤ v) (γ : ℝ) :
    (profBothPosGen σ v hσ hv).err γ = σ + γ ^ 2 + v := by
  simp only [ErrProfileWeak.err, profBothPosGen]

/-- 通用双正剖面在 $\sigma>0,\ v>0$ 时两分量处处严格正。 -/
theorem profBothPosGen_strict (σ v : ℝ) (hσ : 0 < σ) (hv : 0 < v) :
    (∀ γ, 0 < (profBothPosGen σ v hσ.le hv.le).bias γ) ∧
      (∀ γ, 0 < (profBothPosGen σ v hσ.le hv.le).var γ) := by
  constructor
  · intro γ
    show 0 < σ + γ ^ 2
    exact add_pos_of_pos_of_nonneg hσ (sq_nonneg γ)
  · intro γ
    show 0 < v
    exact hv

/-- **通用双正剖面以 $\sigma + v$ 为边界值**，边界点在原点。 -/
theorem profBothPosGen_boundary (σ v : ℝ) (hσ : 0 < σ) (hv : 0 < v) :
    IsFitBoundary (profBothPosGen σ v hσ.le hv.le) (σ + v) 0 := by
  refine ⟨?_, ?_⟩
  · show (profBothPosGen σ v hσ.le hv.le).err 0 = σ + v
    rw [profBothPosGen_err]
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, add_zero]
  · intro γ
    rw [profBothPosGen_err]
    have h1 : (0 : ℝ) ≤ γ ^ 2 := sq_nonneg γ
    linarith

/-! ===========================================================================
  §2  双正口径下的精确像集
  =========================================================================== -/

/-- 双正口径下的可行尺度集。 -/
def twoSidedImage : Set ℝ :=
  {σ : ℝ | ∃ W : ErrProfileWeak, (∀ γ, 0 < W.bias γ) ∧ (∀ γ, 0 < W.var γ) ∧
    HasFitBoundary W σ}

/-- **左含**：双正剖面的边界值严格为正。 -/
theorem twoSided_image_subset_pos : twoSidedImage ⊆ Set.Ioi 0 := by
  rintro σ ⟨W, hb, hv, h⟩
  exact twoSided_boundary_pos hb hv h

/-- **每个正数都被某个双正剖面达到**：取 $v = 1$、
  偏差 $\sigma' + \gamma^2$ 与方差 $1$，其中 $\sigma'$ 取遍 $(0,\infty)$，
  边界值 $\sigma' + 1$ 取遍 $(1,\infty)$；再取 $v$ 任意小即可覆盖 $(0,1]$。

  这里直接用 $\sigma' = \sigma / 2$、$v = \sigma / 2$，一次覆盖全部正数。 -/
theorem profBothPosGen_hits {σ : ℝ} (hσ : 0 < σ) :
    ∃ W : ErrProfileWeak, (∀ γ, 0 < W.bias γ) ∧ (∀ γ, 0 < W.var γ) ∧
      HasFitBoundary W σ := by
  have h2 : 0 < σ / 2 := by linarith
  have hb := profBothPosGen_boundary (σ / 2) (σ / 2) h2 h2
  have he : σ / 2 + σ / 2 = σ := by ring
  refine ⟨profBothPosGen (σ / 2) (σ / 2) h2.le h2.le,
    (profBothPosGen_strict (σ / 2) (σ / 2) h2 h2).1,
    (profBothPosGen_strict (σ / 2) (σ / 2) h2 h2).2, ?_⟩
  rw [he] at hb
  exact ⟨0, hb⟩

/-- **右含**：每个正数都是双正剖面的边界值。 -/
theorem twoSided_image_contains_pos : Set.Ioi 0 ⊆ twoSidedImage := by
  rintro σ hσ
  exact profBothPosGen_hits hσ

/-- **G3 主定理：双正口径下的像集恰为正半轴**，$\Sigma_{\text{双正}} = (0,\infty)$。

  与原文 `twoSided_strict_feasible_subset` 的对比：后者只给出
  $\{t^2+2 : t\} \subseteq \Sigma_{\text{双正}}$，而 $\{t^2+2\} = [2,\infty)$，
  覆盖不到 $(0,2)$。本定理补全覆盖，并把 $\subseteq$ 升级为 $=$。 -/
theorem twoSided_image_eq_pos : twoSidedImage = Set.Ioi 0 :=
  Set.Subset.antisymm twoSided_image_subset_pos twoSided_image_contains_pos

/-- **$\sigma = 0$ 不可达**：零不在像集内。 -/
theorem zero_not_in_twoSided_image : (0 : ℝ) ∉ twoSidedImage := by
  intro h
  have hpos : (0 : ℝ) ∈ Set.Ioi 0 := twoSided_image_subset_pos h
  have hlt : (0 : ℝ) < 0 := hpos
  exact lt_irrefl 0 hlt

/-- **主定理的「正向」读法**：像集等于正实数集。 -/
theorem twoSided_image_eq_positive_reals :
    twoSidedImage = {σ : ℝ | 0 < σ} := twoSided_image_eq_pos

/-- **两个口径的对比**：误差口径的可行集是 $[0,\infty)$，双正口径的是 $(0,\infty)$，
  二者只差一个点。 -/
theorem image_comparison :
    twoSidedImage = Set.Ioi 0 ∧
      {σ : ℝ | ∃ W : ErrProfileWeak, HasFitBoundary W σ} = Set.Ici 0 :=
  ⟨twoSided_image_eq_pos, sigma_feasible_set_eq_nonneg'⟩

end

end Core

end FateV2.Error
