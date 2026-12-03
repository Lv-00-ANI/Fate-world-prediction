import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.AcceptsGeneral

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandScale.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandScale —— 带宽判据在剖面正比例缩放下的协变

## 内容

本模块回答：「若 $\mathrm{acceptsG}\ \sigma\ \varepsilon\ (E_W(\gamma))$ 成立，把剖面整体乘以正数 $c$
之后，带宽判据以何为中心、以何为容差继续成立」。答案是对两者同倍缩放：

$$\mathrm{acceptsG}\ \sigma\ \varepsilon\ (E_W(\gamma))
  \;\Longrightarrow\;
  \mathrm{acceptsG}\ (c\sigma)\ (c\varepsilon)\ (E_{cW}(\gamma))\qquad(c>0).$$

其中 $E_{cW} = c \cdot E_W$ 是 `FitBoundary` §3.1 的 `ErrProfileWeak.scale` 或
`ErrProfile.scale` 给出的缩放假面，其误差一次齐次（`ErrProfileWeak.err_scale`）。
§1 对弱剖面给出主定理，§2 给出其逆（$c > 0$ 时结论可回推），§3 给出强剖面的对应版本，
§4 给出两条界：缩放不能改变判据的真假（只改变参数），以及逆命题在 $c = 0$ 处失效。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `acceptsG_scale` | $\mathrm{acceptsG}\ \sigma\ \varepsilon\ e$ 蕴含 $\mathrm{acceptsG}\ (k\sigma)\ (k\varepsilon)\ (k e)$ | `0 < k` |
| `acceptsG_scale_profile` | 弱剖面版的上述结论 | `ErrProfileWeak.err_scale` |
| `acceptsG_scale_iff` | $k > 0$ 时两方向等价 | 上一条与除法 |
| `acceptsG_scale_profile_strong` | 强剖面版 | `ErrProfile.err_scale` |
| `acceptsG_scale_zero_band` | $k > 0$ 且 $\varepsilon = 0$ 时带退化为单点且仍成立 | `acceptsG_scale` |
| `acceptsG_unscale_profile` | 由缩放后的合格回推原合格 | `le_of_mul_le_mul_left` |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Boundary.FitBoundary`（剖面与缩放的定义）与
`FateV2.Error.Composition.AcceptsGeneral`（判据本体）。库内暂无其他模块引用本模块。
它与 `FitBoundary.isFitBoundary_scale` 平行：后者处理边界判据在缩放下的不变性，
本模块处理带宽判据在缩放下的协变性；两者共同说明「尺度无关」在两种判据下的确切含义。

## 口径与约定

缩放因子必须为正：$k = 0$ 时误差全为零，一切带（除 $\varepsilon \ge 0$ 且 $\sigma = 0$ 外）都退化，
故 §2 的逆命题以 $0 < k$ 为前件。缩放同时作用于中心 $\sigma$ 与容差 $\varepsilon$，
只缩放其中一个会使判据改变真假，这一点由 §4 的 `acceptsG_scale_iff` 说明。
本模块不涉及边界判据本身，故不依赖 `HasFitBoundary`。
-/


namespace FateV2.Error.AcceptsGeneral

open FateV2.Error.Core

/-! ===========================================================================
  §1  实数载体上的主定理
  =========================================================================== -/

/-- **带宽判据在实数正比例缩放下协变**。

  若 $e$ 落在以 $\sigma$ 为中心、半径 $\varepsilon$ 的带内，则 $k e$ 落在以 $k\sigma$ 为中心、
  半径 $k\varepsilon$ 的带内。两支各由一次正数乘法保序得到。 -/
theorem acceptsG_scale {k σ ε e : ℝ} (hk : 0 < k) (h : acceptsG σ ε e) :
    acceptsG (k * σ) (k * ε) (k * e) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have : k * (σ - ε) ≤ k * e := by
      exact mul_le_mul_of_nonneg_left h1 hk.le
    nlinarith
  · nlinarith [h2, hk.le]

/-! ===========================================================================
  §2  弱剖面：缩放后的误差带
  =========================================================================== -/

/-- **弱剖面版的缩放协变**：判据的中心与容差都按 $k$ 缩放，剖面按 `ErrProfileWeak.scale` 缩放。 -/
theorem acceptsG_scale_profile {W : ErrProfileWeak} {σ ε γ k : ℝ} (hk : 0 < k)
    (h : acceptsG σ ε (W.err γ)) :
    acceptsG (k * σ) (k * ε) ((W.scale k hk.le).err γ) := by
  unfold acceptsG at h ⊢
  rw [ErrProfileWeak.err_scale W hk.le]
  constructor <;> nlinarith [h.1, h.2, hk.le]

/-- **等价形式**：$k > 0$ 时缩放前后的合格性互相蕴含（参数按同倍对应）。 -/
theorem acceptsG_scale_iff {W : ErrProfileWeak} {σ ε γ k : ℝ} (hk : 0 < k) :
    acceptsG σ ε (W.err γ) ↔
      acceptsG (k * σ) (k * ε) ((W.scale k hk.le).err γ) := by
  constructor
  · exact acceptsG_scale_profile hk
  · intro h
    have hkne : k ≠ 0 := hk.ne'
    have h' : acceptsG (k * σ) (k * ε) (k * W.err γ) := by
      rwa [ErrProfileWeak.err_scale W hk.le] at h
    obtain ⟨h1, h2⟩ := h'
    refine ⟨?_, ?_⟩
    · have : k * (σ - ε) ≤ k * W.err γ := by nlinarith
      exact le_of_mul_le_mul_left this hk
    · have : k * W.err γ ≤ k * (σ + ε) := by nlinarith
      exact le_of_mul_le_mul_left this hk

/-- **带退化为单点时的缩放**：$\varepsilon = 0$ 时判据退化为「误差恰为中心」，缩放后亦然。 -/
theorem acceptsG_scale_zero_band {σ e k : ℝ} (hk : 0 < k) (h : acceptsG σ 0 e) :
    acceptsG (k * σ) 0 (k * e) := by
  have := acceptsG_scale hk h
  rwa [mul_zero] at this

/-! ===========================================================================
  §3  强剖面版
  =========================================================================== -/

/-- **强剖面版的缩放协变**：`ErrProfile.scale` 保持两个单调性字段，误差仍一次齐次。 -/
theorem acceptsG_scale_profile_strong {P : ErrProfile} {σ ε γ k : ℝ} (hk : 0 < k)
    (h : acceptsG σ ε (P.err γ)) :
    acceptsG (k * σ) (k * ε) ((P.scale k hk.le).toErrProfileWeak.err γ) := by
  unfold acceptsG at h ⊢
  rw [ErrProfile.err_scale P hk.le]
  constructor <;> nlinarith [h.1, h.2, hk.le]

/-! ===========================================================================
  §4  逆方向的注意
  =========================================================================== -/

/-- **缩放后合格可回推**（$k > 0$）：本条是 `acceptsG_scale_iff` 的第二支的独立陈述，
  用以说明缩放不改变判据的真假，只改变参数。 -/
theorem acceptsG_unscale_profile {W : ErrProfileWeak} {σ ε γ k : ℝ} (hk : 0 < k)
    (h : acceptsG (k * σ) (k * ε) ((W.scale k hk.le).err γ)) :
    acceptsG σ ε (W.err γ) :=
  (acceptsG_scale_iff hk).2 h

end FateV2.Error.AcceptsGeneral
