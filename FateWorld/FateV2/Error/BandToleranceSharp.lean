import FateWorld.FateV2.Error.BandComposition

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandToleranceSharp.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandToleranceSharp —— 容差之和在每一对容差上都是紧的

## 内容

`BandComposition` 的 `acceptsG_add_tight` 只给出一个实例：$\sigma_1=\sigma_2=0$、
$\varepsilon_1=\varepsilon_2=1$、$e_1=e_2=1$，说明 $2$ 不能被更小的容差替代。
本模块把该实例推广到**任意一对容差**：对任意 $\varepsilon_1,\varepsilon_2 \ge 0$，
存在 $\sigma_1,\sigma_2,e_1,e_2$ 使两条带均合格，而

$$\forall \tau < \varepsilon_1+\varepsilon_2,\quad
  \lnot\,\mathrm{acceptsG}\ (\sigma_1+\sigma_2)\ \tau\ (e_1+e_2).$$

即容差之和 $\varepsilon_1+\varepsilon_2$ 在**每一对**$(\varepsilon_1,\varepsilon_2)$ 处都是最紧的，
而非仅在 $(1,1)$ 处。§1 给出主定理，§2 给出取到边界的等号情形（$\tau = \varepsilon_1+\varepsilon_2$ 合格），
二者合起来把紧性刻画为「$\varepsilon_1+\varepsilon_2$ 是使复合结论成立的最小容差」。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `acceptsG_add_tight_general` | 任意 $\varepsilon_1,\varepsilon_2 \ge 0$ 处存在反例，$\tau < \varepsilon_1+\varepsilon_2$ 均失败 | `acceptsG` 的定义 |
| `acceptsG_add_tight_general'` | 反例可取 $\sigma_1=\sigma_2=0$、$e_i=\varepsilon_i$ | 上一条 |
| `band_sum_sharp` | $\varepsilon_1+\varepsilon_2$ 合格而任何更小者不合格 | `acceptsG_add` 与上一条 |
| `acceptsG_add_tight` | 原 `BandComposition` 的 $(1,1)$ 实例是本定理的特例 | 上一条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Composition.BandComposition`。原模块的 §3 只说明容差之和「不能取更小」
在该模块选定的一个点成立；本模块说明对容差对空间的**每一点**都成立，
故「容差之和是最紧的可证界」这句话不再附带「至少在一个实例上」的限定，
而是一个关于容差对的逐点命题。

## 口径与约定

容差取非负实数（$\varepsilon_i \ge 0$），这与 `acceptsG_self_of_nonneg` 的前件一致：
中心点合格需要该条件。反例的取法是 $\sigma_i = 0$、$e_i = \varepsilon_i$，
此时下支 $\sigma_i - \varepsilon_i = -\varepsilon_i \le \varepsilon_i = e_i$（由 $\varepsilon_i \ge 0$ 保证），
上支 $e_i = \varepsilon_i \le \varepsilon_i = \sigma_i + \varepsilon_i$ 平凡成立。
复合后上支为 $e_1 + e_2 = \varepsilon_1+\varepsilon_2 \le \tau$，故 $\tau < \varepsilon_1+\varepsilon_2$ 必然失败。
$\varepsilon_1+\varepsilon_2 = 0$ 时结论退化：不存在 $\tau < 0$，命题在这种情况下空真，
这与「容差之和为零时带退化为单点、不需要裕度」一致。
-/


namespace FateV2.Error.AcceptsGeneral

/-! ===========================================================================
  §1  每一对容差处都有反例
  =========================================================================== -/

/-- **容差之和在每一对容差处都是紧的（主定理）**。

  对任意 $\varepsilon_1,\varepsilon_2 \ge 0$，存在 $\sigma_1,\sigma_2,e_1,e_2$ 使
  $\mathrm{acceptsG}\ \sigma_1\ \varepsilon_1\ e_1$ 与
  $\mathrm{acceptsG}\ \sigma_2\ \varepsilon_2\ e_2$ 同时成立，
  而使复合结论成立的容差不能小于 $\varepsilon_1+\varepsilon_2$：
  任何 $\tau < \varepsilon_1+\varepsilon_2$ 都有
  $\lnot\,\mathrm{acceptsG}\ (\sigma_1+\sigma_2)\ \tau\ (e_1+e_2)$。

  这正是 `acceptsG_add_tight` 在 $(1,1)$ 处所述内容的逐点版本。 -/
theorem acceptsG_add_tight_general {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    ∃ σ₁ σ₂ e₁ e₂ : ℝ,
      acceptsG σ₁ ε₁ e₁ ∧ acceptsG σ₂ ε₂ e₂ ∧
        ∀ τ : ℝ, τ < ε₁ + ε₂ →
          ¬ acceptsG (σ₁ + σ₂) τ (e₁ + e₂) := by
  refine ⟨0, 0, ε₁, ε₂, ?_, ?_, ?_⟩
  · -- 下支 `0 - ε₁ = -ε₁ ≤ ε₁`（用 `ε₁ ≥ 0`），上支 `ε₁ ≤ 0 + ε₁`
    refine ⟨?_, ?_⟩
    · rw [zero_sub]
      exact (by linarith : -ε₁ ≤ ε₁)
    · rw [zero_add]
  · refine ⟨?_, ?_⟩
    · rw [zero_sub]
      exact (by linarith : -ε₂ ≤ ε₂)
    · rw [zero_add]
  · intro τ hτ hacc
    have hhi : ε₁ + ε₂ ≤ (0 : ℝ) + 0 + τ := hacc.2
    have hlt : (0 : ℝ) + 0 + τ < ε₁ + ε₂ := by
      rw [zero_add, zero_add]
      exact hτ
    exact absurd hhi (not_le.mpr hlt)

/-- **反例的规范形**：可取 $\sigma_1=\sigma_2=0$、$e_i=\varepsilon_i$。 -/
theorem acceptsG_add_tight_general' {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    acceptsG 0 ε₁ ε₁ ∧ acceptsG 0 ε₂ ε₂ ∧
      ∀ τ : ℝ, τ < ε₁ + ε₂ → ¬ acceptsG 0 τ (ε₁ + ε₂) := by
  -- σ = 0 时判据化为 -ε ≤ e 与 e ≤ ε
  have hself : ∀ {ε : ℝ}, 0 ≤ ε → acceptsG 0 ε ε := by
    intro ε hε
    exact ⟨by rw [zero_sub]; exact (by linarith : -ε ≤ ε), by rw [zero_add]⟩
  refine ⟨hself h₁, hself h₂, ?_⟩
  intro τ hτ hacc
  have hhi : ε₁ + ε₂ ≤ (0 : ℝ) + τ := hacc.2
  have hlt : (0 : ℝ) + τ < ε₁ + ε₂ := by
    rw [zero_add]
    exact hτ
  exact absurd hhi (not_le.mpr hlt)
/-! ===========================================================================
  §2  边界的等号与由旧实例的特化
  =========================================================================== -/

/-- **容差之和恰为最小可证容差**：$\tau = \varepsilon_1+\varepsilon_2$ 时复合结论成立，
  任何更小的 $\tau$ 不成立。前者是 `acceptsG_add`，后者是主定理。 -/
theorem band_sum_sharp {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    (∀ σ₁ σ₂ e₁ e₂ : ℝ, acceptsG σ₁ ε₁ e₁ → acceptsG σ₂ ε₂ e₂ →
        acceptsG (σ₁ + σ₂) (ε₁ + ε₂) (e₁ + e₂)) ∧
      (∃ σ₁ σ₂ e₁ e₂ : ℝ,
        acceptsG σ₁ ε₁ e₁ ∧ acceptsG σ₂ ε₂ e₂ ∧
          ∀ τ : ℝ, τ < ε₁ + ε₂ → ¬ acceptsG (σ₁ + σ₂) τ (e₁ + e₂)) := by
  refine ⟨fun a b c d ha hb => acceptsG_add ha hb, ?_⟩
  obtain ⟨σ₁, σ₂, e₁, e₂, ha, hb, hc⟩ := acceptsG_add_tight_general h₁ h₂
  exact ⟨σ₁, σ₂, e₁, e₂, ha, hb, hc⟩

/-- **原实例是本定理的特例**：取 $\varepsilon_1 = \varepsilon_2 = 1$，
  主定理给出 $\sigma_1=\sigma_2=0$、$e_1=e_2=1$ 的反例，即 `acceptsG_add_tight` 的内容。 -/
theorem acceptsG_add_tight_from_general :
    acceptsG (0 : ℝ) 1 1 ∧ acceptsG (0 : ℝ) 1 1 ∧
      acceptsG (0 : ℝ) 2 2 ∧
      ∀ τ : ℝ, τ < 2 → ¬ acceptsG (0 : ℝ) τ 2 := by
  classical
  have h11 : acceptsG (0 : ℝ) 1 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨h11, h11, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro τ hτ hacc
  have hhi : (2 : ℝ) ≤ 0 + τ := hacc.2
  have hlt : (0 : ℝ) + τ < 2 := by
    rw [zero_add]
    exact hτ
  exact absurd hhi (not_le.mpr hlt)

/-- **零容差处的退化**：$\varepsilon_1=\varepsilon_2=0$ 时反例命题空真，
  复合不需要任何裕度（与 `acceptsG_add_zero` 一致）。 -/
theorem zero_tolerance_no_gap :
    ∀ τ : ℝ, τ < (0 : ℝ) + 0 → ¬ acceptsG (0 : ℝ) τ 0 := by
  intro τ hτ h
  have hhi : (0 : ℝ) ≤ 0 + τ := h.2
  rw [zero_add] at hhi
  have hlt : (0 : ℝ) + 0 = (0 : ℝ) := zero_add 0
  have hτ' : τ < (0 : ℝ) := by
    rw [hlt] at hτ
    exact hτ
  exact absurd hhi (not_le.mpr hτ')

end FateV2.Error.AcceptsGeneral
