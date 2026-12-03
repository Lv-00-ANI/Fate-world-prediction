import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
  ## 迁移登记（自 `误差-拟合过拟合界/lib/ProperFit/Boundary/UnattainedInfeasible.lean`）
  - 来源：v3 结构化重构版（`ProperFit`，对应 Zenodo v3 发布）
  - 动作：namespace `ProperFit` → `FateV2.Error`；其余正文逐字保留
  - 状态：待编译验证
-/
namespace FateV2.Error

/-- 下确界不可达时不存在被取到的最小值。

    若可行域非空、误差有下界，且可行域内每一点的取值都严格大于下确界，
    则不存在被取到的约束最小元。 -/
theorem no_minValue_of_not_attained {E : ℕ → ℝ} {P : ℕ → Prop}
    (hne : ∃ a, P a)
    (hbdd : BddBelow {y : ℝ | ∃ a, P a ∧ E a = y})
    (hnot : ∀ a, P a → E a ≠ sInf {y : ℝ | ∃ a, P a ∧ E a = y}) :
    ¬ ∃ σ : ℝ, ∃ a, P a ∧ E a = σ ∧ ∀ b, P b → σ ≤ E b := by
  rintro ⟨σ, a, ha, hEa, hlb⟩
  -- σ 是可行域上的下界，故不超过下确界
  have hle_sInf : σ ≤ sInf {y : ℝ | ∃ a, P a ∧ E a = y} := by
    apply le_csInf
    · obtain ⟨a', ha'⟩ := hne
      exact ⟨E a', a', ha', rfl⟩
    · rintro y ⟨b, hb, rfl⟩
      exact hlb b hb
  -- 下确界是下界，故不超过 σ
  have hbdd' : BddBelow {y : ℝ | ∃ a, P a ∧ E a = y} := hbdd
  have hsInf_le : sInf {y : ℝ | ∃ a, P a ∧ E a = y} ≤ E a := by
    apply csInf_le hbdd'
    exact ⟨a, ha, rfl⟩
  rw [hEa] at hsInf_le
  -- 于是 σ = sInf，与不可达矛盾
  have heq : σ = sInf {y : ℝ | ∃ a, P a ∧ E a = y} := le_antisymm hle_sInf hsInf_le
  exact hnot a ha (hEa.trans heq)

end FateV2.Error
