import FateWorld.FateV2.Error.FitBoundary

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/ProfileDetermined.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

namespace FateV2.Error.Core

/-- 若两个剖面的误差函数处处相同，则边界存在性同真同假。

    `HasFitBoundary` 的定义只读取 `W.err`，不含剖面的其他成分，故误差函数相同即等价。 -/
theorem hasFitBoundary_congr {W₁ W₂ : ErrProfileWeak}
    (heq : ∀ x, W₁.err x = W₂.err x) (σ : ℝ) :
    HasFitBoundary W₁ σ ↔ HasFitBoundary W₂ σ := by
  unfold HasFitBoundary
  constructor
  · rintro ⟨γ, h1, h2⟩
    exact ⟨γ, by rw [← heq]; exact h1, fun γ' => by rw [← heq]; exact h2 γ'⟩
  · rintro ⟨γ, h1, h2⟩
    exact ⟨γ, by rw [heq]; exact h1, fun γ' => by rw [heq]; exact h2 γ'⟩

/-- 不存在「误差函数相同而边界存在性相反」的两个剖面。 -/
theorem separation_of_profiles_impossible :
    ¬ ∃ (W₁ W₂ : ErrProfileWeak) (σ : ℝ),
      (∀ x, W₁.err x = W₂.err x) ∧ HasFitBoundary W₁ σ ∧ ¬ HasFitBoundary W₂ σ := by
  rintro ⟨W₁, W₂, σ, heq, h1, h2⟩
  exact h2 ((hasFitBoundary_congr heq σ).mp h1)

end FateV2.Error.Core
