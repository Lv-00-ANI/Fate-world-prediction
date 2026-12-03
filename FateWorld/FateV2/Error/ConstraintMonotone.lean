import FateWorld.FateV2.Error.VerdictUniversal

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/ConstraintMonotone.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

namespace FateV2.ErrorN

open FateV2.Error

/-- 扩大可行域只能降低约束最小元。

    设 $P_1 \subseteq P_2$。$P_1$ 上的下界在 $P_2$ 上仍为下界，故 $P_2$ 的最大下界不超过
    $P_1$ 的最大下界。载体只需预序。 -/
theorem constrainedMin_mono_feasible {α β : Type} [Preorder β]
    (f : α → β) {P₁ P₂ : α → Prop} (hsub : ∀ a, P₁ a → P₂ a)
    {σ₁ σ₂ : β} (h₁ : IsConstrainedMinValue f P₁ σ₁)
    (h₂ : IsConstrainedMinValue f P₂ σ₂) : σ₂ ≤ σ₁ := by
  obtain ⟨a₁, ha₁, hfa₁, hlb₁⟩ := h₁
  obtain ⟨a₂, ha₂, hfa₂, hlb₂⟩ := h₂
  -- σ₂ 是 P₂ 上的下界，故也是 P₁ 上的下界；对 a₁ 取值
  have hle : σ₂ ≤ f a₁ := hlb₂ a₁ (hsub a₁ ha₁)
  rw [hfa₁] at hle
  exact hle

end FateV2.ErrorN
