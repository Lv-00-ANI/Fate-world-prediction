import FateWorld.FateV2.Error.FitBoundary

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/UniversalBoundary.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# UniversalBoundary —— 全空间上的边界唯一性

## 内容

本模块把唯一性结论从存在某个边界值推进到全空间形式。对严格凸的误差剖面，
满足边界判据的点唯一存在，且该唯一性与边界值的具体取值无关；
对指数型剖面，模块给出边界点存在当且仅当边界值恰等于该剖面在原点处取值的精确刻画。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `univ_existsUnique_isFitBoundary_of_strictConvexOn` | 严格凸剖面的边界点在全集上唯一存在 | 严格凸函数的极小点唯一 |
| `univ_profExp_boundary_iff` | 指数剖面的边界点存在当且仅当边界值等于其在原点处的取值 | 指数剖面的显式形式与实指数不等式 |

## 与整体结构的关系

本模块依赖边界判据与信息完备性模块所提供的唯一性工具，库内其余模块不引用本模块。
它对应边界唯一性这一环节的汇总：把局部的唯一性结论整理为可直接引用的全空间形式。

## 口径与约定

全空间指实数集，不使用局部化的边界判据。
严格凸性是充分条件，本模块不主张其必要性。
指数剖面的误差取 $\exp(\gamma)$，它严格凸且下确界为零而不可达，
故其唯一可能的边界值是原点处的取值。
-/




namespace FateV2.Error
namespace UniversalBoundary

open Set (univ)

/-- 全称形式：严格凸剖面满足边界判据的边界点唯一存在，对所有剖面与边界值成立。 -/
theorem univ_existsUnique_isFitBoundary_of_strictConvexOn
    {W : Core.ErrProfileWeak} {σ : ℝ}
    (hcvx : StrictConvexOn ℝ (univ : Set ℝ) (fun γ => W.err γ)) :
    Core.HasFitBoundary W σ → ∃! γ, Core.IsFitBoundary W σ γ :=
  fun hex => Core.existsUnique_isFitBoundary_of_strictConvexOn hcvx hex

/-- 全称形式：指数剖面在任意边界值下存在边界的完整刻画。

  该式给出充要条件，而不只断言某一特定边界值处的存在性。 -/
theorem univ_profExp_boundary_iff :
    ∀ σ : ℝ, Core.HasFitBoundary Core.profExp.toErrProfileWeak σ ↔ σ = 2 := by
  intro σ
  constructor
  · rintro ⟨γ, hγ⟩
    have h0 : Core.profExp.toErrProfileWeak.err 0 = 2 := by
      have := Core.profExp_err 0
      rw [this]; norm_num
    have hlow : σ ≤ Core.profExp.toErrProfileWeak.err 0 := hγ.2 0
    rw [h0] at hlow
    have heq : σ = Core.profExp.toErrProfileWeak.err γ := hγ.1.symm
    have h1' := Core.profExp_err γ
    rw [h1'] at heq
    have hprod : Real.exp γ * Real.exp (-γ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hp : 0 < Real.exp γ := Real.exp_pos γ
    have hge : 2 ≤ Real.exp γ + Real.exp (-γ) := by
      have hsq : 0 ≤ (Real.exp γ - 1) ^ 2 := sq_nonneg _
      have hkey : 0 ≤ (Real.exp γ + Real.exp (-γ) - 2) * Real.exp γ := by
        nlinarith [hsq, hprod]
      nlinarith [hkey, hp]
    linarith [hge, hlow, heq]
  · rintro rfl
    obtain ⟨γ, hγ, -⟩ := Core.profExp_unique_boundary_two
    exact ⟨γ, hγ⟩

end UniversalBoundary
end FateV2.Error

