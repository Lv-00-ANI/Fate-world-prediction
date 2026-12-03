import FateWorld.FateV2.Error.AcceptsGeneral

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandComposition.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandComposition —— 误差带在加法下的复合，及其失败边界

## 内容

本模块回答「误差带是否可复合」这一问题的**肯定**方向，并给出其成立的精确条件。
判据为

$$\mathrm{acceptsG}\ \sigma\ \varepsilon\ e := \sigma - \varepsilon \le e \wedge e \le \sigma + \varepsilon .$$

§1 证明主复合律：

$$\mathrm{acceptsG}\ \sigma_1\ \varepsilon_1\ e_1 \;\wedge\;
  \mathrm{acceptsG}\ \sigma_2\ \varepsilon_2\ e_2
  \;\Longrightarrow\;
  \mathrm{acceptsG}\ (\sigma_1+\sigma_2)\ (\varepsilon_1+\varepsilon_2)\ (e_1+e_2).$$

即**中心相加、容差相加、误差相加**。故误差带确实可复合，且复合是无损的：容差不需要放大，
不需要额外的裕度，也不需要任何关于误差符号的假设。§2 把复合推广到任意有限族，
容差为各容差之和。§3 给出复合不成立的精确边界：容差**不能**用 $\max$ 或任何小于和的量代替，
本模块给出一个具体三元组使 $\varepsilon_1 + \varepsilon_2$ 是紧的。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `sub_add_sub` | $a+b-(c+d) = (a-c)+(b-d)$ | `abel` |
| `add_add_add` | $(a+c)+(b+d) = a+b+(c+d)$ | `abel` |
| `add_le_add_right_comm` | $x \le y \Rightarrow x+z \le y+z$ | `AddLeftMono` |
| `add_le_add_left_comm` | $x \le y \Rightarrow z+x \le z+y$ | `AddRightMono` |
| `acceptsG_add` | 两条已合格误差之和合格于中心与容差之和 | 上四条 |
| `acceptsG_sum` | 有限族的复合 | `Finset` 归纳 |
| `acceptsG_add_tight` | 容差之和是紧的：存在实例使更小的容差不合格 | 显式数值 |
| `acceptsG_add_zero` | 与零带复合退化为原判据 | `acceptsG_add` |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Composition.AcceptsGeneral`。它与 `Bound/ErrorBound` 的
`error_bound_compose_perturbations` 平行：后者在符号判据上陈述「两段扰动可合并」，
本模块在带宽判据上陈述「两段误差带可相加」。二者共同说明误差预算在加法下是可加的，
这是 `Bound/ChainErrorBudget` 中链式预算的理论来源。

## 口径与约定

复合律的载体是交换加法群：结论中 $\sigma_1+\sigma_2$ 与 $\varepsilon_1+\varepsilon_2$
的两个操作数来自不同判据实例，没有交换律就无法把 $(\sigma_1-\varepsilon_1)+(\sigma_2-\varepsilon_2)$
与 $\sigma_1+\sigma_2-(\varepsilon_1+\varepsilon_2)$ 对齐。容差之和是**最紧**的可证界：
§3 的实例表明更小的容差会失败，故本模块不声称可以取 $\max$ 或 $\sqrt{\varepsilon_1^2+\varepsilon_2^2}$，
后两者在一般情形下不成立。误差的符号不作假设：复合对正、负、异号误差同样成立。
-/


namespace FateV2.Error.AcceptsGeneral

/-! ===========================================================================
  §1  两条带的和
  =========================================================================== -/

/-- 差与差的相加：$a + b - (c + d) = (a - c) + (b - d)$。 -/
theorem sub_add_sub {β : Type} [AddCommGroup β] (a b c d : β) :
    a + b - (c + d) = (a - c) + (b - d) := by abel

/-- 两段和的重新括起：$(a + c) + (b + d) = a + b + (c + d)$。 -/
theorem add_add_add {β : Type} [AddCommGroup β] (a b c d : β) :
    (a + c) + (b + d) = a + b + (c + d) := by abel

/-- 右加在同一侧：$x \le y \Rightarrow x + z \le y + z$。 -/
theorem add_le_add_right_comm {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    {x y z : β} (h : x ≤ y) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_right h z

/-- 左加在同一侧：$x \le y \Rightarrow z + x \le z + y$。 -/
theorem add_le_add_left_comm {β : Type} [AddCommGroup β] [LE β] [AddRightMono β]
    {x y z : β} (h : x ≤ y) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]
  exact add_le_add_left h z

/-- **主复合律：两条已合格的误差带之和落在中心与容差之和的带内**。

  $$\mathrm{acceptsG}\ \sigma_1\ \varepsilon_1\ e_1,\quad
    \mathrm{acceptsG}\ \sigma_2\ \varepsilon_2\ e_2
    \;\Longrightarrow\;
    \mathrm{acceptsG}\ (\sigma_1+\sigma_2)\ (\varepsilon_1+\varepsilon_2)\ (e_1+e_2).$$

  证明是两条平行不等式的相加：下支由
  $(\sigma_1-\varepsilon_1)+(\sigma_2-\varepsilon_2) \le e_1 + e_2$，
  上支由 $e_1+e_2 \le (\sigma_1+\varepsilon_1)+(\sigma_2+\varepsilon_2)$，
  再用 `sub_add_sub` 与 `add_add_add` 对齐到判据的形状。

  本条**不需要**关于 $e_1$、$e_2$ 符号的任何假设，也不需要「带不重叠」之类的额外条件。 -/
theorem acceptsG_add {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β] [AddRightMono β]
    [IsTrans β (fun x y => x ≤ y)] {σ₁ ε₁ σ₂ ε₂ e₁ e₂ : β}
    (h₁ : acceptsG σ₁ ε₁ e₁) (h₂ : acceptsG σ₂ ε₂ e₂) :
    acceptsG (σ₁ + σ₂) (ε₁ + ε₂) (e₁ + e₂) := by
  obtain ⟨h1a, h1b⟩ := h₁
  obtain ⟨h2a, h2b⟩ := h₂
  constructor
  · have s1 : (σ₁ - ε₁) + (σ₂ - ε₂) ≤ e₁ + (σ₂ - ε₂) := add_le_add_right_comm h1a
    have s2 : e₁ + (σ₂ - ε₂) ≤ e₁ + e₂ := add_le_add_left_comm h2a
    rw [sub_add_sub]
    exact IsTrans.trans _ _ _ s1 s2
  · have s1 : e₁ + e₂ ≤ (σ₁ + ε₁) + e₂ := add_le_add_right_comm h1b
    have s2 : (σ₁ + ε₁) + e₂ ≤ (σ₁ + ε₁) + (σ₂ + ε₂) := add_le_add_left_comm h2b
    rw [← add_add_add]
    exact IsTrans.trans _ _ _ s1 s2

/-- **与零带复合**：$\varepsilon_2 = 0$ 且 $e_2 = \sigma_2 = 0$ 时复合退化为原判据。 -/
theorem acceptsG_add_zero {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β] [AddRightMono β]
    [IsTrans β (fun x y => x ≤ y)] [Std.Refl (fun x y : β => x ≤ y)] {σ₁ ε₁ e₁ : β}
    (h₁ : acceptsG σ₁ ε₁ e₁) :
    acceptsG (σ₁ + 0) (ε₁ + 0) (e₁ + 0) := by
  have h₀ : acceptsG (0 : β) 0 0 :=
    ⟨(sub_zero (0 : β)).symm ▸ Std.Refl.refl 0,
      (add_zero (0 : β)).symm ▸ Std.Refl.refl 0⟩
  exact acceptsG_add h₁ h₀

/-! ===========================================================================
  §2  有限族的复合
  =========================================================================== -/

/-- **有限族复合**：若每个 $i \in s$ 上 $\mathrm{acceptsG}\ \sigma_i\ \varepsilon_i\ e_i$，
  则和合格于中心之和与容差之和。 -/
theorem acceptsG_sum {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β] [AddRightMono β]
    [IsTrans β (fun x y => x ≤ y)] [Std.Refl (fun x y : β => x ≤ y)] {ι : Type*}
    (s : Finset ι) (σ ε e : ι → β) (h : ∀ i ∈ s, acceptsG (σ i) (ε i) (e i)) :
    acceptsG (∑ i ∈ s, σ i) (∑ i ∈ s, ε i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨(sub_zero (0 : β)).symm ▸ Std.Refl.refl 0,
        (add_zero (0 : β)).symm ▸ Std.Refl.refl 0⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact acceptsG_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ===========================================================================
  §3  容差之和的紧性
  =========================================================================== -/

/-- **容差之和不能取更小**：在 $\mathbb{R}$ 上取 $\sigma_1 = \sigma_2 = 0$、
  $\varepsilon_1 = \varepsilon_2 = 1$、$e_1 = e_2 = 1$，
  则两条判据均合格，而容差之和为 $2$；若把容差换成任何 $< 2$ 的值，
  中心仍取 $0$ 时上支 $e_1 + e_2 = 2 \le \tau$ 即失败。 -/
theorem acceptsG_add_tight :
    acceptsG (0 : ℝ) 1 1 ∧ acceptsG (0 : ℝ) 1 1 ∧
      acceptsG (0 : ℝ) 2 2 ∧
      ∀ τ : ℝ, τ < 2 → ¬ acceptsG (0 : ℝ) τ 2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro τ hτ h
  have h2 : (2 : ℝ) ≤ 0 + τ := h.2
  linarith

/-- **复合律在实数上的显式实例**：两条带宽为一的带之和给出带宽为二的带。 -/
theorem acceptsG_add_real {σ₁ ε₁ σ₂ ε₂ e₁ e₂ : ℝ}
    (h₁ : acceptsG σ₁ ε₁ e₁) (h₂ : acceptsG σ₂ ε₂ e₂) :
    acceptsG (σ₁ + σ₂) (ε₁ + ε₂) (e₁ + e₂) :=
  acceptsG_add h₁ h₂

end FateV2.Error.AcceptsGeneral
