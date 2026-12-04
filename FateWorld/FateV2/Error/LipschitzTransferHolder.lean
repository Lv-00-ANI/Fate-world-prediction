import FateWorld.FateV2.Error.LipschitzTransfer

/-!
  ## 吸收登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Bound/LipschitzTransfer.lean` L240–L333（v3 结构化重构版）
  - 内容：**Hölder 推广** 6 条定理（v3 独有，FateV2 原本没有）
    `holder_cell_error` / `cell_error_le_of_budget` / `lipschitz_is_holder` /
    `holder_budget_le_range` / `holder_budget_at_zero` / `step_not_holder`
  - 为什么能零适配吸收：本库 `LipschitzTransfer` 的 `WidthCell` 与 `stepAt` 定义
    与 v3 **逐字相同**（已比对），故定理正文不需要任何改动
  - 对应裁决：D-021（界继续压 Hölder 泛化）/ D-022
  - 状态：待编译验证
-/


namespace FateV2.Error.LipschitzTransfer


/-- Hölder 函数在同胞腔内两点之差不超过 `L·w^α`。

    该式即 `lipschitz_cell_error` 在 `α = 1` 时的推广。 -/
theorem holder_cell_error {f : ℝ → ℝ} {L w α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y| ^ α)
    (P : WidthCell w) {x y : ℝ} (hy : y ∈ P.cell x) :
    |f x - f y| ≤ L * w ^ α := by
  calc |f x - f y| ≤ L * |x - y| ^ α := hf x y
    _ ≤ L * w ^ α := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact Real.rpow_le_rpow (abs_nonneg _) (P.diam_le hy) hα

/-- 所需档数的 Hölder 版：若 `L·(s/n)^α ≤ σ`，则同胞腔内任取代表点造成的误差不超过 `σ`。
`α = 1` 时即 `cell_error_le_of_lipschitz`。 -/
theorem cell_error_le_of_budget {f : ℝ → ℝ} {L s σ α w : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y| ^ α)
    (P : WidthCell w) (hw : w ≤ s / (n : ℝ))
    {x y : ℝ} (hy : y ∈ P.cell x)
    (hbud : L * (s / (n : ℝ)) ^ α ≤ σ) :
    |f x - f y| ≤ σ := by
  calc |f x - f y| ≤ L * w ^ α := holder_cell_error hL hα hf P hy
    _ ≤ L * (s / (n : ℝ)) ^ α := by
        apply mul_le_mul_of_nonneg_left _ hL
        have hw0 : 0 ≤ w := le_trans (abs_nonneg _) (P.diam_le hy)
        exact Real.rpow_le_rpow hw0 hw hα
    _ ≤ σ := hbud

/-- `α = 1` 退化为 Lipschitz 条件：Hölder 条件族确实包含 §2 的情形。 -/
theorem lipschitz_is_holder {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    ∀ x y : ℝ, |f x - f y| ≤ L * |x - y| ^ (1 : ℝ) := by
  intro x y
  simpa using hf x y

/-- 预算的上限：`α` 越小预算越松，但不超过 `L`。

    在归一化区间上（`0 ≤ s/n ≤ 1`），`(s/n)^α ≤ 1`，故 `L·(s/n)^α ≤ L`。
    超过 `L` 的部分不携带任何信息。 -/
theorem holder_budget_le_range {L x α : ℝ} (hL : 0 ≤ L) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hα : 0 ≤ α) :
    L * x ^ α ≤ L := by
  have h : x ^ α ≤ 1 := by
    have h1 : x ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hx0 hx1 hα
    simpa using h1
  calc L * x ^ α ≤ L * 1 := by
        exact mul_le_mul_of_nonneg_left h hL
    _ = L := mul_one L

/-- `α = 0` 的退化：预算恰为 `L`，与档数 `n` 无关。

    这是「`α` 越小越松」的极限：假设退化为仅有界性时，判据对分辨率不再提出任何要求。 -/
theorem holder_budget_at_zero (L s : ℝ) {n : ℕ} :
    L * (s / (n : ℝ)) ^ (0 : ℝ) = L := by
  rw [Real.rpow_zero, mul_one]

/-- 阶跃函数对任意 `α > 0` 都不满足该 Hölder 界。

    取跳变点 `c` 与左邻点 `c − d`，函数值之差恒为 1，而 `d^α → 0`，
    故任何 `L` 都挡不住充分小的 `d`。

    与 §4 的 `step_no_decay` 合起来给出本节的结构性结论：
    Hölder 推广没有反驳该反例，只是使反例不再满足前件。 -/
theorem step_not_holder (c : ℝ) (L : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ x y : ℝ, L * |x - y| ^ α < |stepAt c x - stepAt c y| := by
  have hα0 : 0 ≤ α := le_of_lt hα
  have hαne : α ≠ 0 := ne_of_gt hα
  set M : ℝ := |L| + 2 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  set d : ℝ := (1 / M) ^ (1 / α) with hd
  have hbase : 0 < 1 / M := by positivity
  have hdpos : 0 < d := by rw [hd]; exact Real.rpow_pos_of_pos hbase _
  refine ⟨c, c - d, ?_⟩
  have hylt : c - d < c := by linarith
  have hval : |stepAt c c - stepAt c (c - d)| = 1 := by
    rw [stepAt_of_ge (le_refl c), stepAt_of_lt hylt]
    norm_num
  rw [hval]
  have hdist : |c - (c - d)| = d := by
    rw [show c - (c - d) = d by ring, abs_of_pos hdpos]
  rw [hdist]
  -- d ^ α = 1 / M
  have hdα : d ^ α = 1 / M := by
    rw [hd, ← Real.rpow_mul (le_of_lt hbase)]
    have : (1 / α) * α = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hdα]
  -- L · (1/M) < 1
  have hLM : L / M < 1 := by
    rw [div_lt_one hM0]
    have : L ≤ |L| := le_abs_self L
    rw [hM]; linarith
  rw [mul_one_div]
  linarith

end FateV2.Error.LipschitzTransfer
