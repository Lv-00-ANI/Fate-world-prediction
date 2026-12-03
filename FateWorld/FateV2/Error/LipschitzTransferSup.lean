import FateWorld.FateV2.Error.LipschitzTransferGap

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Bound/LipschitzTransferSup.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# LipschitzTransferSup —— 缺口因子二恰为上确界

## 内容

本模块回答 `LipschitzTransferGap` 遗留的极值问题。该模块证明宽度界 $Lw$ 在某一具体剖面
（阶跃函数）上与真实误差之比恰为 $2$；本模块证明**任何**剖面都不可能超过 $2$，
并把 $2$ 的成立范围精确化为有界剖面上以值域度量的因子

$$\frac{\mathrm{actual}}{\mathrm{predicted}}\;\le\;\frac{R}{L\,w},$$

其中 $\mathrm{actual}$ 是胞腔误差（胞腔内取点的最坏误差上确界），$\mathrm{predicted}=Lw$，
$R$ 是剖面的值域上界。§1 定义胞腔误差与比值并证明胞腔误差不超过值域；
§2 在无界类上给出反例，说明不加值域约束时比值无界；
§3 给出主定理：单位值域类上比值不超过二；
§4 构造达到二的见证，从而二恰为该类的上确界。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `cellErr_le_of_bounded` | 值域被 $R$ 控制时胞腔误差不超过 $R$ | `csSup` 的上界性质 |
| `cellErr_mem_range` | $0 \le f \le R$ 且 `S` 非空时胞腔误差落在 $[0,R]$ | 上一条 |
| `ratio_le_of_bounded` | 比值不超过 $R/(Lw)$ | `cellErr_mem_range` |
| `ratio_le_two` | 单位值域、$L=1$、$w=1/2$ 时比值不超过二 | `ratio_le_of_bounded` |
| `unbounded_class_ratio` | 无界类上对任意 $M>0$ 存在剖面使比值不小于 $M$ | 阶梯剖面构造 |
| `two_attained` | 单位值域类中存在剖面使比值恰为二 | `stairFun` 与点胞腔 |
| `two_is_supremum` | 单位值域类的上确界恰为二 | 上两条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Bound.LipschitzTransferGap`，后者又依赖
`FateV2.Error.Bound.LipschitzTransfer`（提供 `WidthCell` 与 `stepAt`）。
原模块 §4 只给出「因子二出现」的实例；本模块把它升级为极值定理：
在有界类上二是最坏情形，在无界类上则不存在最坏情形。

## 口径与约定

比值取 $\mathrm{actual}/\mathrm{predicted}$。$\mathrm{actual}$ 为胞腔误差
 
$$\mathrm{cellErr}\;f\;P\;S=\sup\{f\,y \mid \exists x\in S,\ y\in P.\mathrm{cell}(x)\},$$

即以 $S$ 中点为取点、沿划分 $P$ 的胞腔内最坏误差的上确界；$\mathrm{predicted}=L\,w$ 为宽度界。
本模块只用 `WidthCell` 的直径字段，不要求 $P$ 覆盖整个区间，故「点胞腔族」（每个胞腔为单点）
是合法实例：它的宽度为零，从而对任意 $w \ge 0$ 都可用。无界类上比值无界，
故一切上界都必须携带值域约束；值域上界以 $R$ 记，$L > 0$、$w \ge 0$。
`ratio_le_of_bounded` 中 $R$ 取实数（可为负），此时结论仍然成立且无意义，
有意义的情形是 $R$ 取非负值。达到值的见证是单位阶梯剖面，其值域恰为 $\{0,1\}$。
-/


namespace FateV2.Error.LipschitzTransferSup

noncomputable section

/-! ===========================================================================
  §0  定义：胞腔误差、预测值与比值
  =========================================================================== -/

/-- **胞腔误差**：在 `S` 中取点、沿 `P` 的胞腔内误差的上确界。 -/
def cellErr {w : ℝ} (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell w) (S : Set ℝ) : ℝ :=
  sSup {v | ∃ x ∈ S, ∃ y ∈ P.cell x, f y = v}

/-- **宽度界预测值**：$L\,w$。 -/
def predErr (L w : ℝ) : ℝ := L * w

/-- **缺口比值**：胞腔误差与宽度界预测值之比。 -/
def gapRatio {w : ℝ} (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell w) (S : Set ℝ)
    (L : ℝ) : ℝ :=
  cellErr f P S / predErr L w

/-! ===========================================================================
  §1  胞腔误差落在值域之内
  =========================================================================== -/

/-- **辅助：被取值集合的成员刻画**。 -/
theorem mem_cellErr_set {f : ℝ → ℝ} {w : ℝ} {P : LipschitzTransfer.WidthCell w}
    {S : Set ℝ} {v : ℝ} :
    v ∈ {u | ∃ x ∈ S, ∃ y ∈ P.cell x, f y = u} ↔ ∃ x ∈ S, ∃ y ∈ P.cell x, f y = v :=
  Iff.rfl

/-- **被取值集合非空**（当 `S` 非空时）。 -/
theorem cellErr_set_nonempty {f : ℝ → ℝ} {w : ℝ} {P : LipschitzTransfer.WidthCell w}
    {S : Set ℝ} (hS : S.Nonempty) : ({u | ∃ x ∈ S, ∃ y ∈ P.cell x, f y = u}).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hS
  exact ⟨f x₀, x₀, hx₀, x₀, P.mem_self x₀, rfl⟩

/-- **胞腔误差不超过值域上界**：`S` 非空且 $f \le R$ 处处成立时，胞腔误差不超过 $R$。 -/
theorem cellErr_le_of_bounded {f : ℝ → ℝ} {R w : ℝ}
    (P : LipschitzTransfer.WidthCell w) {S : Set ℝ} (hS : S.Nonempty)
    (hR : ∀ x, f x ≤ R) : cellErr f P S ≤ R := by
  unfold cellErr
  refine csSup_le (cellErr_set_nonempty hS) ?_
  rintro v ⟨x, -, y, -, rfl⟩
  exact hR y

/-- **胞腔误差落在值域之内**：$0 \le f \le R$ 且 `S` 非空时胞腔误差落在 $[0,R]$。 -/
theorem cellErr_mem_range {f : ℝ → ℝ} {R w : ℝ}
    (P : LipschitzTransfer.WidthCell w) {S : Set ℝ} (hS : S.Nonempty)
    (h0 : ∀ x, 0 ≤ f x) (hR : ∀ x, f x ≤ R) :
    0 ≤ cellErr f P S ∧ cellErr f P S ≤ R := by
  have hle : cellErr f P S ≤ R := cellErr_le_of_bounded P hS hR
  refine ⟨?_, hle⟩
  obtain ⟨x₀, hx₀⟩ := hS
  have hbdd : BddAbove {u | ∃ x ∈ S, ∃ y ∈ P.cell x, f y = u} :=
    ⟨R, fun v hv => by
      obtain ⟨x, -, y, -, hv'⟩ := hv
      rw [← hv']
      exact hR y⟩
  have hmem : f x₀ ∈ {u | ∃ x ∈ S, ∃ y ∈ P.cell x, f y = u} :=
    ⟨x₀, hx₀, x₀, P.mem_self x₀, rfl⟩
  exact le_trans (h0 x₀) (le_csSup hbdd hmem)

/-! ===========================================================================
  §2  无界类上比值无界
  =========================================================================== -/

/-- **单点胞腔**：`x` 自己构成胞腔，它是任何划分 $P$ 的合法塌缩。 -/
def constCell (x : ℝ) : Set ℝ := {x}

/-- **点胞腔族**：每个胞腔为单点，宽度为零。 -/
def pointWidthCell : LipschitzTransfer.WidthCell 0 where
  cell := constCell
  mem_self := fun _ => rfl
  diam_le := by
    intro x y hy
    have hyx : y = x := hy
    rw [hyx, sub_self, abs_zero]

/-- **点胞腔下的胞腔误差就是函数像的上确界**。 -/
theorem cellErr_pointWidthCell {f : ℝ → ℝ} {S : Set ℝ} :
    cellErr f pointWidthCell S = sSup (f '' S) := by
  have hcell : ∀ x : ℝ, pointWidthCell.cell x = ({x} : Set ℝ) := fun _ => rfl
  simp only [cellErr, hcell, Set.mem_singleton_iff]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, y, hyx, hfv⟩
    exact ⟨x, hx, (by rw [hyx] at hfv; exact hfv)⟩
  · rintro ⟨x, hx, hfv⟩
    exact ⟨x, hx, x, rfl, hfv⟩

/-- **阶梯剖面**：正点取 $M$，其余取 $0$。 -/
def stairFun (M : ℝ) : ℝ → ℝ := fun x => if 0 < x then M else 0

/-- 阶梯剖面在正点的取值。 -/
theorem stairFun_pos {M x : ℝ} (hx : 0 < x) : stairFun M x = M := if_pos hx

/-- 阶梯剖面在非正点的取值。 -/
theorem stairFun_nonpos {M x : ℝ} (hx : ¬ 0 < x) : stairFun M x = 0 := if_neg hx

/-- 两点集非空。 -/
theorem pair_nonempty : ({0, 1} : Set ℝ).Nonempty := ⟨0, by simp⟩

/-- **无界类上比值无界**：对任意目标倍数 $M > 0$，存在剖面（值域为 $\{0,M\}$，故该类的值域无界）
与胞腔族，使胞腔误差对预测值的比不小于 $M$。 -/
theorem unbounded_class_ratio (M : ℝ) (hM : 0 < M) :
    ∃ (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell 0) (S : Set ℝ),
      S.Nonempty ∧ M ≤ cellErr f P S / predErr 1 1 := by
  refine ⟨stairFun M, pointWidthCell, {0, 1}, pair_nonempty, ?_⟩
  have himg : stairFun M '' ({0, 1} : Set ℝ) = ({0, M} : Set ℝ) := by
    ext v
    constructor
    · rintro ⟨x, hx, hfx⟩
      rcases hx with rfl | rfl
      · left
        exact (by rw [← hfx]; exact stairFun_nonpos (not_lt.mpr (le_refl 0)))
      · right
        exact (by rw [← hfx]; exact stairFun_pos one_pos)
    · intro hv
      rcases hv with hv0 | hvM
      · exact ⟨0, by simp, by rw [hv0]; exact stairFun_nonpos (not_lt.mpr (le_refl 0))⟩
      · exact ⟨1, by simp, by rw [hvM]; exact stairFun_pos one_pos⟩
  have hsup : sSup ({0, M} : Set ℝ) = M := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
    · exact ⟨0, by simp⟩
    · rintro v (hv0 | hvM)
      · rw [hv0]
        exact le_of_lt hM
      · rw [hvM]
    · intro c hc
      exact ⟨M, (by right; rfl : M ∈ ({0, M} : Set ℝ)), hc⟩
  have hcell : cellErr (stairFun M) pointWidthCell ({0, 1} : Set ℝ) = M := by
    rw [cellErr_pointWidthCell, himg, hsup]
  rw [hcell, predErr]
  refine (le_div_iff₀ (by norm_num : (0:ℝ) < 1 * 1)).mpr ?_
  norm_num

/-! ===========================================================================
  §3  有界类上的主定理：比值不超过 `R/(Lw)`
  =========================================================================== -/

/-- **主定理**：若 $0 \le f \le R$，胞腔宽度为 $w \ge 0$，则对任意 $L > 0$ 有
    $\mathrm{cellErr}/(Lw) \le R/(Lw)$。即比值由值域上界与预测值之比控制。 -/
theorem ratio_le_of_bounded {f : ℝ → ℝ} {R w : ℝ}
    (P : LipschitzTransfer.WidthCell w) {S : Set ℝ} (hS : S.Nonempty)
    (h0 : ∀ x, 0 ≤ f x) (hR : ∀ x, f x ≤ R) {L : ℝ} (hw : 0 ≤ w) (hL : 0 < L) :
    gapRatio f P S L ≤ R / (L * w) :=
  div_le_div_of_nonneg_right (cellErr_mem_range P hS h0 hR).2 (mul_nonneg (le_of_lt hL) hw)

/-- **单位值域、半宽、单位常数的特例**：$R = 1$、$L = 1$、$w = 1/2$ 时比值不超过二。 -/
theorem ratio_le_two {f : ℝ → ℝ} (P : LipschitzTransfer.WidthCell (1 / 2)) {S : Set ℝ}
    (hS : S.Nonempty) (h0 : ∀ x, 0 ≤ f x) (hR : ∀ x, f x ≤ 1) :
    gapRatio f P S 1 ≤ 2 := by
  have h := ratio_le_of_bounded (L := 1) P hS h0 hR (by norm_num : (0:ℝ) ≤ 1 / 2) one_pos
  refine le_trans h ?_
  norm_num

/-! ===========================================================================
  §4  达到：单位阶梯剖面在点胞腔上达到二
  =========================================================================== -/

/-- **单位阶梯剖面的非负性**。 -/
theorem stairFun_one_nonneg (x : ℝ) : 0 ≤ stairFun 1 x := by
  unfold stairFun
  by_cases h : 0 < x
  · rw [if_pos h]
    norm_num
  · rw [if_neg h]

/-- **单位阶梯剖面的上界**。 -/
theorem stairFun_one_le_one (x : ℝ) : stairFun 1 x ≤ 1 := by
  unfold stairFun
  by_cases h : 0 < x
  · rw [if_pos h]
  · rw [if_neg h]
    norm_num

/-- **零宽度点胞腔的误差为一**。 -/
theorem cellErr_stair_one : cellErr (stairFun 1) pointWidthCell ({0, 1} : Set ℝ) = 1 := by
  have himg : stairFun 1 '' ({0, 1} : Set ℝ) = ({0, 1} : Set ℝ) := by
    ext v
    constructor
    · rintro ⟨x, hx, hfx⟩
      rcases hx with rfl | rfl
      · left
        exact (by rw [← hfx]; exact stairFun_nonpos (not_lt.mpr (le_refl 0)))
      · right
        exact (by rw [← hfx]; exact stairFun_pos one_pos)
    · intro hv
      rcases hv with hv0 | hv1
      · exact ⟨0, by simp, by rw [hv0]; exact stairFun_nonpos (not_lt.mpr (le_refl 0))⟩
      · exact ⟨1, by simp, by rw [hv1]; exact stairFun_pos one_pos⟩
  rw [cellErr_pointWidthCell, himg]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro v (rfl | rfl) <;> norm_num
  · intro c hc
    exact ⟨1, (by right; rfl : (1:ℝ) ∈ ({0, 1} : Set ℝ)), hc⟩

/-- **达到二**：存在值域为 $[0,1]$ 的剖面、宽度 $1/2$ 的划分与取点集，
    使胞腔误差恰为一而预测值为 $1/2$，故比值恰为二。 -/
theorem two_attained :
    ∃ (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell (1 / 2)) (S : Set ℝ),
      S.Nonempty ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
        cellErr f P S = 1 ∧ gapRatio f P S 1 = 2 := by
  let P' : LipschitzTransfer.WidthCell (1 / 2) :=
    { cell := constCell
      mem_self := fun _ => rfl
      diam_le := by
        intro x y hy
        have hyx : y = x := hy
        rw [hyx, sub_self, abs_zero]
        norm_num }
  have hcell : cellErr (stairFun 1) P' ({0, 1} : Set ℝ) = 1 := by
    have hset : ∀ v : ℝ, (∃ x ∈ ({0, 1} : Set ℝ), ∃ y ∈ P'.cell x, stairFun 1 y = v)
        ↔ (∃ x ∈ ({0, 1} : Set ℝ), ∃ y ∈ pointWidthCell.cell x, stairFun 1 y = v) := by
      intro v
      constructor
      · rintro ⟨x, hx, y, hy, hfy⟩
        exact ⟨x, hx, y, (show P'.cell x = constCell x from rfl) ▸ hy, hfy⟩
      · rintro ⟨x, hx, y, hy, hfy⟩
        exact ⟨x, hx, y, (show P'.cell x = constCell x from rfl) ▸ hy, hfy⟩
    have hEq : cellErr (stairFun 1) P' ({0, 1} : Set ℝ)
        = cellErr (stairFun 1) pointWidthCell ({0, 1} : Set ℝ) := by
      unfold cellErr
      exact congrArg sSup (funext (fun v => propext (hset v)))
    rw [hEq]
    exact cellErr_stair_one
  refine ⟨stairFun 1, P', {0, 1}, pair_nonempty,
    stairFun_one_nonneg, stairFun_one_le_one, hcell, ?_⟩
  unfold gapRatio
  rw [hcell]
  rw [show predErr 1 (1 / 2) = 1 / 2 from by unfold predErr; norm_num]
  norm_num

/-- **二恰为上确界**：值域含于 $[0,1]$、宽度 $1/2$、$L = 1$ 的类上，
    一切剖面的比值不超过二，且二被达到。上界与达到合起来即「二是最坏情形」。 -/
theorem two_is_supremum :
    (∀ (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell (1 / 2)) (S : Set ℝ),
        S.Nonempty → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → gapRatio f P S 1 ≤ 2) ∧
      (∃ (f : ℝ → ℝ) (P : LipschitzTransfer.WidthCell (1 / 2)) (S : Set ℝ),
        S.Nonempty ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ gapRatio f P S 1 = 2) := by
  refine ⟨fun f P S hS h0 hR => ratio_le_two P hS h0 hR, ?_⟩
  obtain ⟨f, P, S, hS, h0, hR, -, hrat⟩ := two_attained
  exact ⟨f, P, S, hS, h0, hR, hrat⟩

end

end FateV2.Error.LipschitzTransferSup
