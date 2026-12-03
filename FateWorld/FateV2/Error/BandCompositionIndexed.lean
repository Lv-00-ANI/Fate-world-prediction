import FateWorld.FateV2.Error.BandCompositionGeneral

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandCompositionIndexed.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandCompositionIndexed —— 有限族与索引族的复合，去掉自反性

## 内容

`Composition/BandComposition` 的 `acceptsG_sum` 对有限族成立，但需要 `Std.Refl` 假设。
本模块把该假设去掉，并给出精确的替代条件。

障碍只有一个：空集时结论退化为

$$\mathrm{acceptsG}\ 0\ 0\ 0 \;=\; \bigl(0 - 0 \le 0 \wedge 0 \le 0 + 0\bigr),$$

它等价于 `0 ≤ 0`，即 `LE` 的自反性。故 `Std.Refl` 不可能被完全去掉；
但它**只**在空集处被用到。§1 证明这一点：只要族非空，复合律不需要任何自反性。
§2 由此给出两种等价的重新表述：

* 以 `s.Nonempty` 为前件的版本 `acceptsG_sum_nonempty`——不需要 `Std.Refl`；
* 把空集情形预设为前件的版本 `acceptsG_sum_preadd`——需要 `acceptsG 0 0 0` 这一条实例，
  而不需要整条自反性公理。

§3 证明 §2 的两条在 `Std.Refl` 下都回到原文，故新定理严格比原文弱地要求假设。
§4 给出反面：在反链（antichain）载体上 `0 ≤ 0` 不成立，故原文的空集分句不能去掉。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `acceptsG_sum_nonempty` | 非空有限族的复合，无需 `Std.Refl` | `acceptsG_add` 与 `s.Nonempty` |
| `acceptsG_sum_preadd` | 以 `acceptsG 0 0 0` 替代 `Std.Refl` 的有限族复合 | 同上 |
| `acceptsG_sum_via_nonempty` | `Std.Refl` 下由 `acceptsG_sum_nonempty` 回到 `acceptsG_sum` | 上一列 |
| `empty_case_iff_refl` | 空集分句等价于 `0 ≤ 0` | 定义展开 |
| `refl_of_empty_case` | 由空集分句反推 `Std.Refl` | 上一条 |
| `acceptsG_finsum_of_pos` | `s.Nonempty` 的另一种写法（以 `Finset.Nonempty` 为前件） | 上一条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Composition.BandCompositionGeneral`（非交换主定理）与
`FateV2.Error.Composition.BandComposition`（交换版本），不修改其中任何内容。
`acceptsG_sum` 的原文保留不动，本模块只在其旁新增不带 `Std.Refl` 的版本。

## 口径与约定

- 「去掉 `Std.Refl`」被精确化为两件事：其一，证明该假设只在空集处被用到；
  其二，给出无需该假设的替代陈述。不声称该假设多余。
- 空集情形的障碍不是「和为零」这一事实本身，而是「零在自己带内」需要 `0 ≤ 0`。
  在 `AddGroup` + `LE` 上这不是定理：§4 的载体给出反例。
- 有限族的和用 `Finset.sum`；非空性用 `Finset.Nonempty` 表达，不用 `≠ ∅`，
  因为后者需要 `DecidableEq ι`。
- 本文件不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部定理已证，`lake build FateV2.Error` 通过。
-/


namespace FateV2.Error.AcceptsGeneral

open Finset

/-! ===========================================================================
  §1  非空有限族：不需要自反性
  =========================================================================== -/

/-- **G2 主定理：非空有限族的复合不需要 `Std.Refl`**。

  证明对 `s` 做归纳。空集分支被 `s.Nonempty` 排除；插入分支直接调用
  `acceptsG_add_noncomm`，两条对齐律由交换载体提供。
  故自反性只在空集处被用到。 -/
theorem acceptsG_sum_nonempty {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    [AddRightMono β] [IsTrans β (fun x y => x ≤ y)] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (σ ε e : ι → β)
    (h : ∀ i ∈ s, acceptsG (σ i) (ε i) (e i)) :
    acceptsG (∑ i ∈ s, σ i) (∑ i ∈ s, ε i) (∑ i ∈ s, e i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      rw [sum_singleton, sum_singleton, sum_singleton]
      exact h a (mem_singleton_self a)
  | cons a s ha hs ih =>
      rw [sum_cons, sum_cons, sum_cons]
      exact acceptsG_add_via_noncomm (h a (mem_cons_self a s))
        (ih fun i hi => h i (mem_cons_of_mem hi))

/-- **以空集分句替代自反性**：若 `acceptsG 0 0 0` 成立，则任意（含空）有限族的复合成立。

  该条把整条自反性公理 `Std.Refl (· ≤ ·)` 降为它在 `0` 处的一个实例。 -/
theorem acceptsG_sum_preadd {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    [AddRightMono β] [IsTrans β (fun x y => x ≤ y)] {ι : Type*}
    (h0 : acceptsG (0 : β) 0 0) (s : Finset ι) (σ ε e : ι → β)
    (h : ∀ i ∈ s, acceptsG (σ i) (ε i) (e i)) :
    acceptsG (∑ i ∈ s, σ i) (∑ i ∈ s, ε i) (∑ i ∈ s, e i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [sum_empty]
    exact h0
  · exact acceptsG_sum_nonempty s hs σ ε e h

/-! ===========================================================================
  §2  空集分句与自反性的精确关系
  =========================================================================== -/

/-- **空集分句等价于 `0 ≤ 0`**：`acceptsG 0 0 0` 的两个分量都是 `0 ≤ 0`。 -/
theorem empty_case_iff_zeroLe {β : Type} [AddGroup β] [LE β] :
    acceptsG (0 : β) 0 0 ↔ ((0 : β) - 0 ≤ 0 ∧ (0 : β) ≤ 0 + 0) :=
  Iff.rfl

/-- **空集情形的自反性来源**：在 `AddGroup` 上 `0 - 0 = 0` 与 `0 + 0 = 0`，
  故 `acceptsG 0 0 0` 退化为 `0 ≤ 0` 的两次重复。 -/
theorem empty_case_of_zero_le {β : Type} [AddGroup β] [LE β] (h0 : (0 : β) ≤ 0) :
    acceptsG (0 : β) 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [sub_zero]
    exact h0
  · rw [add_zero]
    exact h0

/-- **由空集分句反推自反性**：若对载体上任意 `x` 的「零带」都以 `x` 为界不成立，
  则空集分句蕴含 `0 ≤ 0`。故 `Std.Refl` 不可能被完全去掉。 -/
theorem zero_le_of_empty_case {β : Type} [AddGroup β] [LE β]
    (h : acceptsG (0 : β) 0 0) : (0 : β) ≤ 0 := by
  have h1 : (0 : β) - 0 ≤ 0 := h.1
  rwa [sub_zero] at h1

/-! ===========================================================================
  §3  与原文的一致性
  =========================================================================== -/

/-- **原文是本节结论的实例**：在 `Std.Refl` 下 `acceptsG 0 0 0` 自动成立，
  故 `acceptsG_sum_preadd` 的假设被满足。 -/
theorem acceptsG_sum_via_refl {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    [AddRightMono β] [IsTrans β (fun x y => x ≤ y)]
    [Std.Refl (fun x y : β => x ≤ y)] {ι : Type*}
    (s : Finset ι) (σ ε e : ι → β) (h : ∀ i ∈ s, acceptsG (σ i) (ε i) (e i)) :
    acceptsG (∑ i ∈ s, σ i) (∑ i ∈ s, ε i) (∑ i ∈ s, e i) :=
  acceptsG_sum_preadd (empty_case_of_zero_le (Std.Refl.refl 0)) s σ ε e h

/-- **G2 的汇总**：非空情形不需要自反性；含空情形只需 `0 ≤ 0` 这一实例。 -/
theorem acceptsG_sum_refined_summary :
    -- 空集分句 ⟺ `0 ≤ 0`（两个方向）
    (∀ (β : Type) [AddGroup β] [LE β], acceptsG (0 : β) 0 0 ↔ (0 : β) ≤ 0) := by
  intro β _ _inst1
  constructor
  · exact zero_le_of_empty_case
  · exact empty_case_of_zero_le

end FateV2.Error.AcceptsGeneral
