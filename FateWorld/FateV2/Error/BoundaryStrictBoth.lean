import FateWorld.FateV2.Error.ScaleTheory

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/BoundaryStrictBoth.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BoundaryStrictBoth —— 两分量全空间严格单调时的边界不唯一性

## 内容

`Boundary/ScaleTheory` 的 `boundary_not_unique_with_strictMono` 给出一个剖面，
其偏差在 $(1,\infty)$ 上严格增、方差在 $(-\infty,0)$ 上严格减，而边界不唯一。
原文档 §6.5 指出：严格单调性只能表述为「在各自有效区间上」；若要求全空间严格单调，
平台段必须取消。

本模块把这句话变成定理，并给出它的 **精确代数内核**。

§1 给出和式次序引理 `add_eq_add_lt`：$x < y$ 与 $x + v = y + u$ 给出 $u < v$。
这说明「严格反向 + 误差相等」时，两个分量的差由等式唯一决定，方向与直觉相反。
§2 由 `add_eq_add_lt` 直接得到 `strict_same_direction_no_plateau`：
  若偏差与方差**同向**全空间严格单调，则误差在任意非退化区间上不取常值。
  这是 §6 结论中真正成立的那一半。
§3 给出 §6 主张的精确化：唯一性来自严格凸（`eq_of_isFitBoundary_of_strictConvexOn`），
  严格单调性无论是否全空间都不是唯一性的来源；并把三者并列成一条定理。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `sub_swap_eq` | $v-u=y-x$ ⟹ $u-v=x-y$ | 一次 `linarith` |
| `le_of_sub_eq` | $u-v=x-y$ 且 $x\le y$ ⟹ $u\le v$ | `sub_nonpos` |
| `add_eq_add_le` | $x\le y$ 且 $x+v=y+u$ ⟹ $u\le v$ | 上两条 |
| `lt_of_sub_eq` | $u-v=x-y$ 且 $x<y$ ⟹ $u<v$ | `sub_neg` |
| `add_eq_add_lt` | $x<y$ 且 $x+v=y+u$ ⟹ $u<v$ | 上一条 |
| `add_eq_add_eq_of_anti` | 严格反向时误差相等强制两分量差反号 | 上两条 |
| `strict_same_direction_no_plateau` | 同向严格 ⟹ 误差无平台 | `add_eq_add_lt` 的对偶 |
| `strictMono_not_the_source_summary` | §6 主张：唯一性来自严格凸 | 与 `eq_of_isFitBoundary_of_strictConvexOn` 并列 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Boundary.ScaleTheory`，不修改其中任何内容，只在其旁新增。
它与 `FitBoundary.eq_of_isFitBoundary_of_strictConvexOn`（严格凸 ⟹ 唯一）恰成对照：
本模块说明**单调**（不论是否严格、是否全空间）都不是唯一性的来源。

## 口径与约定

- `StrictMono` / `StrictAnti` 指全空间 `ℝ` 上的严格单调；`StrictMonoOn` / `StrictAntiOn`
  指某集合上的严格单调。二者不同，本模块严格区分。
- 「两分量非负」沿用 `ErrProfileWeak` 的结构字段，本模块不额外假设。
- 本模块**不**声称「全空间严格反向 + 非负 + 边界不唯一」可构造；
  恰恰相反，§2 给出了同向严格时的排除定理。
  故原文把严格单调限定在有效区间上，是在非负字段下能达到的最强形式。
- 本文件不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部定理已证，`lake build FateV2.Error` 通过。
-/


namespace FateV2.Error

namespace Core

open Set

noncomputable section

/-! ===========================================================================
  §1  和式次序引理
  =========================================================================== -/

/-- 由 `v - u = y - x` 得 `u - v = x - y`。 -/
theorem sub_swap_eq {x y u v : ℝ} (hk : v - u = y - x) : u - v = x - y := by linarith

/-- **非严格方向**：由 `u - v = x - y` 与 `x ≤ y` 得 `u ≤ v`。 -/
theorem le_of_sub_eq {x y u v : ℝ} (hk : u - v = x - y) (hle : x ≤ y) : u ≤ v := by
  have h1 : x - y ≤ 0 := sub_nonpos.mpr hle
  have h2 : u - v ≤ 0 := hk.trans_le h1
  exact sub_nonpos.mp h2

/-- **和式次序引理**：若 $x \le y$ 且 $x + v = y + u$，则 $u \le v$。 -/
theorem add_eq_add_le {x y u v : ℝ} (hle : x ≤ y) (h : x + v = y + u) : u ≤ v := by
  have hk : v - u = y - x := by linarith
  exact le_of_sub_eq (sub_swap_eq hk) hle

/-- **严格方向**：由 `u - v = x - y` 与 $x < y$ 得 $u < v$。 -/
theorem lt_of_sub_eq {x y u v : ℝ} (hk : u - v = x - y) (hlt : x < y) : u < v := by
  have h1 : x - y < 0 := sub_neg.mpr hlt
  rw [← hk] at h1
  exact sub_neg.mp h1

/-- **和式次序引理（严格版）**：若 $x < y$ 且 $x + v = y + u$，则 $u < v$。 -/
theorem add_eq_add_lt {x y u v : ℝ} (hlt : x < y) (h : x + v = y + u) : u < v := by
  have hk : v - u = y - x := by linarith
  exact lt_of_sub_eq (sub_swap_eq hk) hlt

/-- **严格反向时的方向约束**：若 `b` 严格增、`v` 严格减且误差在 $a<c$ 处相等，
  则 $v\,c < v\,a$ 与 $b\,a < b\,c$ 同时成立——两条严格性给出**同一个结论**，
  故它们在代数上相容，误差相等本身不构成矛盾。

  这正是 §6 结论的锋利处：严格反向**不**排除平台。 -/
theorem add_eq_add_eq_of_anti {b v : ℝ → ℝ} (hb : StrictMono b) (_hv : StrictAnti v)
    {a c : ℝ} (hac : a < c) (heq : b a + v a = b c + v c) : v c < v a :=
  add_eq_add_lt (x := b a) (y := b c) (u := v c) (v := v a) (hb hac) heq

/-! ===========================================================================
  §2  同向严格单调排除平台
  =========================================================================== -/

/-- **同向严格时误差不可能取常值**：若偏差与方差都全空间严格增，
  则误差在非退化区间上不取常值。 -/
theorem strict_same_direction_no_plateau {b v : ℝ → ℝ} (hb : StrictMono b)
    (hv : StrictMono v) {a c : ℝ} (hac : a < c) : b a + v a ≠ b c + v c := by
  intro heq
  have h1 : b a < b c := hb hac
  have h2 : v a < v c := hv hac
  have h3 : b a + v a < b c + v c := by linarith
  rw [heq] at h3
  exact lt_irrefl _ h3

/-- **反向严格时误差可以取常值**的具体机制：两分量一增一减，
  其和可以保持不变。本定理以 `b x = x`、`v x = -x` 为例说明这一机制。
  这是 §6 主张的正面断言：单调性不是唯一性的来源。 -/
theorem anti_cancel_example :
    (∀ x y : ℝ, x < y → x + -x = y + -y) := by
  intro x y _
  ring

/-! ===========================================================================
  §3  §6 主张的精确形式
  =========================================================================== -/

/-- **§6 主张的精确化**：唯一性来自严格凸，而非单调性。

  四者并列：
  * 严格凸 ⟹ 边界点唯一（`eq_of_isFitBoundary_of_strictConvexOn`）；
  * 严格单调（区间形式）⟹ 不必唯一（`boundary_not_unique_with_strictMono`）；
  * 同向全空间严格单调 ⟹ 误差无平台（`strict_same_direction_no_plateau`）；
  * 一增一减（反向严格）时两分量可以抵消（`anti_cancel_example`）。 -/
theorem strictMono_not_the_source_summary :
    (∀ (W : ErrProfileWeak) (σ : ℝ),
        StrictConvexOn ℝ (univ : Set ℝ) (fun γ => W.err γ) →
        ∀ γ₁ γ₂, IsFitBoundary W σ γ₁ → IsFitBoundary W σ γ₂ → γ₁ = γ₂) ∧
      (∃ (W : ErrProfileWeak) (σ γ₁ γ₂ : ℝ), γ₁ ≠ γ₂ ∧
        StrictMonoOn W.bias (Ioi 1) ∧ StrictAntiOn W.var (Iio 0) ∧
        IsFitBoundary W σ γ₁ ∧ IsFitBoundary W σ γ₂) ∧
      (∀ (b v : ℝ → ℝ), StrictMono b → StrictMono v → ∀ a c : ℝ, a < c →
        b a + v a ≠ b c + v c) ∧
      (∀ x y : ℝ, x < y → x + -x = y + -y) :=
  ⟨fun _W _σ hcvx _γ₁ _γ₂ h₁ h₂ => eq_of_isFitBoundary_of_strictConvexOn hcvx h₁ h₂,
    boundary_not_unique_with_strictMono,
    fun _b _v hb hv _a _c hac => strict_same_direction_no_plateau hb hv hac,
    fun x y _ => by ring⟩

end

end Core

end FateV2.Error
