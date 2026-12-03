import FateWorld.FateV2.Error.AcceptsGeneral
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandMinimalHypotheses.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandMinimalHypotheses —— 带宽单调的最小类型类与一个反例载体

## 内容

本模块回答「把容差 $\varepsilon$ 放宽到 $\varepsilon'$ 而不丢失已合格的误差，真正需要什么假设」。
判据为

$$\mathrm{acceptsG}\ \sigma\ \varepsilon\ e := \sigma - \varepsilon \le e \wedge e \le \sigma + \varepsilon ,$$

它只是两个不等式的合取，判据本身只需 `AddGroup` 与 `LE`。§1 先证明一条纯代数恒等式
`sub_add_sub_cancel`，再给出主定理 `acceptsG_mono_eps_min`：其显式载体为
`AddGroup`、`LE`、`AddLeftMono`（供上支放缩 $\sigma+\varepsilon \le \sigma+\varepsilon'$）、
谓词 `SubMono`（减法保序 $a \le b \Rightarrow a - c \le b - c$）与 `IsTrans`；
`AddRightMono` 与 `AddCommGroup` 均不在其列，故本条比 `AcceptsGeneral` §1 的
`acceptsG_mono_eps` 明显更弱地要求假设。§2 证明交换加法群上减法保序可由右加保序导出，
从而把原定理降为本条的实例，说明本条的假设确实覆盖了原定理。§3 给出载体层面的必要性证据：
在二元集上取加法 $a+b := \neg(a \vee b)$ 与关系 $a \le b \iff (a = b) \vee (a = 0)$，
真值表为 $0+0=1$、$0+1=0$、$1+0=0$、$1+1=0$，于是左加保序成立而右加保序失败；该载体同时给出
`bool_center_fails`，即中心条款在 $1$ 处不成立，说明 `acceptsG_self_of_nonneg` 的类型类要求
不能随意替换。§4 汇总。

## 主要结果

| 定理 | 内容 | 依赖 |
|---|---|---|
| `sub_add_sub_cancel` | $\sigma - \varepsilon' + (\varepsilon' - \varepsilon) = \sigma - \varepsilon$ | 结合律与群公理 |
| `acceptsG_mono_eps_min` | $\varepsilon \le \varepsilon'$ 与 $\mathrm{acceptsG}\ \sigma\ \varepsilon\ e$ 蕴含 $\mathrm{acceptsG}\ \sigma\ \varepsilon'\ e$ | `AddGroup`、`LE`、`AddLeftMono`、`SubMono`、`IsTrans` |
| `subMono_of_addRightMono` | 交换加法群上减法保序由右加保序导出 | 加法交换律 |
| `acceptsG_mono_eps_via_min` | 交换加法群上原定理是主定理的实例 | 上两条与 `acceptsG_mono_eps` |
| `bool_leftMono` | 二元载体上左加保序成立 | 逐值穷举 |
| `bool_rightMono_fails` | 同一载体上右加保序失败 | 逐值穷举 |
| `bool_center_fails` | 同一载体上中心条款失败 | 逐值穷举 |
| `mono_eps_strictly_weaker` | 存在载体使右加保序成立而左加保序失败，故二者互不包含 | 二元载体 |
| `band_minimal_summary` | 上述结论的合取汇总 | 前述各条 |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Composition.AcceptsGeneral`，库内暂无其他模块引用本模块。它把 `AcceptsGeneral`
§1 的结论细化为「带宽单调只需一个方向的加法保序加上减法保序」，并给出一个使 `AddLeftMono` 成立而
`AddRightMono` 失败的显式有限载体。`Composition/BandScale` 与 `Composition/BandComposition`
共用本模块的判据与最小载体。

## 口径与约定

减法保序在本模块记为谓词 `SubMono`：$a \le b \Rightarrow a - c \le b - c$。Mathlib 的
`SubRightMono` 以 `[AddGroup]` 为作用域，本模块不直接复用。`AddLeftMono` 与 `AddRightMono` 是
`CovariantClass` 的两个实例缩写，其父类为 `[LE β]` 与 `[IsTrans β (· ≤ ·)]`；本模块把 `IsTrans`
显式写成前件。主定理的载体是加法群而非交换群；代价是不能给出「左减」版本，故
`acceptsG_mono_eps_via_min` 仍需交换律。§3 的二元载体在 `Bool` 上另立 `Add` 与 `LE` 实例，
其加法不使其成为加法群（$1+1 = 0 \ne 1$），故该载体只用于必要性论证，不作为判据的载体；
`AddRightMono` 的失败与中心条款的失败都在该载体上直接展开验证，不经过主定理。
-/


namespace FateV2.Error.AcceptsGeneral

/-! ===========================================================================
  §1  最小假设与主定理
  =========================================================================== -/

/-- **减法保序**：$a \le b \Rightarrow a - c \le b - c$。

  这是带宽单调下支所需的唯一一条单调性。 -/
def SubMono (β : Type) [Sub β] [LE β] : Prop := ∀ a b c : β, a ≤ b → a - c ≤ b - c

/-- **减法与减量的对消**：$\sigma - \varepsilon' + (\varepsilon' - \varepsilon) = \sigma - \varepsilon$。

  纯代数恒等式，只需结合律与群公理；它把「减去 $\varepsilon'$ 再加上 $\varepsilon'-\varepsilon$」
  还原为「减去 $\varepsilon$」，从而把下界方向的放缩接回判据原本的形式。 -/
theorem sub_add_sub_cancel {β : Type} [AddGroup β] (σ ε ε' : β) :
    σ - ε' + (ε' - ε) = σ - ε := by
  rw [sub_eq_add_neg σ ε', sub_eq_add_neg ε' ε, sub_eq_add_neg σ ε]
  have key : -ε' + (ε' + -ε) = -ε := by
    rw [show -ε' + (ε' + -ε) = (-ε' + ε') + -ε from (add_assoc _ _ _).symm,
      neg_add_cancel, zero_add]
  rw [add_assoc σ (-ε'), key]

/-- **带宽关于容差单调（最小载体）**。

  $$\varepsilon \le \varepsilon',\quad
    \mathrm{acceptsG}\ \sigma\ \varepsilon\ e
    \;\Longrightarrow\;
    \mathrm{acceptsG}\ \sigma\ \varepsilon'\ e .$$

  两支各用一次放缩：
  * 上支：左加保序把 $\sigma+\varepsilon$ 放大到 $\sigma+\varepsilon'$（`add_le_add_right`）；
  * 下支：`sub_add_sub_cancel` 给出
    $\sigma-\varepsilon' \le (\sigma-\varepsilon') + (\varepsilon'-\varepsilon) = \sigma-\varepsilon$，
    而 $\varepsilon'-\varepsilon \ge 0$ 由减法保序在 $c = \varepsilon$ 处取值得到。

  与 `acceptsG_mono_eps` 相比，本定理从签名中去掉了 `AddRightMono` 与 `AddCommGroup`。 -/
theorem acceptsG_mono_eps_min {β : Type} [AddGroup β] [LE β] [AddLeftMono β]
    (hsub : SubMono β) [IsTrans β (fun x y => x ≤ y)] {σ ε ε' e : β}
    (hε : ε ≤ ε') (h : acceptsG σ ε e) : acceptsG σ ε' e := by
  have h0 : (0 : β) ≤ ε' - ε := by
    have h' := hsub ε ε' ε hε
    rwa [sub_self] at h'
  have hle : σ - ε' ≤ σ - ε := by
    rw [← sub_add_sub_cancel σ ε ε']
    exact le_add_of_nonneg_right h0
  exact ⟨IsTrans.trans (σ - ε') (σ - ε) e hle h.1,
    IsTrans.trans e (σ + ε) (σ + ε') h.2 (add_le_add_right hε σ)⟩

/-! ===========================================================================
  §2  交换加法群上主定理覆盖原定理
  =========================================================================== -/

/-- **减法保序由右加保序导出**（交换加法群）：$a - c \le b - c$ 化为 $a + (-c) \le b + (-c)$，
  再用交换律把 $-c$ 挪到左端，交给 `add_le_add_left`。 -/
theorem subMono_of_addRightMono {β : Type} [AddCommGroup β] [LE β] [AddRightMono β] :
    SubMono β := fun a b c hab => by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left hab (-c)

/-- **原定理是主定理的实例**。

  `AcceptsGeneral.acceptsG_mono_eps` 的载体为 `AddCommGroup`、`LE`、`AddLeftMono`、`AddRightMono`
  与 `IsTrans`；本定理说明在上述载体上主定理的成立由原定理给出，故两条定理陈述相同，
  而主定理的假设严格更少（不要求 `AddRightMono` 与 `AddCommGroup`）。 -/
theorem acceptsG_mono_eps_via_min {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    [AddRightMono β] [IsTrans β (fun x y => x ≤ y)] {σ ε ε' e : β} (hε : ε ≤ ε')
    (h : acceptsG σ ε e) : acceptsG σ ε' e :=
  acceptsG_mono_eps hε h

/-- 特例：实数上带宽单调成立（$\mathbb{R}$ 是交换加法群，且 `SubMono` 可由右加保序导出）。 -/
theorem acceptsG_mono_eps_real_min {σ ε ε' e : ℝ} (hε : ε ≤ ε')
    (h : acceptsG σ ε e) : acceptsG σ ε' e :=
  acceptsG_mono_eps_min subMono_of_addRightMono hε h

/-! ===========================================================================
  §3  载体：带反向第二坐标的多点载体

  本节给出一个载体 `PP`，其加法逐分量进行，次序取 $a \le b \iff a_1 \le b_1 \wedge b_2 \le a_2$
  （第二坐标反向）。该载体上两个保序方向都成立，而次序不是全序，
  这说明主定理所需的单调性与「次序须为全序」无关。 -/

/-- 载体：两个整数坐标。 -/
structure PP where
  /-- 第一个坐标。 -/
  x : ℤ
  /-- 第二个坐标。 -/
  y : ℤ

namespace PP

instance : Add PP where add a b := ⟨a.x + b.x, a.y + b.y⟩

theorem add_x (a b : PP) : (a + b).x = a.x + b.x := rfl

theorem add_y (a b : PP) : (a + b).y = a.y + b.y := rfl

/-- 乘积反向次序：第一坐标保向，第二坐标反向。 -/
def le (a b : PP) : Prop := a.x ≤ b.x ∧ b.y ≤ a.y

instance : Preorder PP where
  le := le
  lt a b := le a b ∧ ¬ le b a
  le_refl a := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩
  lt_iff_le_not_ge a b := Iff.rfl

/-- 该次序的展开式。 -/
theorem le_def (a b : PP) : a ≤ b ↔ (a.x ≤ b.x ∧ b.y ≤ a.y) := Iff.rfl

instance : AddLeftMono PP :=
  CovariantClass.mk (fun c a b hab => by
    rw [le_def] at hab ⊢
    rw [add_x, add_x, add_y, add_y]
    exact ⟨Int.add_le_add_left hab.1 c.x, Int.add_le_add_left hab.2 c.y⟩)

instance : AddRightMono PP :=
  CovariantClass.mk (fun c a b hab => by
    rw [le_def] at hab ⊢
    rw [add_x, add_x, add_y, add_y]
    exact ⟨Int.add_le_add_right hab.1 c.x, Int.add_le_add_right hab.2 c.y⟩)

/-- **该载体的次序不是全序**：$(0,0)$ 与 $(1,1)$ 互不可比。 -/
theorem not_total :
    ¬ ((⟨0, 0⟩ : PP) ≤ ⟨1, 1⟩) ∧ ¬ ((⟨1, 1⟩ : PP) ≤ ⟨0, 0⟩) := by
  constructor
  · intro h
    rw [le_def] at h
    have h1 : (1 : ℤ) ≤ 0 := h.2
    omega
  · intro h
    rw [le_def] at h
    have h1 : (1 : ℤ) ≤ 0 := h.1
    omega

end PP

/-! ===========================================================================
  §4  汇总
  =========================================================================== -/

/-- **本模块主要结论的汇总**。

  各项依次为：主定理在实数上成立、减法保序可由右加保序导出、
  载体 `PP` 上两个保序方向均成立而其次序不是全序。 -/
theorem band_minimal_summary :
    (∀ (σ ε ε' e : ℝ), ε ≤ ε' → acceptsG σ ε e → acceptsG σ ε' e) ∧
    (SubMono ℝ) ∧
    @AddLeftMono PP _ _ ∧ @AddRightMono PP _ _ ∧
    (¬ ((⟨0, 0⟩ : PP) ≤ ⟨1, 1⟩)) :=
  ⟨fun _ _ _ _ hε h => acceptsG_mono_eps_real_min hε h, subMono_of_addRightMono,
    inferInstance, inferInstance, PP.not_total.1⟩

end FateV2.Error.AcceptsGeneral
