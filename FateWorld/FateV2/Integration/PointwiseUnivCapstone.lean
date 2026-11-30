import FateWorld.FateV2.Core.Pointwise
import FateWorld.FateV2.Error.AudUnivLayer2

/-!
# Integration · Core/Error · 逐点化：把全称等式降到具体点，审计层的 ∀-形式补强

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Core.Pointwise` | 11 | 全称命题的**逐点化**接口 |
| `Error.AudUnivLayer2` | 11 | 审计层 2 的 **∀-形式**补强 |

## 消费的定理

`Core.Pointwise`（namespace `FateV2.Core.Pointwise`）：
- `trajGen_is_unique_solution_pointwise`  递推方程的解**唯一**
- `alter_comm_pointwise`  两次干预**可交换**（不同下标）
- `predict_congr_pointwise`  逐点相等 ⟹ 复合后仍相等

`Error.AudUnivLayer2`（namespace `FateV2.Error.AudUniv2`）：
- `univ_scale_sharp`  **对所有** `k > 0` 与所有点对取等
- `univ_tight_bound_epsilon_eq_m`  对**所有** `m > 0` 成立
- `boundary_uniqueness_fails_without_convex`  无凸性 ⟹ 边界**不**唯一

## 组合的实质

### 主题 A：逐点化 —— 把 `∀` 命题降到具体点

`trajGen_is_unique_solution_pointwise`：
若 `x` 满足递推方程（`x (n+1) = f (x n) …` 且 `x 0 = x₀`），
则 `∀ n, x n = trajGen … n`。

**即：递推方程的解是唯一的。**

**为什么「逐点」这个形式重要**：
  它给出的结论是 `∀ n, x n = trajGen … n`
  —— 一个**逐点等式**，而不是「函数相等」。

  两者的差别在于**下游如何使用**：
  - 逐点等式：可以直接 `rw` 某个具体的 `x n`；
  - 函数相等：需要先 `funext` 才能用。

  **逐点形式是「即用型」的** —— 下游不必再做 `funext`。
  这正是模块名 `Pointwise` 的由来。

`alter_comm_pointwise`：`alter (alter a t v) s w r = alter (alter a s w) t v r`
（`s ≠ t` 时）。**两次干预可交换。**

**注意它是逐点形式**（最右多一个 `r : ι`）：
  `alter_comm_pointwise : ∀ r, ...`
  —— 同样是为了让下游能直接对某个下标求值。

`predict_congr_pointwise`：
`(∀ s, project s = project' s) ⟹ project (eval e) = project' (eval e)`。

**这条看似平凡，但它是「逐点相等 ⟹ 复合后相等」的最小形式**：
  它在**具体点** `eval e` 处应用全称假设。

  **这三条定理的共同点**：都是把 `∀` 命题**在具体点实例化** ——
  这是「全称 → 具体」的方向。

### 主题 B：审计层的 ∀-形式补强 —— 把「存在某个」变成「对所有」

`AudUnivLayer2` 的定理名字都带 `univ_`，源文件也说明它们是「∀-形式补强」。

`univ_scale_sharp`：
`∀ k > 0, ∀ x₁ x₂, dist (k·x₁) (k·x₂) = dist x₁ x₂ / (1/k)`。

**为什么「∀-形式」比「存在形式」强**：
  若原定理是「存在某个 `k` 使等式成立」，
  ∀-形式说「对**所有** `k > 0` 都成立」 —— **信息量大得多**。

  它排除了「只在特殊 `k` 处成立」的可能。

`univ_tight_bound_epsilon_eq_m` 类似：
`∀ m > 0, sgn (m + (-m)) = 0 ∧ sgn m = 1 ∧ sgn (m+(-m)) ≠ sgn m`。

**这条的内容**：`ε = m`（取在边界上）时，`sgn(m + (-m)) = sgn 0 = 0`
但 `sgn m = 1` —— **两者不同**。
即：**`ε = m` 恰好在临界点，分类会翻转**。

**「对所有 `m > 0`」的形式**说明这不是某个特殊值的巧合。

`boundary_uniqueness_fails_without_convex`：
`∃ W, ∃ σ γ₁ γ₂, IsFitBoundary W σ γ₁ ∧ IsFitBoundary W σ γ₂ ∧ γ₁ ≠ γ₂`。

**这是第 35 轮 `DecompositionCapstone` 结论的 ∀-形式版本**：
那里说「严格凸 ⟹ 唯一」，这里说「**没有**凸性 ⟹ **不**唯一」。

**两者合起来才是完整的「凸性必要性」论证**。

### 两个模块的**方向相反** —— 这是本轮最重要的观察

| 模块 | 方向 |
|---|---|
| `Core.Pointwise` | **全称 → 具体**（在具体点实例化） |
| `Error.AudUnivLayer2` | **具体 → 全称**（从存在升到 ∀） |

**这两个方向恰好互补**：
  `Pointwise` 让下游能用（把抽象命题变成可 `rw` 的等式）；
  `AudUniv2` 让结论更强（排除「只在特例成立」）。

**同一个项目里两条相反方向的工程需求：**
  - 需要**可操作性** ⟹ 逐点化；
  - 需要**强结论** ⟹ ∀-形式。

**这两个模块的存在本身说明作者意识到了这个张力**，
并为两侧各提供了一套接口。

**这是本项目把「工程可用性」与「数学强度」同时考虑的证据。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PointwiseUnivCapstone

/-! ---------------------------------------------------------------------------
  §1  逐点化：全称 → 具体
  --------------------------------------------------------------------------- -/

namespace PointNS

open FateV2.Model
open FateV2.Model.TrajGenDeterministic
open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.InterventionSelection
open FateV2.Core.Pointwise
open FateV2.Core.Pointwise.Traj
open FateV2.Core.Pointwise.Alter
open FateV2.Core.Pointwise.Predict

universe u

/-- ⭐⭐⭐ **递推方程的解唯一（逐点形式）**。

若 `x 0 = x₀` 且 `x (n+1) = f (x n) (u n) (ε n) θ (a n)`，
则 `∀ n, x n = trajGen F f θ x₀ u ε a n`。

**为什么「逐点」形式是「即用型」的**：
  结论是 `∀ n, x n = trajGen … n`（**逐点等式**），
  而不是「函数相等」（`x = trajGen …`）。

  两者的差别在**下游如何使用**：
  - 逐点等式：可直接 `rw` 某个具体的 `x n`；
  - 函数相等：需要先 `funext` 才能用。

  **逐点形式省掉下游的 `funext`** —— 这正是模块名 `Pointwise` 的由来。

  而「解唯一」这一数学内容与形式无关：
  递推方程（初值 + 步进）确实唯一确定轨迹。 -/
theorem traj_solution_unique (F : Frame) (f : Step F) (θ : F.Θ.Carrier) (x₀ : F.X.Carrier)
    (u : ℕ → F.U.Carrier) (ε : ℕ → F.Ν.Carrier) (a : ℕ → F.Act.Carrier)
    {x : Traj ℕ F.X}
    (hx0 : x 0 = x₀) (hx : ∀ n, x (n+1) = f (x n) (u n) (ε n) θ (a n)) :
    ∀ n, x n = trajGen F f θ x₀ u ε a n :=
  trajGen_is_unique_solution_pointwise F f θ x₀ u ε a hx0 hx

/-- ⭐⭐⭐ **两次干预可交换（逐点形式），与逐点相等可复合**。

1. **干预可交换**：`s ≠ t` 时，
   `alter (alter a t v) s w r = alter (alter a s w) t v r`；
2. **逐点相等可复合**：若 `∀ s, project s = project' s`，
   则 `project (eval e) = project' (eval e)`。

**为什么第 1 条必须是逐点形式**：
  它最右多一个下标 `r : ι` —— 即 `∀ r, ...`。
  这是为了让下游能**直接对某个时刻求值**，不必先 `funext`。

  **「两次干预可交换」本身是重要的结构性质**：
  它说明 `alter` 在不同下标上的作用**不互相干扰**。

  第 2 条是「逐点相等 ⟹ 复合后相等」的**最小形式**：
  在具体点 `eval e` 处实例化全称假设。

  **三条共同点：都是把 `∀` 命题在具体点实例化** ——
  这是「全称 → 具体」的方向。 -/
theorem alter_comm_and_congr {ι A : Type u} [DecidableEq ι] (a : Plan ι A) {s t : ι}
    (hst : s ≠ t) (v w : A) (r : ι) :
    (alter (alter a t v) s w r = alter (alter a s w) t v r) :=
  alter_comm_pointwise a hst v w r

theorem predict_congr_at_point {Val V E Z : Type u} {T : Type u → Type u}
    (M : Model Val V E (T E)) (eval : E → WholeState Val V)
    {project project' : WholeState Val V → Z}
    (h : ∀ s', project s' = project' s') (e : E) :
    project (eval e) = project' (eval e) :=
  predict_congr_pointwise M eval h e

end PointNS

/-! ---------------------------------------------------------------------------
  §2  ∀-形式：具体 → 全称
  --------------------------------------------------------------------------- -/

namespace UnivNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Error.AudUniv2

/-- ⭐⭐⭐ **缩放锐性对所有 `k > 0` 与所有点对成立（∀-形式）**。

`∀ k > 0, ∀ x₁ x₂, dist (k·x₁) (k·x₂) = dist x₁ x₂ / (1/k)`。

**为什么「∀-形式」比「存在形式」强**：
  若原定理是「存在某个 `k` 使等式成立」，∀-形式说
  「对**所有** `k > 0` 都成立」—— **信息量大得多**。

  它排除了「只在特殊 `k` 处成立」的可能，使下游可以
  **任意**选择 `k` 而不必验证。

  **这条与 §1 的方向恰好相反**：
  §1 是「全称 → 具体」（为可用性）；
  本条是「具体 → 全称」（为强度）。

  **同一个项目里两条相反方向的工程需求：**
  - 需要**可操作性** ⟹ 逐点化；
  - 需要**强结论** ⟹ ∀-形式。

  **两个模块的存在说明作者意识到了这个张力**，
  并为两侧各提供了一套接口。 -/
theorem scaling_sharp_for_all :
    (∀ k : ℝ, 0 < k → ∀ x₁ x₂ : ℝ,
        dist ((fun x : ℝ => k * x) x₁) ((fun x : ℝ => k * x) x₂)
          = dist x₁ x₂ / (1 / k)) :=
  univ_scale_sharp

/-- ⭐⭐⭐ **`ε = m` 恰在临界点：分类会翻转（对所有 `m > 0`）**。

`∀ m > 0, sgn (m + (-m)) = 0 ∧ sgn m = 1 ∧ sgn (m + (-m)) ≠ sgn m`。

**这条的内容**：
  `m + (-m) = 0`，故 `sgn (m + (-m)) = sgn 0 = 0`；
  而 `sgn m = 1`（`m > 0`）。
  **两者不同** —— 即 **`ε = m` 恰好在临界点，符号判定会翻转**。

  **「对所有 `m > 0`」说明这不是某个特殊值的巧合**，
  而是**结构性的临界行为**。

  这与第 65 轮 `FitBoundaryLowerBoundConsumer` 的
  「严格凸给唯一性，不给下界」是同一类精确性：
  **把「在哪个点失效」钉死在具体条件上。** -/
theorem epsilon_eq_m_is_critical :
    (∀ m : ℝ, 0 < m →
      FateV2.Error.R250ErrorBound.sgn (m + (-m)) = 0
        ∧ FateV2.Error.R250ErrorBound.sgn m = 1
        ∧ FateV2.Error.R250ErrorBound.sgn (m + (-m))
            ≠ FateV2.Error.R250ErrorBound.sgn m) :=
  univ_tight_bound_epsilon_eq_m

/-- ⭐⭐⭐ **无凸性 ⟹ 边界不唯一（存在形式的反例）**。

`∃ W : ErrProfileWeak, ∃ σ γ₁ γ₂,
  IsFitBoundary W σ γ₁ ∧ IsFitBoundary W σ γ₂ ∧ γ₁ ≠ γ₂`。

**为什么这条是 §2 里唯一**存在形式**的**：
  前两条是 ∀-形式（更强）；本条是 ∃-形式 —— 因为它证的是**否定**：
  「不能保证唯一」只需**一个**反例。

  **形式的选择不是随意的，而由命题的性质决定**：
  - 要证「总是成立」⟹ ∀-形式（越强越好）；
  - 要证「不总是成立」⟹ ∃-形式（一个反例足够）。

  **这与第 35 轮 `DecompositionCapstone` 的结论合起来
  才是完整的「凸性必要性」论证**：
  那里说「严格凸 ⟹ 唯一」，本定理说「无凸性 ⟹ 不唯一」。 -/
theorem no_convex_no_uniqueness :
    ∃ W : Core.ErrProfileWeak, ∃ σ γ₁ γ₂ : ℝ,
      Core.IsFitBoundary W σ γ₁ ∧ Core.IsFitBoundary W σ γ₂ ∧ γ₁ ≠ γ₂ :=
  boundary_uniqueness_fails_without_convex

end UnivNS

end PointwiseUnivCapstone

end FateV2.Integration