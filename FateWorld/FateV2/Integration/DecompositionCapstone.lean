import FateWorld.FateV2.Error.Decomposition

/-!
# Integration · Error · 凸性 ⟹ 唯一最优（以及它的边界）

## 本文件做什么

`Error/Decomposition.lean` 有 **13 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中五条，围绕「何时最优解唯一」：

| 定理 | 内容 |
|---|---|
| `isFitBoundary_iff_isMinOn` | 拟合边界 ⟺ 是全局最小点且取值相符 |
| `existsUnique_isMinOn_of_strictConvexOn_coercive` | 严格凸 + 强制 ⟹ **唯一**最小点 |
| `existsUnique_isFitBoundary_of_strictConvexOn_coercive` | 同上，边界版（含 `HasFitBoundary` 的**充要**刻画） |
| `hingeErr_convexOn` | 铰链误差**是凸的** |
| `hingeErr_not_strictConvex` | 铰链误差**不是严格凸的** |
| `boundary_not_unique_with_convex` | 凸但非严格凸 ⟹ **两个**边界点 |

## 组合的实质

**`isFitBoundary_iff_isMinOn` 是整条链的翻译器**：
它把「拟合边界」这个**领域概念**翻译成「全局最小点」这个
**分析概念**。有了它，才能把凸性分析的结论搬回误差语言。

**「严格凸 + 强制 ⟹ 唯一」是主定理**（`existsUnique_…`）：
它给出**充分条件**，且边界版的结论更强 ——
不仅唯一，还把 `HasFitBoundary W σ` **完全刻画**为 `σ = W.err γ₀`。

**「凸 ⟹ 唯一」是假的，`boundary_not_unique_with_convex` 是反例**：
`hingeErr` **是凸的**（`hingeErr_convexOn`）但**不是严格凸的**
（`hingeErr_not_strictConvex`），于是 `profHinge` 在 `γ = 1` 与 `γ = -1`
处**都有**拟合边界，且 `1 ≠ -1`。

**为什么这四条必须并置 —— 这是本轮最重要的**：
  只给「严格凸 ⟹ 唯一」，会以为「凸就够了，只差一点细节」；
  只给反例，会以为「凸性对唯一性没帮助」。

  两条并置才是精确陈述：**凸性只能保证"最小值集合是凸集"，
  唯一性需要严格凸**。而反例里那个"非严格凸"并非病态构造 ——
  它正是**铰链损失**本身（`max(γ-1, 0) + max(-γ-1, 0)`，
  在 `[-1,1]` 上恒为 0，因此到处是等号的平段）。

  `hingeErr_convexOn` 与 `hingeErr_not_strictConvex` 这两条
  正是这个「差一点」的定量来源：**凸而不严格凸**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DecompositionCapstone

open FateV2.Error
open FateV2.Modeling
open Set Filter
open FateV2.Error.Decomposition

/-- ⭐⭐⭐ **拟合边界的分析学翻译**。

对误差剖面 `W`、尺度 `σ`、索引 `γ`：
`IsFitBoundary W σ γ ↔ (IsMinOn (fun γ' => W.err γ') univ γ ∧ W.err γ = σ)`。

**为什么这条必须放在最前**：它是整条推理链的**翻译器** ——
把「拟合边界」（误差领域的术语）化成「全局最小点」（分析学概念）。
**没有这一条，后面那些凸性定理都用不上**：
它们讨论的是 `IsMinOn f univ`，而目标是 `IsFitBoundary`。

  这也是分开引用时最易被跳过的一环：
下游若只看 `existsUnique_…`，会不知道它说的是**哪个**概念的唯一性。 -/
theorem fit_boundary_as_min (W : Core.ErrProfileWeak) (σ γ : ℝ) :
    (Core.IsFitBoundary W σ γ ↔
      (IsMinOn (fun γ' => W.err γ') univ γ ∧ W.err γ = σ)) :=
  isFitBoundary_iff_isMinOn

/-- ⭐⭐⭐ **严格凸 + 强制 ⟹ 唯一最优（分析版与误差版并置）**。

1. **分析版**：`f` 严格凸、连续、上下都强制趋于 `+∞` ⟹ `∃! γ, IsMinOn f univ γ`；
2. **误差版**：同样的条件施加到 `W.err` 上，则存在**唯一** `γ_` 使
   `IsFitBoundary W (W.err γ_) γ_`，且
   `∀ σ, HasFitBoundary W σ ↔ σ = W.err γ_`（**完全刻画**）。

**为什么必须并置**：
  第 1 条是纯分析结论（`f` 是抽象函数）；
  第 2 条把它**落地**到误差剖面，并额外给出 `HasFitBoundary` 的
  **充要条件** —— 这比「唯一最小点」更强，因为它刻画了
  **所有可能的 `σ`**。

  只引第 1 条不知道能否套到 `W.err` 上（需要连续性、强制性的验证）；
  只引第 2 条则看不到它的分析学根据。 -/
theorem unique_min_analysis_and_error {f : ℝ → ℝ}
    (hcvx : StrictConvexOn ℝ (univ : Set ℝ) f)
    (hcont : Continuous f)
    (htop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atTop)
    {W : Core.ErrProfileWeak}
    (hcvxW : StrictConvexOn ℝ (univ : Set ℝ) (fun γ => W.err γ))
    (hcontW : Continuous (fun γ => W.err γ))
    (htopW : Tendsto (fun γ => W.err γ) atTop atTop)
    (hbotW : Tendsto (fun γ => W.err γ) atBot atTop) :
    (∃! γ, IsMinOn f univ γ)
      ∧ (∃! γ_, Core.IsFitBoundary W (W.err γ_) γ_ ∧
          ∀ σ : ℝ, (Core.HasFitBoundary W σ ↔ σ = W.err γ_)) :=
  ⟨existsUnique_isMinOn_of_strictConvexOn_coercive hcvx hcont htop hbot,
   existsUnique_isFitBoundary_of_strictConvexOn_coercive hcvxW hcontW htopW hbotW⟩

/-- ⭐⭐⭐ **「凸 ⟹ 唯一」为假：铰链损失的完整反例**。

1. `hingeErr` **是凸的**（`ConvexOn ℝ univ hingeErr`）；
2. `hingeErr` **不是严格凸的**（`¬ StrictConvexOn ℝ univ hingeErr`）；
3. `profHinge` 在 `γ = 1` 与 `γ = -1` **都有**拟合边界（尺度都是 `0`）；
4. `(1 : ℝ) ≠ -1`（两点确实不同）。

**为什么这条是本文件的核心**：
  前面那条定理说「**严格**凸 ⟹ 唯一」。本定理说明
  **去掉"严格"就不成立** —— 而且反例不是病态构造，
  正是**铰链损失**本身。

  铰链损失 `max(γ-1,0) + max(-γ-1,0)` 在 `[-1,1]` 上**恒为 0**，
  因此整段都是等号的平段 —— 这就是「凸而不严格凸」的几何来源。

  **四部分缺一不可**：1 说明它满足凸性（不是随便一个反例）；
  2 说明它**恰好**卡在「严格」这个门槛上；
  3 给出两个具体的最优点；4 确认它们真的不同。
  这是「结论的边界在哪里」的完整刻画。 -/
theorem convex_not_enough_hinge_witness :
    ConvexOn ℝ (univ : Set ℝ) (fun γ => profHinge.err γ)
      ∧ ¬ StrictConvexOn ℝ (univ : Set ℝ) (fun γ => profHinge.err γ)
      ∧ Core.IsFitBoundary profHinge 0 1
      ∧ Core.IsFitBoundary profHinge 0 (-1)
      ∧ (1 : ℝ) ≠ -1 :=
  boundary_not_unique_with_convex

end DecompositionCapstone

end FateV2.Integration