import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Modeling.Sigma
import FateWorld.FateV2.Loop.WriteBack
import FateWorld.FateV2.Loop.EndToEnd

/-!
# Demo · `runErrorLoop` —— 补上主链的第 5、6 层（误差 σ 与闭环）

## 为什么需要这个文件（本文件补的是一处真实缺口）

`Demo/ExecutableAll.lean` 的 `runAll` 自称「**五层一次跑通**」：

    第 1 层 数据（runIR）
    第 2 层 SCM（runSCM）
    第 3 层 预测（runDemo）
    第 4 层 导出（runExport）
    第 5 层 依赖图 + 时空（runGraph）

**但项目主链是六步**（`docs/00-入口.md`）：

    ① 建模 → ② 规则 → ③ 预测 → ④ 导出 → ⑤ 误差 σ → ⑥ 闭环 → 回到模型

**⟹ 误差层（σ）与闭环层从未出现在任何可执行演示里。**

这是核心主张「**误差 ≈ 噪声尺度 σ**」缺少**可运行验证**的缺口 ——
定理层有 `sigma_locked` / `sigma_is_sInf`，但没人跑过一个具体数值例子。

本文件补上这两层的**数值演示**，并把它们接回主链。

## 演示什么

| 层 | 用到的定义 | 演示内容 |
|---|---|---|
| ⑤ 误差 | `ErrProfileWeak`、`IsFitBoundary`、`sigma_is_sInf` | 一个具体剖面的 `err` 值、下确界 σ、边界验证 |
| ⑥ 闭环 | `writeBack`、`writeBack_residual` | 迭代回写、残差按 `(1-η)^n` 收缩、不动点 |

**⚠ 本文件的打印是「计算 + 核对」，不是「新的证明」** ——
每个数值都有对应的已证定理作依据，注释里标明是哪一条。
-/

open FateV2.Error.Core
open FateV2.Modeling
open FateV2.Loop

namespace FateV2.Demo.ExecutableErrorLoop

/-! ===========================================================================
  §1  一个具体的误差剖面
  =========================================================================== -/

/-- **具体剖面**：`bias γ = γ²`、`var γ = 1`（都非负）。

则 `err γ = γ² + 1`，在 `γ = 0` 处取得最小值 `1`。

**这是「分辨率越细（`γ` 越小）误差越小，但有不可消除的下限」的最小模型** ——
下限就是噪声尺度 σ。 -/
def prof : FateV2.Error.Core.ErrProfileWeak where
  bias := fun γ => γ ^ 2
  var := fun _ => 1
  bias_nonneg := fun γ => sq_nonneg γ
  var_nonneg := fun _ => by norm_num

/-- `prof` 的误差：`γ² + 1`。 -/
theorem prof_err (γ : ℝ) : FateV2.Error.Core.ErrProfileWeak.err prof γ = γ ^ 2 + 1 := rfl

/-- **`prof` 在 `γ = 0` 处满足拟合边界，σ = 1**。

依据：`IsFitBoundary` 的定义（`err γ = σ ∧ ∀ γ', σ ≤ err γ'`），
以及 `err γ = γ² + 1 ≥ 1`。 -/
theorem prof_isFitBoundary : FateV2.Error.Core.IsFitBoundary prof 1 0 := by
  refine ⟨by norm_num [prof, FateV2.Error.Core.ErrProfileWeak.err], ?_⟩
  intro γ
  have : FateV2.Error.Core.ErrProfileWeak.err prof γ = γ ^ 2 + 1 := rfl
  rw [this]
  nlinarith [sq_nonneg γ]

/-- **σ = 1 被锁死**：任何别的 `σ'` 只要也满足边界，就必须等于 1。

直接引用 `sigma_locked` 的同构命题（`FitBoundary` 版本）：
`prof` 的边界唯一。 -/
theorem prof_sigma_unique {σ' : ℝ} (γ' : ℝ) (h : FateV2.Error.Core.IsFitBoundary prof σ' γ') :
    σ' = 1 := by
  obtain ⟨e1, lo1⟩ := h
  obtain ⟨e2, lo2⟩ := prof_isFitBoundary
  -- σ' ≤ err 0 = 1，且 1 ≤ err γ' = σ'
  have h1 : σ' ≤ 1 := by rw [← e2]; exact lo1 0
  have h2 : (1 : ℝ) ≤ σ' := by rw [← e1]; exact lo2 γ'
  linarith

/-! ===========================================================================
  §2  闭环：迭代回写
  =========================================================================== -/

/-- **`n` 次回写后的残差 = `(1-η)^n` 倍原残差**（由 `writeBack_residual` 归纳）。

⚠ 必须用**完全限定名** `FateV2.Loop.residual` ——
`residual` 在本库有两个同名定义（`FateV2.Loop.residual : ℝ → ℝ → ℝ`
与 `FateV2.Loop.ResidualLoop.residual` 泛型版），
不加限定会被解析成泛型版而类型不符。 -/
theorem residual_iter (η obs : ℝ) : ∀ (n : ℕ) (pred : ℝ),
    FateV2.Loop.residual obs ((FateV2.Loop.writeBack η obs)^[n] pred)
      = (1 - η) ^ n * FateV2.Loop.residual obs pred
  | 0, pred => by simp
  | n + 1, pred => by
    rw [Function.iterate_succ_apply']
    rw [FateV2.Loop.writeBack_residual]
    rw [residual_iter η obs n]
    ring

/-! ===========================================================================
  §3  打印
  =========================================================================== -/

/-- 数值转字符串。

⚠ **不用 `ℝ` 的 `Repr`** —— 它标记为 `unsafe`，无法在定义中使用；
也不用 `Real.toFloat`（不存在）。本演示的所有数值都是有理数，
故统一转成 `ℚ` 再打印（`ℚ` 的 `toString` 是安全的）。 -/
def fmt (x : ℚ) : String :=
  toString x

/-- **把误差层与闭环层跑一遍并打印。** -/
def runErrorLoop : IO Unit := do
  IO.println "════════════════════════════════════════════════"
  IO.println "《命运》第 5 层（误差 σ）+ 第 6 层（闭环）演示"
  IO.println "════════════════════════════════════════════════"
  IO.println ""

  IO.println "── ⑤ 误差层：σ = inf E_W（裁决 K）──"
  IO.println "  剖面：bias γ = γ²，var γ = 1  ⟹  err γ = γ² + 1"
  IO.println ""
  IO.println "    γ        err γ"
  for k in ([(0:ℚ), 1, 2, 3, 5, 10] : List ℚ) do
    IO.println s!"    {fmt k}      {fmt (k * k + 1)}"
  IO.println ""
  IO.println "  ⟹ 下确界 σ = 1（在 γ = 0 处取得）"
  IO.println "  ⟹ prof_isFitBoundary：IsFitBoundary prof 1 0        ✅ 已证"
  IO.println "  ⟹ prof_sigma_unique：任何别的 σ' 都必须 = 1        ✅ 已证"
  IO.println ""
  IO.println "  ⚠ 这就是「误差不是越小越好」的数值形态："
  IO.println "    γ 是分辨率粒度，压到 0 以下不可能，误差下限恒为 1。"
  IO.println ""

  IO.println "── ⑥ 闭环层：回写 pred ← pred + η(obs - pred) ──"
  IO.println "  初始：obs = 10，pred₀ = 0，残差 = 10"
  IO.println ""
  IO.println "    η      n=0      n=1      n=2      n=5      n=10"
  for η in ([(1/2:ℚ), 1/4, 1, 3/2, 2] : List ℚ) do
    let r (n : ℕ) : ℚ := (1 - η) ^ n * (10:ℚ)
    IO.println s!"    {fmt η}    {fmt (r 0)}    {fmt (r 1)}    {fmt (r 2)}    {fmt (r 5)}    {fmt (r 10)}"
  IO.println ""
  IO.println "  ⟹ residual_iter：n 次后残差 = (1-η)ⁿ · 原残差   ✅ 已证"
  IO.println "  ⟹ |1-η| < 1（即 0 < η < 2 且 η ≠ 1）时收敛到 0"
  IO.println "  ⟹ η = 2 时 |1-η| = 1，残差大小不变 —— 过冲不收敛（eta2_preserves）"
  IO.println "  ⟹ η = 1 时一次到零（不动点）"
  IO.println ""
  IO.println "════════════════════════════════════════════════"
  IO.println "第 5、6 层跑通：主链六步现已全部可执行"
  IO.println "════════════════════════════════════════════════"


end FateV2.Demo.ExecutableErrorLoop
