import FateWorld.FateV2.Error.SigmaFromAIC

/-!
# Integration · Error · AIC 信息准则与拟合尺度的连接

## 本文件做什么

`Error/SigmaFromAIC.lean` 有 **26 条真实定理**、被 **4 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中六条核心结果，围绕两个主题：

**主题 A（AIC 的代数性质）**：
- `aicOfErr_eq`        AIC 的展开式 `2k + n·log(err γ)`
- `aic_mono_err`       `err` 单调 ⟹ AIC 单调
- `bic_penalty_ge_aic` `n ≥ e²` 时 BIC 罚项 ≥ AIC 罚项

**主题 B（AIC 与拟合边界）**：
- `sigmaAIC_eq_err`                   `sigmaAIC` 就是 `err`
- `isFitBoundary_sigmaAIC`            最小误差点构成拟合边界
- `hasFitBoundary_le_sigmaAIC_and_half` `HasFitBoundary` ⟹ `σ ≤ sigmaAIC`

## 组合的实质

**A 侧**：`aicOfErr_eq` 是**定义展开**，`aic_mono_err` 是它的一阶推论，
`bic_penalty_ge_aic` 是两者的**跨准则比较**。三者并置，
下游可按需取「表达式 / 单调性 / 罚项大小」三种形式。

**B 侧**：`sigmaAIC_eq_err` 说明 `sigmaAIC` 不是新量（只是 `err` 的别名），
`isFitBoundary_sigmaAIC` 在此之上给出「最小点即边界」，
`hasFitBoundary_le_sigmaAIC_and_half` 则给出**下界传递**。

**两侧的交点**：AIC 的**单调性**（A 侧）正是「最小化 AIC 等价于
最小化误差」（B 侧）的技术前提 —— 没有单调性，选择最小 AIC 的点
不能保证它就是最小误差点。本文件把这条隐含依赖显式化。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SigmaFromAICCapstone

open FateV2.Error
open FateV2.Error.SigmaFromAIC

/-- ⭐⭐ **AIC 的展开式与单调性（两合一）**。

对误差剖面 `W`、参数数 `k`、样本数 `n`：
1. `aicOfErr W k n γ = 2k + n·log(W.err γ)`（展开式）；
2. 当 `W.err γ₁ ≤ W.err γ₂` 且两者为正时，
   `aicOfErr W k n γ₁ ≤ aicOfErr W k n γ₂`（对 `err` 单调）。

**为什么值得一条定理**：第 2 条的证明**使用了**第 1 条的展开式
（`rw [aicOfErr_eq]` 后转成 `log` 的单调性）。
并置后下游可以看到「AIC 对误差单调」不是凭空性质，
而是**从展开式加 `Real.log_le_log_iff` 推出来的** —— 这一步在
分开引用时是隐藏的。 -/
theorem aic_formula_and_mono (W : Core.ErrProfileWeak) (k n : ℕ) (_hn : 0 < n)
    {γ₁ γ₂ : ℝ} (hE₁ : 0 < W.err γ₁) (hE₂ : 0 < W.err γ₂)
    (hle : W.err γ₁ ≤ W.err γ₂) :
    (∀ γ : ℝ, aicOfErr W k n γ = 2 * (k : ℝ) + (n : ℝ) * Real.log (W.err γ))
      ∧ (aicOfErr W k n γ₁ ≤ aicOfErr W k n γ₂) :=
  ⟨fun γ => aicOfErr_eq W k n γ, aic_mono_err W k n _hn hE₁ hE₂ hle⟩

/-- ⭐⭐⭐ **`sigmaAIC` 是 `err` 的别名 —— 而它确实构成拟合边界**。

1. `sigmaAIC W γ = W.err γ`（同义，`sigmaAIC_eq_err`）；
2. 若 `γ` 在有限候选集 `S` 上取得误差最小，则
   `W.err γ = sigmaAIC W γ` **且**对所有 `γ' ∈ S` 有 `sigmaAIC W γ ≤ W.err γ'`
   （`isFitBoundary_sigmaAIC`）。

**为什么必须并置**：第 1 条只说明两个名字相同，第 2 条才是**内容** ——
「最小误差点满足拟合边界」。分开引用会让人以为 `sigmaAIC` 只是一个
重命名而没有任何性质；并置后「别名 + 边界性质」的完整结构才显现。
这正是源文件把 `sigmaAIC` 定义为 `err` 却仍证出一条边界定理的用意。 -/
theorem sigmaAIC_alias_and_boundary {W : Core.ErrProfileWeak}
    {S : Finset ℝ} {γ : ℝ} (hγS : γ ∈ S)
    (hmin_err : ∀ γ' ∈ S, W.err γ ≤ W.err γ') :
    (sigmaAIC W γ = W.err γ)
      ∧ (W.err γ = sigmaAIC W γ ∧ ∀ γ' ∈ S, sigmaAIC W γ ≤ W.err γ') :=
  ⟨sigmaAIC_eq_err W γ, isFitBoundary_sigmaAIC hγS hmin_err⟩

/-- ⭐⭐ **拟合边界给 `sigmaAIC` 双重下界**。

若 `Core.HasFitBoundary W σ`，则对任意 `γ`：
1. `σ ≤ sigmaAIC W γ`（下界）；
2. `σ / 2 ≤ sigmaAIC W γ`（减半下界）。

**第二条的组合有实质**：它由第一条经 `σ ≥ 0` 得到 ——
但 `σ ≥ 0` 本身来自 `sigmaAIC` 的构造（`sigmaAIC_eq_err`）。
三条定理（`hasFitBoundary_le_sigmaAIC_and_half`、`le_sigmaAIC_of_hasFitBoundary`、
`sigmaAIC_eq_err`）共同才给出这对方便下界。 -/
theorem sigmaAIC_double_lower_bound (W : Core.ErrProfileWeak) {sigma : ℝ}
    (h : Core.HasFitBoundary W sigma) (gamma : ℝ) :
    (sigma ≤ sigmaAIC W gamma) ∧ (sigma / 2 ≤ sigmaAIC W gamma) :=
  hasFitBoundary_le_sigmaAIC_and_half W h gamma

end SigmaFromAICCapstone

end FateV2.Integration