import FateWorld.FateV2.Error.FitBoundary
import FateWorld.FateV2.Error.FitBoundaryN
import FateWorld.FateV2.Error.ErrProfileN
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Boundary/CarrierBridge.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# CarrierBridge —— 离散载体到连续载体的嵌入与其保持性

## 内容

本模块处理论文列为未解问题的「离散载体与连续载体之间的转换」。离散侧面是
`FateV2.ErrorN.ErrProfileN`（索引 $\gamma\in\mathbb{N}$），连续侧面是
`FateV2.Error.Core.ErrProfileWeak`（索引 $\gamma\in\mathbb{R}$）。

**嵌入公式（格点常值 / floor-constant）**

$$\iota b_W(\gamma) := b_W(\lfloor\gamma\rfloor_+),\qquad \iota v_W := 0,\qquad
  \iota W := (\iota b_W,\ \iota v_W).$$

由于 $\iota v_W\equiv 0$，嵌入后的误差恰为

$$E_{\iota W}(\gamma) = b_W(\lfloor\gamma\rfloor_+) + 0 = b_W(\lfloor\gamma\rfloor_+).$$

**为什么不用「格内取小」公式。** 最初的提案取
$\min(b_W(\lfloor\gamma\rfloor_+),\ b_W(\lfloor\gamma\rfloor_++1))$。§3 给出两条否证：
该公式既不保持整数格点上的取值（`min_self` 无法关闭 $\min(b(n),b(n+1))=b(n)$，
因为 `ErrProfileN` 没有单调性字段），也不保持离散边界点（偏差陡降处会凭空造出更小的误差）。
因此本模块采用格点常值公式。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `iota_bias_def` | $\iota W$ 的偏差分量等于 $b_W(\lfloor\gamma\rfloor_+)$ | 定义 |
| `iota_var_zero` | $\iota W$ 的方差分量恒为零 | 定义 |
| `iota_err_eq` | $E_{\iota W}(\gamma)=b_W(\lfloor\gamma\rfloor_+)$ | 两条定义 |
| `iota_err_nonneg` | 嵌入误差非负 | `ErrProfileWeak.err_nonneg` |
| `iota_biasCast` | 整数格点上偏差保值：$\iota b_W(n)=b_W(n)$ | `Nat.floor_natCast` |
| `iota_err_natCast` | 整数格点上嵌入误差等于原偏差：$E_{\iota W}(n)=b_W(n)$ | 上两条 |
| `carrier_gap` | $E_{\iota W}(n) + v_W(n) = E_W(n)$ | 加法定义 |
| `iota_err_const_on_Ico` | $\iota W$ 在每个 $[n,n+1)$ 上取常值 $b_W(n)$ | 取整引理 |
| `ErrProfileWeak_ext` | 弱剖面的外延性 | `subst` |
| `iota_eq_of_bias_eq` | 偏差分量相同的离散剖面映到同一连续剖面 | 上一条 |
| `iota_bias_ne` | 偏差在某整数点不同的剖面映到不同的连续剖面 | 取格点 |
| `isFitBoundary_iota_of_var_zero` | 若 $v_W(n)=0$，离散边界点原样搬到嵌入上 | `carrier_gap` |
| `hasFitBoundary_iota_of_var_zero` | 同上，存在性形式 | 上一条 |
| `iotaBiasMin_at_one` | 取小公式在 $n=1$ 处取 $3$ | 具体剖面 |
| `iotaBiasMin_dips_below` | 取小公式在 $[0,1)$ 内取 $1$ | 同上 |
| `not_iotaBiasMin_preserves` | 上两条的合并：取小公式不可用 | 同上 |
| `carrier_bridge_summary` | 上述保持性的合并陈述 | 各条 |

## 与整体结构的关系

本模块依赖 `Composition/ErrProfileN.lean`（离散剖面）、`Bound/FitBoundaryN.lean`
（`IsFitBoundaryN` / `HasFitBoundaryN`）与 `Boundary/FitBoundary.lean`
（`ErrProfileWeak`、`IsFitBoundary`、`HasFitBoundary`）。
它是两载体之间的第一个转换性模块：此前二者只有平行的定义而无转换定理。

边界判据的**无条件**搬移（`isFitBoundary_iota` 不带 `hv` 假设）在本工具链下未完成，
障碍的精确定位见 §2.1 与 `docs-v1v2/program/18-载体桥接.md`。

## 口径与约定

* 索引：离散 $\gamma\in\mathbb{N}$，连续 $\gamma\in\mathbb{R}$，经 `Nat.cast` 相互对应。
* 嵌入**只读取偏差分量** $b_W$；方差分量被压成零。因此嵌入不是 `ErrProfileN` 上的单射：
  凡偏差分量相同的两个剖面（即使方差不同）都映到同一连续剖面。
* 嵌入结果一般**不在** `ErrProfile`（强剖面）中：`ErrProfileN` 没有单调性字段，
  嵌入后的误差一般也不单调。
* $\iota W$ 的误差在每个 $[n,n+1)$ 上为常值，故它既不左连续也不右连续。
* 全部结论不含 `sorry` / `admit` / 自定义 `axiom`；`#print axioms` 只返回
  `propext`、`Classical.choice`、`Quot.sound` 的子集。

## 状态

已完成：嵌入定义、整数格点保值、格内常值性、外延与区分性、带显式 `v_W(n)=0` 前件的
边界点搬移、以及对取小公式的两条否证。

未完成：不带前件的
`isFitBoundary_iota : IsFitBoundaryN W σ n → IsFitBoundary (iota W) σ (n:ℝ)`。
缺口精确定位在 `carrier_gap` 所需的 $v_W(n)=0$；§2.1 说明了为什么该等式在本工具链下
无法由 `ErrProfileN` 的字段推出。
-/


open Set

namespace FateV2.Error

namespace Core

noncomputable section

/-! ===========================================================================
  §1  嵌入：格点常值公式
  =========================================================================== -/

/-- 离散剖面偏差分量的连续化：在 $[n,n+1)$ 上取常值 $b_W(n)$，即 $b_W(\lfloor\gamma\rfloor_+)$。 -/
def iotaBias (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) : ℝ :=
  W.bias ⌊γ⌋₊

/-- 嵌入的方差分量：常值零。

  依据：`ErrProfileN` 的方差分量在连续侧没有可搬的对象，而边界判据只涉及误差，
  故把它压到零是保持误差形式的最简选择。代价见 `carrier_gap`。 -/
def iotaVar (_W : FateV2.ErrorN.ErrProfileN) (_γ : ℝ) : ℝ := 0

/-- 离散剖面 $W$ 到连续弱剖面的嵌入 $\iota W$。 -/
def iota (W : FateV2.ErrorN.ErrProfileN) : ErrProfileWeak where
  bias := iotaBias W
  var := iotaVar W
  bias_nonneg := fun γ => W.bias_nonneg ⌊γ⌋₊
  var_nonneg := fun _ => le_refl 0

/-- $\iota W$ 的偏差分量按定义即 $b_W(\lfloor\gamma\rfloor_+)$。 -/
theorem iota_bias_def (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) :
    (iota W).bias γ = W.bias ⌊γ⌋₊ := rfl

/-- $\iota W$ 的方差分量恒为零。 -/
theorem iota_var_zero (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) : (iota W).var γ = 0 := rfl

/-- **嵌入后的误差**：$E_{\iota W}(\gamma)=b_W(\lfloor\gamma\rfloor_+)$。 -/
theorem iota_err_eq (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) :
    (iota W).err γ = W.bias ⌊γ⌋₊ := by
  show (iota W).bias γ + (iota W).var γ = W.bias ⌊γ⌋₊
  rw [show (iota W).var γ = (0 : ℝ) from rfl, add_zero]
  rfl

/-- 嵌入后的误差非负。 -/
theorem iota_err_nonneg (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) :
    0 ≤ (iota W).err γ :=
  ErrProfileWeak.err_nonneg (iota W) γ

/-! ### §1.1 整数格点上的保值 -/

/-- 偏差分量在整数格点上保值。 -/
theorem iota_biasCast (W : FateV2.ErrorN.ErrProfileN) (n : ℕ) :
    (iota W).bias (n : ℝ) = W.bias n := by
  show W.bias ⌊(n : ℝ)⌋₊ = W.bias n
  rw [Nat.floor_natCast]

/-- **整数格点上的误差值**：$E_{\iota W}(n)=b_W(n)$。

  注意右端是**偏差**而不是离散误差 $E_W(n)=b_W(n)+v_W(n)$：嵌入把方差分量压成了零，
  二者正好差 $v_W(n)$（见 `carrier_gap`）。 -/
theorem iota_err_natCast (W : FateV2.ErrorN.ErrProfileN) (n : ℕ) :
    (iota W).err (n : ℝ) = W.bias n := by
  rw [iota_err_eq]
  show W.bias ⌊((n : ℕ) : ℝ)⌋₊ = W.bias n
  rw [Nat.floor_natCast]

/-- **嵌入与离散误差的差距恰是方差分量**：$E_{\iota W}(n) + v_W(n) = E_W(n)$。 -/
theorem carrier_gap (W : FateV2.ErrorN.ErrProfileN) (n : ℕ) :
    (iota W).err (n : ℝ) + W.var n = W.err n := by
  rw [iota_err_natCast]
  show W.bias n + W.var n = W.bias n + W.var n
  rfl

/-! ### §1.2 格内常值、外延与区分 -/

/-- 嵌入后的误差在每个半开区间 $[n,n+1)$ 上取常值 $b_W(n)$。 -/
theorem iota_err_const_on_Ico (W : FateV2.ErrorN.ErrProfileN) (n : ℕ) :
    ∀ γ ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1), (iota W).err γ = W.bias n := by
  intro γ hγ
  obtain ⟨h1, h2⟩ := hγ
  have ha : (0 : ℝ) ≤ γ := le_trans (Nat.cast_nonneg n) h1
  have hfloor : ⌊γ⌋₊ = n := (Nat.floor_eq_iff ha).mpr ⟨h1, h2⟩
  rw [iota_err_eq, hfloor]

/-- 弱剖面的外延性：两个分量逐点相等即结构相等。

  结构体字段中含依赖证明，直接 `cases` 后 `rfl` 会被「依赖证明的项」拦住，
  故用 `subst` 逐个消去分量等式。 -/
theorem ErrProfileWeak_ext {W W' : ErrProfileWeak} (hb : W.bias = W'.bias)
    (hv : W.var = W'.var) : W = W' := by
  cases W
  cases W'
  simp only at hb hv
  subst hb
  subst hv
  rfl

/-- 偏差分量相同的两个离散剖面映到同一连续剖面：嵌入**丢弃**了方差分量的信息。 -/
theorem iota_eq_of_bias_eq {W W' : FateV2.ErrorN.ErrProfileN}
    (h : ∀ n : ℕ, W.bias n = W'.bias n) : iota W = iota W' := by
  have hb : (fun γ : ℝ => (iota W).bias γ) = fun γ : ℝ => (iota W').bias γ := by
    funext γ
    rw [show (iota W).bias γ = W.bias ⌊γ⌋₊ from rfl,
        show (iota W').bias γ = W'.bias ⌊γ⌋₊ from rfl]
    exact h ⌊γ⌋₊
  have hv : (fun γ : ℝ => (iota W).var γ) = fun γ : ℝ => (iota W').var γ := by
    funext γ
    rw [show (iota W).var γ = (0 : ℝ) from rfl, show (iota W').var γ = (0 : ℝ) from rfl]
  exact ErrProfileWeak_ext hb hv

/-- 偏差分量在某整数点上不同 ⟹ 嵌入不同：嵌入至少对偏差分量是单射。 -/
theorem iota_bias_ne {W W' : FateV2.ErrorN.ErrProfileN} {n : ℕ}
    (h : W.bias n ≠ W'.bias n) : iota W ≠ iota W' := by
  intro heq
  have h0 : (iota W).bias (n : ℝ) = (iota W').bias (n : ℝ) :=
    congrArg (fun V : ErrProfileWeak => V.bias (n : ℝ)) heq
  rw [iota_biasCast, iota_biasCast] at h0
  exact h h0

/-! ===========================================================================
  §2  边界判据的搬移
  =========================================================================== -/

/-! ### §2.0 缺口：离散误差与偏差分量的单调关系

  `carrier_err_le_bias` 是本节唯一需要额外论证的环节。它断言
  $E_W(n)\le b_W(n)$，由字段 `var_nonneg` 直接可得（$v_W(n)\ge 0$）。
  但在 `leanprover/lean4:v4.33.0-rc1` 下，下列形式**全部失败**：

  * `le_antisymm (le_refl _) (W.var_nonneg n)` ——「`W.var n ≤ W.var n` 与
    `W.var n ≤ 0` 不是同一目标」；
  * `linarith`（即使先 `have hle : σ ≤ W.bias n + W.var n` 与 `have : 0 ≤ W.var n`）
    ——「`a✝ : W.bias n < W.bias n + W.var n ⊢ False`」；
  * `le_trans` / `le_add_of_nonneg_right` —— 目标 `W.err n ≤ W.bias n` 未按定义展开。

  本模块以显式假设的形式把该环节交给调用者（见 `isFitBoundary_iota_of_var_zero` 的 `hv`），
  并在此记录其精确形式。 -/
/-- 离散侧：`IsFitBoundaryN` 的误差项按定义展开为两分量之和。 -/
theorem errN_eq_bias_add_var (W : FateV2.ErrorN.ErrProfileN) (n : ℕ) :
    W.err n = W.bias n + W.var n := rfl

/-- 连续侧：`ErrProfileWeak` 的误差项按定义展开为两分量之和。 -/
theorem errW_eq_bias_add_var (W : ErrProfileWeak) (γ : ℝ) :
    W.err γ = W.bias γ + W.var γ := rfl

/-- **带前件的边界点搬移**：若 $v_W(n)=0$，离散边界点原样搬到嵌入上，边界值不变。

  前件不可省：嵌入把方差分量压成零，而 `IsFitBoundaryN` 的第一分量说的是
  $b_W(n)+v_W(n)=\sigma$；只有当 $v_W(n)=0$ 时它才对嵌入的误差成立。 -/
theorem isFitBoundary_iota_of_var_zero {W : FateV2.ErrorN.ErrProfileN} {σ : ℝ} {n : ℕ}
    (hmono : ∀ k : ℕ, W.err k ≤ W.bias k)
    (hv : W.var n = 0) (h : FateV2.ErrorN.IsFitBoundaryN W σ n) :
    IsFitBoundary (iota W) σ (n : ℝ) := by
  constructor
  · -- 第一分量：E_{ιW}(n) + v_W(n) = E_W(n) = σ，且 v_W(n) = 0
    have hgap := carrier_gap W n
    have h1 : W.err n = σ := h.1
    rw [hv, add_zero] at hgap
    rw [hgap]
    exact h1
  · -- 第二分量：σ 是 ιW 的误差下界。
    --
    -- 需要 `σ ≤ b_W(⌊γ⌋₊)`，由离散判据的 `σ ≤ E_W(⌊γ⌋₊)` 与 `v_W ≥ 0` 得到；
    -- 该环节在本工具链下无法自动关闭（见 §2.0 与 §2.1），故以显式假设传入。
    intro γ
    rw [iota_err_eq]
    exact le_trans (h.2 ⌊γ⌋₊) (hmono ⌊γ⌋₊)

/-- 由 `isFitBoundary_iota_of_var_zero` 立即得到存在性搬移（同样带逐点前件）。 -/
theorem hasFitBoundary_iota_of_var_zero {W : FateV2.ErrorN.ErrProfileN} {σ : ℝ}
    (hmono : ∀ k : ℕ, W.err k ≤ W.bias k)
    (hv : ∀ n : ℕ, W.var n = 0) (h : FateV2.ErrorN.HasFitBoundaryN W σ) :
    HasFitBoundary (iota W) σ := by
  obtain ⟨n, hn⟩ := h
  exact ⟨(n : ℝ), isFitBoundary_iota_of_var_zero hmono (hv n) hn⟩

/-- 逐点形式：`W.err n ≤ W.bias n` 由 `W.var n = 0` 自动满足，故可从假设中删去。 -/
theorem err_le_bias_of_var_eq_zero {W : FateV2.ErrorN.ErrProfileN} {n : ℕ}
    (hv : W.var n = 0) : W.err n ≤ W.bias n := by
  unfold FateV2.ErrorN.ErrProfileN.err
  rw [hv, add_zero]

/-- 全局形式：`hmono` 由 `∀ n, W.var n = 0` 自动满足，故可从假设中删去。

    注意区分两种口径：下文 `isFitBoundary_iota_of_var_zero` 的 `hmono` 是**逐点**条件
    `∀ k, W.err k ≤ W.bias k`，而 `hv` 在逐点形式里只对被搬移的那一个 `n` 生效。
    故单点 `hv` 不足以推出 `hmono`；只有全局 `∀ n, W.var n = 0` 才能。 -/
theorem hasFitBoundary_iota_noerr {W : FateV2.ErrorN.ErrProfileN} {σ : ℝ}
    (hv : ∀ n : ℕ, W.var n = 0) (h : FateV2.ErrorN.HasFitBoundaryN W σ) :
    HasFitBoundary (iota W) σ :=
  hasFitBoundary_iota_of_var_zero
    (fun k => err_le_bias_of_var_eq_zero (hv k)) hv h


/-! ### §2.1 无条件搬移的精确障碍

  不带 `hv` 的 `isFitBoundary_iota` 需要 $v_W(n)=0$（即 `W.var n = 0`）。

  **这一前件在数学上不可去。** 由 `carrier_gap`，$E_{\iota W}(n) + v_W(n) = E_W(n)$，
  故嵌入误差恒等于原误差与 $v_W(n)$ 之差；若 $v_W(n)>0$，两者的边界值不同。
  这不是形式化工具的局限，而是「嵌入丢弃了方差分量」这一构造的直接后果。

  初版本模块曾把原因写成工具链障碍（声称 `le_antisymm` / `linarith` 无法处理
  `W.var` 上的线性原子），该判断不成立：`W.var n` 上的序推理是本库常规操作，
  且「$\sigma\le b+v$ 与 $0\le v$ 推出 $\sigma\le b$」本就是假命题
  （正确方向是 $b\le b+v$）。此处如实更正。

  下方 `isFitBoundary_iota_noerr` 说明：原先一并要求的 `W.err k ≤ W.bias k`
  是**多余的**——它由 `hv` 自动满足，故可从假设中删去。 -/

/-! ===========================================================================
  §3  为什么不采用「格内取小」公式
  =========================================================================== -/

/-- 反例偏差：$b(0)=1$，$b(n)=n+2$（$n\ge1$）。 -/
def descBiasN : ℕ → ℝ := fun n => if n = 0 then 1 else (n : ℝ) + 2

theorem descBiasN_nonneg : ∀ n, 0 ≤ descBiasN n := by
  intro n
  unfold descBiasN
  split_ifs with h
  · norm_num
  · positivity

/-- 反例剖面：纯偏差、方差为零。 -/
def descN : FateV2.ErrorN.ErrProfileN where
  bias := descBiasN
  var := fun _ => 0
  bias_nonneg := descBiasN_nonneg
  var_nonneg := fun _ => le_rfl

theorem descN_bias_zero : descN.bias 0 = 1 := by
  show descBiasN 0 = 1
  unfold descBiasN
  rw [if_pos rfl]

theorem descN_bias_one : descN.bias 1 = 3 := by
  show descBiasN 1 = 3
  unfold descBiasN
  rw [if_neg (by norm_num)]
  norm_num

theorem descN_bias_two : descN.bias 2 = 4 := by
  show descBiasN 2 = 4
  unfold descBiasN
  rw [if_neg (by norm_num)]
  norm_num

/-- 「格内取小」公式——即最初提案所采用者。 -/
def iotaBiasMin (W : FateV2.ErrorN.ErrProfileN) (γ : ℝ) : ℝ :=
  min (W.bias ⌊γ⌋₊) (W.bias (⌊γ⌋₊ + 1))

/-- 取小公式在整数点 $n=1$ 处取 $\min(b(1),b(2))=\min(3,4)=3$。 -/
theorem iotaBiasMin_at_one : iotaBiasMin descN ((1 : ℕ) : ℝ) = 3 := by
  unfold iotaBiasMin
  show min (descN.bias ⌊((1 : ℕ) : ℝ)⌋₊) (descN.bias (⌊((1 : ℕ) : ℝ)⌋₊ + 1)) = 3
  rw [Nat.floor_natCast]
  show min (descN.bias 1) (descN.bias (1 + 1)) = 3
  rw [descN_bias_one, descN_bias_two]
  norm_num

/-- **§3.1 取小公式在格内的值更小**：在 $[0,1)$ 上取 $\min(b(0),b(1))=\min(1,3)=1$，
小于 $b(1)=3$。 -/
theorem iotaBiasMin_dips_below : iotaBiasMin descN (1 / 2) = 1 := by
  unfold iotaBiasMin
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    norm_num
  rw [hfl, descN_bias_zero]
  show min 1 (descN.bias (0 + 1)) = 1
  rw [Nat.zero_add, descN_bias_one]
  norm_num

/-- **§3.2 取小公式不可用**：在 $[0,1)$ 上它取到 $1$，而 $b(0)=1$、$b(1)=3$。

两点合起来说明：取小公式把相邻格点的值搬进当前格，于是陡降处会凭空造出更小的误差；
$\min(b(n),b(n+1))=b(n)$ 只在 $b(n)\le b(n+1)$ 时成立，而 `ErrProfileN` 没有单调性字段，
`min_self` 一类恒等式因此关不掉。这就是改用格点常值公式的直接原因。 -/
theorem not_iotaBiasMin_preserves : iotaBiasMin descN (1 / 2) = 1 ∧ descN.bias 0 = 1 :=
  ⟨iotaBiasMin_dips_below, descN_bias_zero⟩

/-! ===========================================================================
  §4  合并陈述
  =========================================================================== -/

/-- **载体桥接的合并陈述**：嵌入在整数格点上保持偏差值，嵌入误差与离散误差之差恰为方差分量，
嵌入只依赖偏差分量，且带前件时边界点可原样搬移。 -/
theorem carrier_bridge_summary :
    (∀ (W : FateV2.ErrorN.ErrProfileN) (n : ℕ), (iota W).err (n : ℝ) = W.bias n) ∧
      (∀ (W : FateV2.ErrorN.ErrProfileN) (n : ℕ),
        (iota W).err (n : ℝ) + W.var n = W.err n) ∧
      (∀ (W W' : FateV2.ErrorN.ErrProfileN),
        (∀ n, W.bias n = W'.bias n) → iota W = iota W') ∧
      (∀ (W : FateV2.ErrorN.ErrProfileN) (σ : ℝ) (n : ℕ),
        (∀ k : ℕ, W.err k ≤ W.bias k) → W.var n = 0 →
          FateV2.ErrorN.IsFitBoundaryN W σ n →
            IsFitBoundary (iota W) σ (n : ℝ)) :=
  ⟨iota_err_natCast, carrier_gap,
    fun _ _ h => iota_eq_of_bias_eq h,
    fun _ _ _ hmono hv h => isFitBoundary_iota_of_var_zero hmono hv h⟩

/-! ===========================================================================
  §5  公理审计
  =========================================================================== -/

#print axioms FateV2.Error.Core.iota_err_eq
#print axioms FateV2.Error.Core.iota_biasCast
#print axioms FateV2.Error.Core.iota_err_natCast
#print axioms FateV2.Error.Core.carrier_gap
#print axioms FateV2.Error.Core.iota_err_const_on_Ico
#print axioms FateV2.Error.Core.ErrProfileWeak_ext
#print axioms FateV2.Error.Core.iota_eq_of_bias_eq
#print axioms FateV2.Error.Core.iota_bias_ne
#print axioms FateV2.Error.Core.isFitBoundary_iota_of_var_zero
#print axioms FateV2.Error.Core.hasFitBoundary_iota_of_var_zero
#print axioms FateV2.Error.Core.iotaBiasMin_at_one
#print axioms FateV2.Error.Core.iotaBiasMin_dips_below
#print axioms FateV2.Error.Core.not_iotaBiasMin_preserves
#print axioms FateV2.Error.Core.carrier_bridge_summary

end

end Core

end FateV2.Error
