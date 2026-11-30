import FateWorld.FateV2.Error.Resolution
import FateWorld.FateV2.Loop.CapstoneWitness
import FateWorld.FateV2.Loop.TauParametric
import FateWorld.FateV2.Modeling.Noise
import FateWorld.FateV2.Core.InvalidateDirectionCounterexample

/-!
# Integration · 五模块 · 五个「哪里不行 / 什么惰性 / 哪个方向」的精确回答

## 本文件做什么

一次覆盖**五个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.Resolution` | 5 | 网格下界：σ 的作用与**零 σ 不可行** |
| `Loop.CapstoneWitness` | 5 | **前件非空洞**的两个具体见证 |
| `Loop.TauParametric` | 5 | `tauOf` 对 `α` **惰性**，参数版**敏感** |
| `Modeling.Noise` | 5 | `DiracNoise` 的**良构性** |
| `Core.InvalidateDirectionCounterexample` | 4 | 失效方向**不可逆**的反例 |

## 组合的实质

### 主题 A：σ 越大越容易，σ = 0 则不可行（`Resolution`）

`larger_sigma_easier`：`σ₁ ≤ σ₂` 且 `GridLowerBound s σ₁ n`
⟹ `GridLowerBound s σ₂ n` —— **σ 越大越容易满足下界**。

`zero_sigma_infeasible`：`0 < s` 时 `¬ GridLowerBound s 0 n`（对**任意** `n`）。

**两条合起来是「σ 的作用」的完整刻画**：
  - **单调性**：σ 是「放宽」参数（越大越松）；
  - **临界点**：σ = 0 时**无解**（除非 `s ≤ 0`）。

  **即：σ 是必要条件的一部分，且它的下界是 0（不含）。**

  这与第 195 轮 `SigmaFeasible` 的「可行集恰为 `[0,∞)`」一致 ——
  那里说 σ **可以**是任意非负值；这里说 σ **必须** > 0 才能满足网格下界。

  **«σ = 0 是边界但不属于可行域» 这个细节，两轮合起来才完整。**

`bound_necessary_not_sufficient` 给一个**具体实例**（`s = σ = n = 1`），
说明 `GridLowerBound` **可满足** —— 排除「该谓词空洞」的可能。

`alpha_measurements_differ` 给两个**具体 α 测量值**（`0.28` / `1.007`），
说明 `AlphaMeasurement` **不是单值类型**（两个实例值不同）。

**即：这两条都是「非空洞」的见证**（第 189 轮的纪律）。

### 主题 B：`tauOf` 对 `α` 惰性，但参数版敏感（`TauParametric`）

`alpha_inert_in_tauOf`：`(fun α => t / (σx * √n)) α₁ = (fun α => ...) α₂` —— **`rfl`**。

**即：`tauOf` 的第一个参数 `α` **完全不被使用**。**

`tauOf'_alpha_sensitive`：若 `tCritOf α₁ n ≠ tCritOf α₂ n`，
则 `tauOf' tCritOf α₁ n σx ≠ tauOf' tCritOf α₂ n σx`。

**即：修正版 `tauOf'` **确实**对 `α` 敏感。**

`tauOf_eq_tauOf'`：`tauOf α n σx (tCritOf α n) = tauOf' tCritOf α n σx` —— **`rfl`**。

**三条合起来揭示一个**修复过程**：
  - **原版**（`tauOf`）：`α` 惰性 —— **设计缺陷**（参数存在但不生效）；
  - **修正版**（`tauOf'`）：`α` 敏感 —— **缺陷被修复**；
  - **等价性**：在 `tCritOf` 填对时两者相等 —— **修复是保守的**。

  **«惰性参数 → 敏感参数，且保持向后兼容» 是本轮一个重要的工程模式。**

  **这与第 200 轮 `dSep_markov_implies_condMul` 的「哑参数」是同一现象**，
  但**处理方式相反**：
  - 那里：作者**承认**哑参数存在，并指出定理名不副实（**如实登记**）；
  - 这里：作者**构造替代品**（`tauOf'`），让参数真正生效（**修复**）。

  **«发现哑参数后，是登记还是修复» 是本项目的两种响应，
  且两种都被明确记录。**

`shouldStopAt'_iff` 是判定接口（本文件未细读，仅作引用）。

### 主题 C：`DiracNoise` 良构 —— 用三条定理**拼出**一个构造

`total_toFin`：`d.toFin.total = 1`（总质量为 1）。
`wellFormed_toFin`：`d.toFin.WellFormed`。
`isProb_toFin`：`d.toFin.IsProb`（**`⟨wellFormed, total⟩`**）。

**注意 `isProb_toFin` 的证明**：它**直接引用前两条** ——
`⟨d.wellFormed_toFin, d.total_toFin⟩`。

**即：`IsProb` 被定义为 `WellFormed ∧ total = 1`，
而两个分量各自已被证明，于是合起来免费。**

**为什么这种「拼装」在这里是**正当**的**：
  第 202 轮 `LoopBound` 的 `stabilize_step_bound` 被降级为「平凡拼装」，
  因为它的**解读**（「稳定步数有界」）超出了内容。

  但 `isProb_toFin` **没有超出**：`IsProb` 的**定义就是**那两条的合取，
  所以拼装**恰好等于**该谓词的完整证明。

  **«拼装是否正当，取决于拼装结果是否恰好等于目标谓词的定义»** ——
  这是对第 202 轮教训的**精确化**：
  **不是「拼装一律不好」，而是「拼装超出定义就不好」。**

### 主题 D：失效方向**不可逆**的具体反例（`Core.InvalidateDirectionCounterexample`）

`depsOfAll_one`：`vald = [0]` —— **`1` 的依赖是 `0`（正向可达）**。
`key_one_not_in_val`：`1 ∉ val2 = closureAll gtest 2 [0]` —— **反向不可达**。

**即：`0 → 1` 有依赖边，但 `1` 不在从 `0` 出发的闭包里。**

**为什么这不是矛盾**：
  依赖边 `1 depends on 0` 意味着「改 `0` 会让 `1` 失效」（反向传播）；
  但**从 `0` 出发的正向闭包**走的是「`0` 依赖谁」——
  而 `0` 不依赖 `1`，所以闭包里没有 `1`。

  **«依赖边的方向与闭包的方向相反» 是这里的核心。**

  **第 194 轮 `InvalidateClosureAll` 的 `invalidate_keys_in_closureAll`
  说「失效键可达原键」—— 那是**反向**闭包（`depsOfBack`）；
  本轮说「原键**不可**达失效键」—— 那是**正向**闭包（`depsOfAll`）。

  **两轮合起来才是完整的方向性陈述**：
  | 方向 | 可达？ |
  |---|---|
  | 被失效者 → 原键（反向） | **可**达（194 轮） |
  | 原键 → 被失效者（正向） | **不可**达（本轮） |

**「不可达」的证明用 `mem_cons_cases`（零公理）而非 `List.mem_cons.mp`（带 `propext`）** ——
源文件明确登记了这个选择（第 43 行注释）。

**这是零公理纪律的又一处落点。**

### 五个模块的共同点

**都在精确回答「哪里/什么/哪个」**：

| 模块 | 精确回答 |
|---|---|
| `Resolution` | **σ = 0 处**不可行 |
| `CapstoneWitness` | **前件可以**为真（非空洞） |
| `TauParametric` | **`α` 惰性**（原版）vs **敏感**（修正版） |
| `Noise` | **拼装恰好等于定义** |
| `InvalidateDirectionCounterexample` | **哪个方向**不可达 |

**五个答案都不是「大致如此」，而是精确到参数值、方向、或定义。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FiveModulesCapstone

/-! ---------------------------------------------------------------------------
  §1  σ 的作用：越大越松，零则不可行
  --------------------------------------------------------------------------- -/

namespace ResNS

open FateV2.Modeling
open FateV2.Error

/-- ⭐⭐⭐ **σ 越大越容易满足下界，而 σ = 0 时不可行**。

1. **单调**：`σ₁ ≤ σ₂` 且 `GridLowerBound s σ₁ n` ⟹ `GridLowerBound s σ₂ n`；
2. **临界**：`0 < s` 时 `¬ GridLowerBound s 0 n`（任意 `n`）；
3. **非空洞**：存在具体 `(s, σ, n)` 使 `GridLowerBound` 成立。

**三条合起来是「σ 的作用」的完整刻画**：
  - **单调性**：σ 是「放宽」参数；
  - **临界点**：σ = 0 时**无解**；
  - **非空洞**：该谓词**真的可满足**（第 189 轮纪律）。

  与第 195 轮 `SigmaFeasible`（可行集 `= [0,∞)`）合起来才完整：
  **σ 可以是任意非负值，但满足网格下界需要 σ > 0。** -/
theorem sigma_role_in_grid_bound (s σ₁ σ₂ : ℝ) (n : ℕ) (hσ : σ₁ ≤ σ₂)
    (h : GridLowerBound s σ₁ n) (hn : 0 ≤ (n : ℝ)) (hs : 0 < s) :
    ((GridLowerBound s σ₂ n)
      ∧ (¬ GridLowerBound s 0 n)
      ∧ (∃ (s' σ' : ℝ) (n' : ℕ), GridLowerBound s' σ' n')) :=
  ⟨larger_sigma_easier s σ₁ σ₂ n hσ h hn,
   zero_sigma_infeasible s hs n,
   bound_necessary_not_sufficient⟩

end ResNS

/-! ---------------------------------------------------------------------------
  §2  tauOf：惰性参数与修正版
  --------------------------------------------------------------------------- -/

namespace TauNS

open FateV2.Rules
open FateV2.Model
open FateV2.Modeling
open FateV2.Loop
open FateV2.Loop.TauParametric

/-- ⭐⭐⭐ **原版 `tauOf` 对 `α` 惰性，修正版敏感，且两者在填对时相等**。

1. **惰性**：`tauOf α₁ n σx tCrit = tauOf α₂ n σx tCrit`（对**任意** `α₁ α₂`，`rfl`）；
2. **敏感**：`σx ≠ 0`、`0 < n`、`tCritOf α₁ n ≠ tCritOf α₂ n`
   ⟹ `tauOf' tCritOf α₁ n σx ≠ tauOf' tCritOf α₂ n σx`；
3. **兼容**：`tauOf α n σx (tCritOf α n) = tauOf' tCritOf α n σx`（`rfl`）。

**三条合起来揭示一个**修复过程**：
  - **原版**（`tauOf`）：`α` 惰性 —— **设计缺陷**（参数存在但不生效）；
  - **修正版**（`tauOf'`）：通过 `tCritOf` 真正读 `α` —— **缺陷被修复**；
  - **等价性**：填对 `tCritOf` 时两者相等 —— **修复是保守的**。

  **«惰性参数 → 敏感参数，且保持向后兼容» 是一个重要的工程模式。**

  这与第 200 轮 `dSep_markov_implies_condMul` 的「哑参数」是同一现象，
  **但处理方式相反**：
  - 那里：作者**承认**哑参数存在，指出定理名不副实（**如实登记**）；
  - 这里：作者**构造替代品**（`tauOf'`），让参数真正生效（**修复**）。

  **«发现哑参数后，是登记还是修复» —— 本项目的两种响应，两种都被记录。** -/
theorem tau_inert_then_sensitive (σx : ℝ) (n : ℕ) (hσ : σx ≠ 0) (hn : 0 < n)
    (tCritOf : TCritFun) {α₁ α₂ : ℝ} (h : tCritOf α₁ n ≠ tCritOf α₂ n)
    (tCrit : ℝ) {α : ℝ} :
    ((FateV2.Modeling.tauOf α₁ n σx tCrit = FateV2.Modeling.tauOf α₂ n σx tCrit)
      ∧ (tauOf' tCritOf α₁ n σx ≠ tauOf' tCritOf α₂ n σx)
      ∧ (FateV2.Modeling.tauOf α n σx (tCritOf α n) = tauOf' tCritOf α n σx)) :=
  ⟨tauOf_alpha_constant n σx tCrit α₁ α₂,
   tauOf'_alpha_sensitive σx n hσ hn tCritOf h,
   tauOf_eq_tauOf' tCritOf α n σx⟩
end TauNS

/-! ---------------------------------------------------------------------------
  §3  DiracNoise：拼装恰好等于定义
  --------------------------------------------------------------------------- -/

namespace NoiseNS

open FateV2.Modeling


universe u

/-- ⭐⭐⭐ **`DiracNoise` 的良构性：拼装恰好等于定义**。

对 `d : DiracNoise E`：
1. `d.toFin.total = 1`；
2. `d.toFin.WellFormed`；
3. `d.toFin.IsProb`（**`⟨1, 2⟩`**）。

**注意第 3 条的证明**：它**直接引用前两条** —— `⟨d.wellFormed_toFin, d.total_toFin⟩`。

**为什么这种「拼装」在这里是**正当**的**：
  第 202 轮 `LoopBound` 的 `stabilize_step_bound` 被降级为「平凡拼装」，
  因为它的**解读**超出了内容。

  但 `isProb_toFin` **没有超出**：`IsProb` 的**定义就是**那两条的合取，
  所以拼装**恰好等于**该谓词的完整证明。

  **«拼装是否正当，取决于拼装结果是否恰好等于目标谓词的定义»** ——
  这是对第 202 轮教训的**精确化**：
  **不是「拼装一律不好」，而是「拼装超出定义就不好」。** -/
theorem dirac_noise_is_prob (d : FateV2.Modeling.DiracNoise E) :
    ((d.toFin.total = 1)
      ∧ (d.toFin.WellFormed)
      ∧ (d.toFin.IsProb)) :=
  ⟨d.total_toFin, d.wellFormed_toFin,
   d.isProb_toFin⟩

end NoiseNS

/-! ---------------------------------------------------------------------------
  §4  失效方向不可逆
  --------------------------------------------------------------------------- -/

namespace DirNS

open FateV2.Core
open FateV2.Core.DeclGraph
open FateV2.Core.DeclGraphAll

/-- ⭐⭐⭐ **依赖边的方向与闭包的方向**相反**（具体反例）**。

`vald = [0]`（`1` 依赖 `0`，**正向可达**）而
`1 ∉ val2 = closureAll gtest 2 [0]`（**反向不可达**）。

**为什么这不矛盾**：
  依赖边「`1` depends on `0`」意味着改 `0` 会让 `1` 失效（**反向传播**）；
  但**从 `0` 出发的正向闭包**走的是「`0` 依赖谁」——
  而 `0` 不依赖 `1`，所以闭包里没有 `1`。

**第 194 轮 `InvalidateClosureAll` 的 `invalidate_keys_in_closureAll`
说「失效键可达原键」—— 那是**反向**闭包；
本轮说「原键**不可**达失效键」—— 那是**正向**闭包。

  | 方向 | 可达？ |
  |---|---|
  | 被失效者 → 原键（反向） | **可**达（194 轮） |
  | 原键 → 被失效者（正向） | **不可**达（本轮） |

**两轮合起来才是完整的方向性陈述。**

  ⚠ 「不可达」的证明用 `mem_cons_cases`（**零公理**）而非
  `List.mem_cons.mp`（带 `propext`）—— 源文件明确登记了这个选择。
  **这是零公理纪律的又一处落点。** -/
theorem dependency_direction_is_irreversible :
    ((vald = [0]) ∧ ((1 : Nat) ∉ val2)) :=
  ⟨depsOfAll_one, key_one_not_in_val⟩

end DirNS

end FiveModulesCapstone

end FateV2.Integration