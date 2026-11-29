import FateWorld.FateV2.Predict.MarkovBridgeTheorem
import FateWorld.FateV2.Modeling.Sigma

/-!
# Integration · Predict/Modeling · Pearl 1.2.4 的双向桥，与 σ 的唯一性

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.MarkovBridgeTheorem` | 3 | Pearl 1.2.4 的正反两向 |
| `Modeling.Sigma` | 7 | σ 的唯一性与已知非平凡的桥 |

## 消费的定理

`Predict.MarkovBridgeTheorem`（namespace `FateV2.Predict.MarkovBridgeTheorem`）：
- `pearl_1_2_4_chain`  可分离 ⟹ `CondMul`（**正向**）
- `cond_mul_implies_separable_chain`  `CondMul` + 正性 ⟹ 可分离（**反向**）
- `chain_markov_implies_pearl_1_2_4`  `ChainMarkov`（更强假设）⟹ `CondMul`

`Modeling.Sigma`（namespace `FateV2.Modeling`）：
- `sigma_locked`  两个拟合边界的 σ **必相等**
- `sigmaBridge_not_trivially_true`  `SigmaBridge` **不是**恒真
- `sigmaBridge_transfer`  桥成立时两条腿相等

## 组合的实质

### 主题 A：Pearl 1.2.4 是一个**双向**等价（带前提）

**正向**：可分离 ⟹ `CondMul`（`pearl_1_2_4_chain`）；
**反向**：`CondMul` + **正性** ⟹ 可分离（`cond_mul_implies_separable_chain`）。

**为什么必须并置**：
  只给正向 ⟹ 会以为 `CondMul` 是**弱**条件（可分离的推论即可得到它）；
  只给反向 ⟹ 看不出它需要**额外前提**（正性）。

  并置后才是精确图景：**两者互为充要，但反方向需要正性** ——
  这个不对称正是 Pearl 1.2.4 的真正内容：
  「乘法形式」与「因子分解形式」在有正性时等价，
  无正性时只有一方向成立。

**`chain_markov_implies_pearl_1_2_4` 是第三条通道**：
`ChainMarkov` 是一个**更强**的假设（源文件明说），
它直接推出 `CondMul`（不需要可分离前提）。

**三条通道合起来**才完整：
| 假设 | 结论 | 需要的额外前提 |
|---|---|---|
| 可分离 | `CondMul` | 无 |
| `CondMul` | 可分离 | **正性** |
| `ChainMarkov` | `CondMul` | 无（假设本身更强） |

### 主题 B：σ 的唯一性 + 已知非平凡的桥

**`sigma_locked` 是唯一性**：
若 `(σ₁, γ₁)` 与 `(σ₂, γ₂)` **都**是拟合边界，则 `σ₁ = σ₂`。

**证明是双向不等式**：`σ₁ ≤ E γ₂ = σ₂` 且 `σ₂ ≤ E γ₁ = σ₁`。
**这不需要任何额外假设**（如凸性）—— 纯粹由边界的定义得出。

**这与第 35 轮 `DecompositionCapstone` 形成对比**：
那里「严格凸 + 强制 ⟹ 唯一最小**点** `γ`」；
这里「两个边界 ⟹ 唯一 `σ`」（但 `γ` 可以不同！）。

**这个对比很有意义**：
- `Decomposition` 问的是 **`γ` 的唯一性**（需要严格凸）；
- `Sigma` 问的是 **`σ` 的唯一性**（不需要任何假设）。

  即：**`σ` 总是唯一的，`γ` 不总是** ——
  因为 `σ` 是边界的**值**（由定义强制相等），
  而 `γ` 是取得该值的**位置**（可能有多处）。

**`sigmaBridge_not_trivially_true` 是本轮的诚实关键**：
`¬ ∀ a b, SigmaBridge a b` —— 桥**不是**恒真的。

**为什么这条必须单列**：
  若无人指出，读者可能以为 `SigmaBridge` 是个**弱到自动成立**的关系
  （例如 `a = b` 之类）。那样「桥」就没有信息量。

  本定理证明它**不**恒真（取 `a = 0, b = 1` 即失败），
  于是 `sigmaBridge_transfer`（桥成立 ⟹ 两腿相等）**才有内容** ——
  它是一个**约束**，不是重言式。

  **这是「否定平凡性」的模式**：
  与第 48 轮 `Quote` 的「部分保真」、第 47 轮 `RetreatPlan` 的
  「前件重述」相比，这里是**反面**：证明某关系**不是**平凡的。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PearlSigmaCapstone

/-! ---------------------------------------------------------------------------
  §1  Pearl 1.2.4：三条通道
  --------------------------------------------------------------------------- -/

namespace PearlNS

open FateV2.Modeling
open FateV2.Predict.FinCondIndep
open FateV2.Predict.MarkovBridgeTheorem

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- ⭐⭐⭐ **Pearl 1.2.4 的双向等价（反方向需正性）**。

1. **正向**：若存在分解 `p((x,y),z) = f x z · g y z`，则 `CondMul p`；
2. **反向**：在 `α`、`β` 非空且 `p` **处处严格正**时，
   `CondMul p` ⟹ 存在上述分解。

**为什么这个不对称是本质的**：
  正向**不需要**任何额外前提（纯代数展开）；
  反向**需要正性** —— 因为要从 `CondMul`
  （一个乘积等式）**构造出** `f, g`，必须除以边缘概率。

  若 `p` 在某点为零，「除以边缘」失效，反向不再成立。

  所以 Pearl 1.2.4 **不是**一个无条件的"两种表述等价"，
  而是「**在正分布上**两种表述等价」——
  这正是源文件把两个方向分成两条定理的原因。 -/
theorem pearl_bidirectional (p : FinJoint α β γ) [Nonempty α] [Nonempty β] :
    ((∃ (f : α → γ → ℝ) (g : β → γ → ℝ),
        ∀ x y z, p ((x, y), z) = f x z * g y z) → CondMul p)
      ∧ ((∀ x y z, 0 < p ((x, y), z)) → CondMul p →
          ∃ (f : α → γ → ℝ) (g : β → γ → ℝ),
            ∀ x y z, p ((x, y), z) = f x z * g y z) :=
  ⟨fun hsep => pearl_1_2_4_chain p hsep,
   fun hpos h => cond_mul_implies_separable_chain p h hpos⟩

/-- ⭐⭐⭐ **第三条通道：`ChainMarkov` 直接给 `CondMul`（无需可分离前提）**。

若 `p : α × β × γ → ℝ` 满足 `ChainMarkov`（**更强**的假设），则
重排后的 `fun q : (α × γ) × β => p (q.1.1, q.2, q.1.2)` 满足 `CondMul`。

**为什么这条与上一条不重复**：
  上一条的入口是「可分离」或「`CondMul + 正性」；
  本条入口是 `ChainMarkov` —— 一个**结构性**假设（链式图的条件独立），
  它比可分离**更强**（源文件明确标注）。

  于是得到三条独立通道：
  | 假设 | ⟹ `CondMul` | 额外前提 |
  |---|---|---|
  | 可分离 | ✓ | 无 |
  | `CondMul` | （反向） | **正性** |
  | `ChainMarkov` | ✓ | 无（假设本身更强） | -/
theorem chain_markov_channel (p : α × β × γ → ℝ)
    (h : FateV2.Predict.P213B1.ChainMarkov p) :
    CondMul (fun q : (α × γ) × β => p (q.1.1, q.2, q.1.2)) :=
  chain_markov_implies_pearl_1_2_4 p h

end PearlNS

/-! ---------------------------------------------------------------------------
  §2  σ 的唯一性，与已知非平凡的桥
  --------------------------------------------------------------------------- -/

namespace SigmaNS

open MeasureTheory
open FateV2.Modeling

universe u

/-- ⭐⭐⭐ **`σ` 的唯一性：不需要任何额外假设**。

若 `IsFitBoundary E σ₁ γ₁` 与 `IsFitBoundary E σ₂ γ₂` 同时成立，
则 `σ₁ = σ₂`。

**为什么这条不需要凸性（与第 35 轮形成对比）**：
  证明是**双向不等式**：
  `σ₁ ≤ E γ₂ = σ₂`（用 `σ₁` 的全称下界），
  `σ₂ ≤ E γ₁ = σ₁`（用 `σ₂` 的全称下界），
  于是 `σ₁ = σ₂`。

  **这纯粹由边界的定义得出，不需要凸性、连续性、强制性。**

  第 35 轮 `DecompositionCapstone` 问的是 **`γ` 的唯一性**，
  那**需要**严格凸 + 强制。
  两者对比揭示：**`σ`（值）总是唯一，`γ`（位置）不总是** ——
  因为 `σ` 被定义强制相等，而 `γ` 是取得该值的位置，可能有多处。 -/
theorem sigma_unique_no_convexity {E : ErrProfileFun} {σ₁ σ₂ γ₁ γ₂ : ℝ}
    (h₁ : IsFitBoundary E σ₁ γ₁) (h₂ : IsFitBoundary E σ₂ γ₂) :
    σ₁ = σ₂ :=
  sigma_locked h₁ h₂

/-- ⭐⭐⭐ **桥**不是**恒真的，因此传递引理才有内容**。

1. **非平凡**：`¬ ∀ a b : ℝ, SigmaBridge a b`
   （取 `a = 0`、`b = 1` 即失败）；
2. **传递**：若 `SigmaBridge σ_emp σ_model`，则 `σ_emp = σ_model`。

**为什么第 1 项必须单列 —— 这是本轮的诚实关键**：
  若无人指出，读者可能以为 `SigmaBridge` 是个**弱到自动成立**的关系
  （例如恒等关系）。那样「桥」就没有任何信息量，
  第 2 项也只是重言式。

  第 1 项证明它**不**恒真：存在 `(0, 1)` 不满足桥。
  于是第 2 项成为一个**真正的约束**：桥成立时，两条腿**被迫**相等。

  **「否定平凡性」是本项目少见但重要的一类陈述**：
  前几轮多见的是「登记某结论无内容」（`Quote` 的部分保真、
  `RetreatPlan` 的前件重述、`PearlGlobalMarkov` 的 `Iff.rfl` 层）；
  这里是**相反方向**：证明某关系**不是**平凡的。 -/
theorem bridge_nontrivial_and_transfers {σ_emp σ_model : ℝ}
    (h : SigmaBridge σ_emp σ_model) :
    (¬ ∀ a b : ℝ, SigmaBridge a b) ∧ (σ_emp = σ_model) :=
  ⟨sigmaBridge_not_trivially_true, sigmaBridge_transfer h⟩

end SigmaNS

end PearlSigmaCapstone

end FateV2.Integration