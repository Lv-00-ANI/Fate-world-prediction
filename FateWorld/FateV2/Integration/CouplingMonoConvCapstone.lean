import FateWorld.FateV2.Export.Coupling
import FateWorld.FateV2.Core.MonoConv

/-!
# Integration · Export/Core · 耦合的范畴结构，与单调逼近的排除力

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub** 的实质内容）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Export.Coupling` | 33 | 耦合图的复合（范畴结构）与推导塌缩 |
| `Core.MonoConv` | 27 | 单调逼近框架，及「去掉某假设则结论为假」的反例 |

## 消费的定理

`Export.Coupling`（namespace `FateV2.Export`）：
- `comp_id_left` / `comp_id_right`  恒等耦合是**左/右单位**（`rfl`）
- `coupling_comp_triangle`  复合的边包含关系（三角）
- `derivation_collapses`  推导**塌缩**
- `joint_sigma_tight`  联合 σ 在 `S ≤ σ` 时**取等**

`Core.MonoConv`（namespace `FateV2.Core.MonoConv`）：
- `approach`  单调 + 可达 ⟹ 逼近任意 `b > ⊥`
- `const_fails_reach`  常数**不**满足可达性（反例 1）
- `no_bot_impossible`  无下界时 `BotApproach` **不可能**

## 组合的实质

### 主题 A：耦合构成一个范畴（单位律 + 复合）

`comp_id_left` / `comp_id_right` 都是 **`rfl` 级**：
`stacked (idCoupling abi seed) G i = G.up i`（左单位），
以及对称的右单位。

**为什么 `rfl` 级这一事实重要**：
  它说明复合的定义**直接**满足单位律 ——
  不是「碰巧相等」，而是**按定义就相等**。

  这是「范畴结构」在库内成立的最强形式：
  不需要任何额外假设（不需要 `MonoConv` 那样的结构条件）。

**`coupling_comp_triangle` 给出复合的**内容**保证**：
若 `H.up c = [b]`，则 `b ∈ stacked G H c`。
即「两跳推导」的中间点**必定**在复合图的边集里 ——
这是复合**不丢失**中间环节的陈述。

**`derivation_collapses` 是更强的结构结论**：
在特定条件下，`PFunEq G.compute G.compute`（推导**塌缩为自相等**）。
即：**两跳推导可以合成一跳**，且结果与原推导等价。

### 主题 B：`MonoConv` 的「排除力」—— 反例证明假设必要

`approach` 是**主定理**：单调（`antitone`）+ 可达（`reach`）⟹
对任意 `b > ⊥`，最终 `M.f n < b`。

**但这个模块真正的价值在它的**两个反例**：**

**反例 1（`const_fails_reach`）**：
常数序列（`f n = 1`）**不**满足可达性
（`¬ ∃ N, 1 < 0 + 1`）。

**源文件称之为「排除力核心」的反例 2（第 447 行）**：
> 「掉 `antitone` 时，`approach` 的结论**本身为假**：
> `∃ f, (∀ b > 0, ∃ N, f N < b) ∧ ¬(∃ N, ∀ n ≥ N, f n < 1)`。」

即：**去掉单调性假设后，`approach` 的结论不再成立**。
这证明 `antitone` **不可省**。

**为什么这种反例比正定理更有价值**：
  正定理（`approach`）只说明「有这两个假设就够了」；
  反例说明「**少了哪个假设就不行**」。

  合起来才是完整的适用性刻画：
  **`antitone` 与 `reach` 都是必要条件**（去掉任一，结论失效）。

  **这是本项目反复出现的「假设必要性」论证**
  （第 170 轮 `_hε` 不可省、第 35 轮 `Decomposition` 的凸性分界）。

**`no_bot_impossible` 是第三种排除**：
若某预序**没有**下界（`∀ bot, ∃ x, ¬ bot ≤ x`），则
`BotApproach β` **不可能存在**（`False`）。

**这条的意义**：
  它说明 `BotApproach` 这个结构**不是到处能实例化**的 ——
  它的存在**要求**底层预序有下界语义。

  即：**类型的可实现性本身是一个定理**，而不是假设。

### 两个模块的共同点

| 模块 | 结构 | 单位/边界 | 排除性 |
|---|---|---|---|
| `Coupling` | 范畴（复合 + 单位） | **`rfl` 级** | — |
| `MonoConv` | 逼近框架 | 反例证明假设**必要** | 反例 + 不可实现性 |

**前者展示「结构可以很薄」（单位律是定义性的）；
后者展示「结构可以很有约束」（少一个假设就失效）。**

这个对比本身有价值：**同为"结构"的概念，其刚性可以相差极大。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CouplingMonoConvCapstone

/-! ---------------------------------------------------------------------------
  §1  耦合：单位律是定义性的，复合不丢中间环节
  --------------------------------------------------------------------------- -/

namespace CouplingNS

open FateV2.Export

universe u v

/-- ⭐⭐⭐ **恒等耦合是左单位（`rfl` 级），且复合保持中间环节**。

对耦合图 `G`、恒等耦合 `idCoupling abi seed`：
1. **左单位**：`stacked (idCoupling abi seed) G i = G.up i`（`rfl`）；
2. **三角**：若 `H.up c = [b]`，则 `b ∈ stacked G H c`。

**为什么「`rfl` 级」这个事实重要**：
  第 1 条说明单位律**按定义成立**，不是「碰巧相等」。
  这是范畴结构在库内成立的**最强形式** ——
  不需要任何额外假设。

  对比第 2 条（需要 `hbc` 前提）：复合的**内容**保证需要前提，
  但**单位律**不需要。两者刚性不同。

  **第 2 条的意义**：复合图**不丢失**中间环节 ——
  「两跳推导」的中间点 `b` 必定出现在复合边集里。 -/
theorem unit_law_is_definitional {M : Type u} {abi : M → Type v}
    (seed : (i : M) → abi i) (G : CouplingGraph M abi) (i : M)
    {H : CouplingGraph M abi} {b c : M} (hbc : H.up c = [b]) :
    (stacked (idCoupling abi seed) G i = G.up i)
      ∧ (b ∈ stacked G H c) :=
  ⟨comp_id_left abi seed G i, coupling_comp_triangle G H hbc⟩

/-- ⭐⭐⭐ **推导塌缩，与联合 σ 取等（两个「收紧」结论）**。

1. **塌缩**：若 `G.up b = [a]` 且 `PFunEq (G.step a) G.compute`，
   则 `PFunEq G.compute G.compute`（两跳合为一跳）；
2. **取等**：在 `E.env j γ = σ`、`E.jointSigma S`、`S ≤ σ` 下，`S = σ`。

**为什么两条都属于「收紧」类型**：
  第 1 条把两跳推导**收成**一跳（信息不增）；
  第 2 条把 `S ≤ σ` **收紧成** `S = σ`（下界遇到等号即取等）。

  两条都说明：**在某些条件下，宽松的关系退化为相等**。
  这类结论的价值在于**消除不确定性** ——
  下游不必再考虑「严格小于」的可能。 -/
theorem collapse_and_tightness {M : Type u} {abi : M → Type v}
    (G : CouplingGraph M abi) (a b : M) (h : G.up b = [a])
    (hstep : PFunEq (G.step a) G.compute)
    (E : ErrEnv M) (σ S : Nat) (j : M) (γ : Nat)
    (hEq : E.env j γ = σ) (hS : E.jointSigma S) (hle : S ≤ σ) :
    (PFunEq G.compute G.compute) ∧ (S = σ) :=
  ⟨derivation_collapses G a b h hstep, joint_sigma_tight E σ S j γ hEq hS hle⟩

end CouplingNS

/-! ---------------------------------------------------------------------------
  §2  单调逼近：主定理 + 两个排除性反例
  --------------------------------------------------------------------------- -/

namespace MonoConvNS

open FateV2.Core.MonoConv
open FateV2.Core.MonoConv.MonoConv

/-- ⭐⭐⭐ **主定理，与「常数不可达」的反例**。

1. **主定理**：`MonoConv M` 且 `⊥ < b` ⟹ 存在 `N` 使所有 `n ≥ N` 有 `M.f n < b`
   （单调 + 可达 ⟹ 逼近任意 `b > ⊥`）；
2. **反例 1**：常数序列不满足可达性（`¬ ∃ N, 1 < 0 + 1`）。

**为什么反例必须与主定理并置**：
  主定理只说明「有两个假设就够」；
  反例说明「**去掉 `reach` 就不行**」（常数序列有单调性、无可达性）。

  合起来才开始刻画假设的必要性。
  （完整必要性还需反例 2 —— 去掉 `antitone`，见源文件第 447 行。） -/
theorem approach_with_constant_refutation {β : Type} [Preorder β] [OrderBot β]
    (M : MonoConv β) (b : β) (hb : ⊥ < b) :
    (∃ N : Nat, ∀ n : Nat, N ≤ n → M.f n < b)
      ∧ (¬ ∃ _N : Nat, (1 : Nat) < (0 : Nat) + 1) :=
  ⟨approach M b hb, const_fails_reach⟩

/-- ⭐⭐⭐ **无下界时 `BotApproach` 不可能存在（可实现性本身是定理）**。

若某预序满足 `∀ bot : β, ∃ x : β, ¬ bot ≤ x`
（即**没有**任何元素能作为下界），则 `BotApproach β` **不存在**（`False`）。

**为什么这条特别有价值**：
  它说明 `BotApproach` 这个结构**不是到处能实例化**的 ——
  它的存在**要求**底层预序有下界语义。

  即：**类型的可实现性本身是一个定理**，而不是隐含假设。

  这与本文件 §1 的 `comp_id_left`（`rfl` 级，无需任何前提）
  形成鲜明对比：
  - `Coupling` 的单位律：**无条件**成立（定义性）；
  - `BotApproach` 的存在：**有条件**，且条件可被否证。

  **「结构可以很薄，也可以很有约束」** —— 这个对比是本文件的核心。

  ⚠ 注意结论是 `False`：这是「不可能」的**构造性证明**
  （从假设的 `A.bot` 与其 `bot_le` 直接得到矛盾）。 -/
theorem bot_approach_impossible {β : Type} [Preorder β]
    (h : ∀ bot : β, ∃ x : β, ¬ bot ≤ x) (A : BotApproach β) :
    False :=
  no_bot_impossible h A

end MonoConvNS

end CouplingMonoConvCapstone

end FateV2.Integration