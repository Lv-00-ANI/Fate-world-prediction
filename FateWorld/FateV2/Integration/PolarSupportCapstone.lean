import FateWorld.FateV2.Rules.T112FCAPolar
import FateWorld.FateV2.Bridge.AnalysisBridge

/-!
# Integration · Rules/Bridge · FCA 的双极，与「经典外壳」的账本化

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Rules.T112FCAPolar` | 6 | FCA 的极运算（`polarUp`/`polarDown`）与反例 |
| `Bridge.AnalysisBridge` | 5 | 分析声明的支撑（`Support`）与外壳覆盖 |

## 消费的定理

`Rules.T112FCAPolar`（namespace `FateV2.Rules.FormalCtx`）：
- `subset_polarUp_of_subset_polarDown`  极运算的**伴随性**（Galois 连接）
- `polarUp_eq_iff_isIntent`  `A` 是某 `S` 的极 **⟺** `A` 是闭内涵
- `isIntent_polarUp`  极**总是**闭内涵
- `upperPolar_univ_ne_univ`  上极**不**保全集（反例）

`Bridge.AnalysisBridge`（namespace `FateV2.Bridge`）：
- `claimToJudgment_support`  支撑就是声明的 `uses`
- `real_support_has_choice`  实数声明**含** `axChoice`
- `rational_support_empty`  有理数声明支撑**为空**
- `pure_not_covers_of_nonempty`  `pure` 外壳**不覆盖**实数声明

## 组合的实质

### 主题 A：FCA 双极的「正定理 + 反例」结构

`subset_polarUp_of_subset_polarDown` 是 **Galois 连接的伴随性**：
`S ⊆ polarDown A ↔ A ⊆ polarUp S` 的一个方向。
它说明极运算构成**一对伴随**，因此 `polarUp (polarDown A)` 是 `A` 的**闭包**。

`polarUp_eq_iff_isIntent` 把这个闭包概念**完全刻画**：
`A` 是某 `S` 的极 **⟺** `A` 是闭内涵（`A'' = A`）。
**这是 `iff`，不是单向** —— 说明「是极」与「是闭内涵」是**同一个性质**。

`isIntent_polarUp` 给出**总是成立**的方向：极一定是闭内涵。

**反例 `upperPolar_univ_ne_univ` 是本轮的关键**：
上极**不**保全集 —— 在 `Unit` 上取空关系，`upperPolar ⊥ univ ≠ univ`。

**为什么这个反例必须并置**：
  前三条定理都是「闭性」的**正面**陈述（闭包、闭内涵、极是闭的）。
  若只有它们，读者可能以为「极运算在集合上是良性的、保结构的」。

  本反例说明：**极运算甚至不保全集** —— 它是**反单调**的，
  且在最简单的 `Unit` 上就失败。这提醒下游：
  「闭包」是 `A ↦ A''`（两次），而**单次**极运算**不**保留任何大集合性质。

**「正定理 + 反例」是本项目最常见的模式**（第 130、143 轮等已见）。

### 主题 B：把「经典性依赖」账本化

`AnalysisBridge` 做一件很具体的事：
把「某个数学声明依赖哪些经典公理」变成**可检查的列表**。

`claimToJudgment_support` 是这个账本化的**定义**：
判定的 `support.assumptions` **就是**声明的 `uses` 列表（`rfl`）。

于是得到两个**具体对比**：
- `real_support_has_choice`：**实数**声明含 `axChoice`（依赖经典选择）；
- `rational_support_empty`：**有理数**声明支撑为**空**（不依赖任何公理）。

**为什么这个对比是本模块的核心**：
  它把 D-016 的「两级分层」（构造性核 / 经典外壳）**落到了具体数学对象上**：
  `ℚ` 在构造性核内，`ℝ` 需要经典外壳。

  这不是抽象的哲学声明，而是**可机械检查的列表差异** ——
  一个有 `axChoice`，一个是空列表。

`pure_not_covers_of_nonempty` 把账本与外壳**接起来**：
既然实数声明含 `axChoice`，而 `pure` 外壳的支撑为空，
那么 `pure` **不可能覆盖**实数声明。

**这是「账本 → 判定」的一条完整推理**：
1. 实数声明的 `uses` 含 `axChoice`（`real_support_has_choice`）；
2. `claimToJudgment` 把 `uses` 变成 `support`（`claimToJudgment_support`）；
3. `pure` 外壳只覆盖空支撑（源文件的 `covers_pure_iff`）；
4. 因此 `pure` 不覆盖实数声明（`pure_not_covers_of_nonempty`）。

### 两个模块的深层联系

**都在处理「闭/开」的边界**：

| 模块 | 概念 | 表现 |
|---|---|---|
| `T112FCAPolar` | 闭内涵（`A'' = A`） | 极运算的**不动点** |
| `AnalysisBridge` | 构造性核 vs 经典外壳 | 支撑列表的**空 vs 非空** |

**两者都是「什么被封闭住」的问题**：
- FCA：某个对象集是否**对极运算封闭**；
- 账本：某个数学对象是否**对经典公理封闭**（即不需要它们）。

这层对应使两个看似无关的模块**在方法论上同类**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PolarSupportCapstone

/-! ---------------------------------------------------------------------------
  §1  FCA 双极：伴随性、闭内涵刻画、反例
  --------------------------------------------------------------------------- -/

namespace PolarNS

open Set
open FateV2.Rules
open FateV2.Rules.FormalCtx

variable (K : FormalCtx)

/-- ⭐⭐⭐ **极运算的伴随性，与闭内涵的完全刻画**。

1. **伴随性**：若 `S ⊆ K.polarDown A`，则 `A ⊆ K.polarUp S`；
2. **完全刻画**：`(∃ S, A = K.polarUp S) ↔ Order.IsIntent K.Irel A`
   —— 「是某集合的极」**⟺**「是闭内涵」。

**为什么第 2 条是 `iff` 而这一点很关键**：
  它说明「是极」与「是闭内涵」**不是两个性质**，而是**同一个**。

  若只有单向（极 ⟹ 闭内涵），读者会以为闭内涵是**更大**的一类，
  于是「极」只是其中特殊的一些。`iff` 排除了这种可能。

  **第 1 条是第 2 条的技术基础**：Galois 连接的伴随性
  保证 `polarUp (polarDown A)` 是幂等的闭包，
  于是「极」的像恰好是闭内涵。 -/
theorem polar_adjunction_and_intent {A : Set K.MFCA} {S : Set K.GFCA}
    (hS : S ⊆ K.polarDown A) :
    (A ⊆ K.polarUp S)
      ∧ ((∃ S' : Set K.GFCA, A = K.polarUp S') ↔ Order.IsIntent K.Irel A) :=
  ⟨K.subset_polarUp_of_subset_polarDown hS, K.polarUp_eq_iff_isIntent⟩

/-- ⭐⭐⭐ **极总是闭内涵，但极运算不保全集（反例）**。

1. **正面**：对任意 `S`，`Order.IsIntent K.Irel (K.polarUp S)`
   —— 极**一定**是闭内涵；
2. **反例**：在 `Unit` 上取**空关系**（`fun _ _ => False`），
   `upperPolar ⊥ univ ≠ univ` —— 上极**不**保全集。

**为什么反例必须与前一条并置**：
  第 1 条说「极总是闭的」——听起来极运算是**良性**的（保留好性质）。
  但「闭」不是「大」：反例证明极运算**甚至不保全集**。

  具体地：`upperPolar ⊥ univ` 里没有任何元素
  （因为 `⊥` 关系下没有 `a` 与 `b` 相关），而 `univ : Set Unit` 非空。
  于是 `univ` 被极运算**缩小**了。

  **这提醒下游**：「闭包」是 `A ↦ A''`（两次极），
  而**单次**极运算是**反单调的收缩**，不保留任何大集合性质。

  **「正定理 + 反例」是本项目最常见的呈现方式**。 -/
theorem polar_intent_but_not_univ (S : Set K.GFCA) :
    (Order.IsIntent K.Irel (K.polarUp S))
      ∧ (upperPolar (fun (_ : Unit) (_ : Unit) => False) (Set.univ : Set Unit)
          ≠ (Set.univ : Set Unit)) :=
  ⟨K.isIntent_polarUp S, upperPolar_univ_ne_univ⟩

end PolarNS

/-! ---------------------------------------------------------------------------
  §2  账本化：支撑列表的对比，与外壳的不覆盖
  --------------------------------------------------------------------------- -/

namespace SupportNS

open FateV2.Core
open FateV2.Classical
open FateV2.Bridge

universe u

/-- ⭐⭐⭐ **实数与有理数声明的支撑对比（D-016 两级分层的账本化）**。

1. **账本定义**：`(claimToJudgment c concl).support.assumptions = c.uses`（`rfl`）；
2. **实数**：`axChoice ∈ (claimToJudgment (realClaim name) concl).support.assumptions`
   —— 实数声明**依赖**经典选择；
3. **有理数**：`(claimToJudgment (rationalClaim name) concl).support.assumptions = []`
   —— 有理数声明**不依赖**任何公理。

**为什么这个对比是本文件的核心**：
  它把 D-016 的「两级分层」（构造性核 / 经典外壳）**落到具体数学对象上**：
  `ℚ` 在构造性核内，`ℝ` 需要经典外壳。

  这不是抽象的哲学声明，而是**可机械检查的列表差异** ——
  一个有 `axChoice`，一个是空列表。

  **「账本化」的价值在于可检查性**：
  任何新的声明只要给出 `uses`，就能立刻看出它属于哪一级，
  而不必重新做元数学论证。 -/
theorem support_ledger_contrast (name : String) (concl : Formula u) :
    ((claimToJudgment (realClaim name) concl).support.assumptions
        = (realClaim name).uses)
      ∧ (axChoice ∈ (claimToJudgment (realClaim name) concl).support.assumptions)
      ∧ ((claimToJudgment (rationalClaim name) concl).support.assumptions = []) :=
  ⟨claimToJudgment_support (realClaim name) concl,
   real_support_has_choice name concl,
   rational_support_empty name concl⟩

/-- ⭐⭐⭐ **账本 → 判定的完整推理：`pure` 外壳不覆盖实数声明**。

`¬ Shell.covers pure (claimToJudgment (realClaim name) concl).support`。

**为什么这条把两个层次接起来了**：
  上一条给出**账本事实**（实数声明含 `axChoice`）；
  本条给出**外壳判定**（`pure` 不覆盖它）。

  推理链是：
  1. 实数声明的 `uses` 含 `axChoice`；
  2. `claimToJudgment` 把 `uses` 变成 `support`（`rfl`）；
  3. `pure` 外壳只覆盖**空**支撑（源文件的 `covers_pure_iff`）；
  4. 因此 `pure` 不覆盖实数声明。

  **这是「账本 → 判定」的完整闭环**：
  账本（列表）不是装饰，它**决定**了外壳能否覆盖。
  这正是 D-016 想表达的「经典性依赖是**可检查**的」。 -/
theorem pure_cannot_cover_real (name : String) (concl : Formula u) :
    ¬ Shell.covers pure (claimToJudgment (realClaim name) concl).support :=
  pure_not_covers_of_nonempty name concl

end SupportNS

end PolarSupportCapstone

end FateV2.Integration