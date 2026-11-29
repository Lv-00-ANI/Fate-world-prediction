import FateWorld.FateV2.Predict.BridgeThreeNode
import FateWorld.FateV2.Rules.RebaseAbstract

/-!
# Integration · Predict/Rules · 三点图的 d-分离条件，与 rebase/pushforward 的互逆

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.BridgeThreeNode` | 16 | 三点图上 `dSep` ⟹ 可分离 ⟹ `CondMul` |
| `Rules.RebaseAbstract` | 16 | `rebase`/`pushfwd` 构成互逆对 |

## 消费的定理

`Predict.BridgeThreeNode`（namespace `FateV2.Predict.BridgeThreeNode`）：
- `dSep_forces_reads`  `dSep` **强制**每个父集落在某一侧
- `factorizes_condMul_of_dSep`  `dSep` + 因子化 ⟹ `CondMul`
- `collider_not_dSep_cond`  撞子图**不**满足 `dSep`
- `collider_excluded_consistently`  撞子**恰好**被前件排除

`Rules.RebaseAbstract`（namespace `FateV2.Rules.RebaseAbstract.InvPair` 等）：
- `rebase_pushfwd`  `rebase ∘ pushfwd = id`
- `pushfwd_rebase`  `pushfwd ∘ rebase = id`
- `rebase_injective`  `rebase` **单射**
- `toEquiv_ofEquiv` / `ofEquiv_toEquiv`  `InvPair ↔ Equiv` 的往返

## 组合的实质

### 主题 A：`dSep` 前件**不是**恒真 —— 撞子反例把它排除

`factorizes_condMul_of_dSep` 是**主定理**：
`dSep {0} {2} {1}` + `Factorizes p G` ⟹ `CondMul (jointXZ p)`。

`dSep_forces_reads` 是它的**技术前提**：
`dSep` 强制每个 `pa G v` 落在 `{0,1}` 或 `{1,2}` 一侧 ——
这正是「可分离」所需的读集条件。

**但主定理的前件真的可能不成立**，源文件用撞子图证明：

`collider_not_dSep_cond`：撞子图**不**满足 `dSep {0} {2} {1}`（`decide`）。
`collider_excluded_consistently` 是三合一：
1. `Factorizes colliderP colliderDAG`（**撞子满足因子化**）；
2. `¬ CondMul (jointXZ colliderP)`（**但 `CondMul` 失败**）；
3. `¬ colliderDAG.dSep {0} {2} {1}`（**前件确实不成立**）。

**为什么这三条必须并置 —— 这是本模块的核心**：
  它证明主定理**不是**恒真：
  - 前件 1（`Factorizes`）**可以**单独成立（撞子满足）；
  - 结论（`CondMul`）**可以**单独失败（撞子失败）；
  - 而前件 2（`dSep`）**恰好**不成立。

  **即：`dSep` 前件正是排除撞子的那道门。**

  若去掉 `dSep` 前件，主定理**为假**（撞子就是反例）。

  **这与第 178 轮 `arbitrary_gamma_fails`、第 35 轮 `Decomposition`
  是同一模式**：正定理（带前件）+ 反例（去前件后为假）
  = 前件必要性的完整证明。

  **但本轮的反例更精细**：它不只是「存在反例」，
  而是**精确指出「前件恰好排除了哪个反例」**（撞子）。

### 主题 B：互逆对是**双向**的，且由此得到单射

`rebase_pushfwd`：`rebase (pushfwd s) = s`（左逆）。
`pushfwd_rebase`：`pushfwd (rebase t) = t`（右逆）。

**两条都必须**：
  只有左逆 ⟹ `pushfwd` 是单射，但 `rebase` 未必满射；
  只有右逆 ⟹ `rebase` 是满射，但 `pushfwd` 未必单射。

  两条合起来才是**互逆**（`InvPair` 的全名正是指这个）。

`rebase_injective` 是**推论**：
若 `rebase a = rebase b`，用 `pushfwd_rebase` 作用于两侧得 `a = b`。

**这个证明方向值得注意**：
  它用的是 **`pushfwd_rebase`（右逆）**，不是 `rebase_pushfwd`（左逆）。
  因为要证 `rebase` 单射，需要「消去 `rebase`」的算子 ——
  即 `pushfwd` 作为 `rebase` 的**左逆**（`pushfwd ∘ rebase = id`）。

  **「单射对应左逆」这个一般原则在此具体化**：
  `rebase_injective` 的证明正是「左逆存在 ⟹ 单射」。

`toEquiv_ofEquiv` / `ofEquiv_toEquiv` 是**构造层**的往返：
`InvPair → Equiv → InvPair` 与 `Equiv → InvPair → Equiv` 都恒等。

**为什么这层往返值得单列**：
  它说明 `InvPair` 与 `Equiv` **是同一个东西的两种表述** ——
  于是「互逆对」这个概念可以与「等价」互相转换。
  下游若已有 `Equiv`，可直接得到 `InvPair`；反之亦然。

### 两个模块的共同点

**都在处理「什么使结构成立」**：

| 模块 | 关键条件 | 反例/推论 |
|---|---|---|
| `BridgeThreeNode` | `dSep` 前件 | 撞子恰好被排除 |
| `RebaseAbstract` | 双向互逆 | 单射是推论 |

**两者都精确界定了条件的必要性/充分性** ——
  `dSep` 是**必要**的（撞子证明）；
  双向互逆是**充分**的（推出单射与满射）。

**「必要 vs 充分」的区分是证明工程的关键**：
  同一个命题，若把充分条件当必要条件用，会得出错误的限制；
  反之会得出错误的一般性。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ThreeNodeRebaseCapstone

/-! ---------------------------------------------------------------------------
  §1  三点图：dSep 强制读集，撞子被排除
  --------------------------------------------------------------------------- -/

namespace ThreeNodeNS

open FateV2.Modeling
open Finset
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.FactorRecursionRouteB (Factorizes)
open FateV2.Predict.BridgeThreeNode
open FateV2.Predict.FinCondIndep
open FateV2.Predict.ThreeNodeFactorizes

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- ⭐⭐⭐ **`dSep` 强制读集条件，由此得到 `CondMul`**。

1. **读集强制**：`G.dSep {0} {2} {1}` ⟹
   `∀ v : N, pa G v ⊆ {0,1} ∨ pa G v ⊆ {1,2}`；
2. **主定理**：`dSep` 与 `Factorizes p G` 同时成立 ⟹ `CondMul (jointXZ p)`。

**为什么第 1 条是第 2 条的技术前提**：
  第 2 条需要「可分离」（`separable_of_reads`），
  而可分离需要「每个父集只读一侧」。
  第 1 条**正是**这个条件 —— 由 `dSep` 强制而来。

  **即：`dSep` 在图结构上的后果，恰好是概率分解所需的前提。**
  这是「图 ⟹ 概率」这座桥的具体机制。

  注意第 1 条的两个选项是 `{0,1}` 与 `{1,2}` ——
  **两集合共享 `1`**，这正对应「以 `1` 为条件」的语义。 -/
theorem dsep_gives_reads_and_condmul {G : FateV2.Modeling.Graph.DAG N}
    (hd : G.dSep ({0} : Finset N) ({2} : Finset N) ({1} : Finset N))
    {p : (N → α) → ℝ} (hfac : Factorizes p G) :
    (∀ v : N, pa G v ⊆ ({0, 1} : Finset N) ∨ pa G v ⊆ ({1, 2} : Finset N))
      ∧ (CondMul (jointXZ p)) :=
  ⟨dSep_forces_reads hd, factorizes_condMul_of_dSep hd hfac⟩

/-- ⭐⭐⭐ **撞子恰好被前件排除 —— 前件必要性的完整证明**。

1. `Factorizes colliderP colliderDAG`（撞子**满足**因子化）；
2. `¬ CondMul (jointXZ colliderP)`（但 `CondMul` **失败**）；
3. `¬ colliderDAG.dSep {0} {2} {1}`（**前件确实不成立**）。

**为什么这三条必须并置 —— 这是本模块最重要的**：
  它证明主定理（上一函数）**不是**恒真：
  - 前件 1（`Factorizes`）**可以**单独成立；
  - 结论（`CondMul`）**可以**单独失败；
  - 而前件 2（`dSep`）**恰好**不成立。

  **即：`dSep` 前件正是排除撞子的那道门。**
  若去掉它，主定理**为假**（撞子就是反例）。

  **与第 178 轮 `arbitrary_gamma_fails` 相比，本轮的反例更精细**：
  它不只说「存在反例」，而是**精确指出前件排除了哪个反例**，
  并验证该反例满足**其余**前件（`Factorizes`）。
  这使「必要性」的论证**无懈可击** —— 排除了「反例其实不满足别的前提」的质疑。 -/
theorem collider_is_exactly_what_the_premise_excludes :
    (Factorizes (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool))
        FateV2.Predict.ThreeNodeFactorizes.colliderDAG)
      ∧ (¬ CondMul (jointXZ (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool))))
      ∧ (¬ FateV2.Predict.ThreeNodeFactorizes.colliderDAG.dSep
            ({0} : Finset N) ({2} : Finset N) ({1} : Finset N)) :=
  collider_excluded_consistently

end ThreeNodeNS

/-! ---------------------------------------------------------------------------
  §2  互逆对：双向互逆，由此得单射
  --------------------------------------------------------------------------- -/

namespace RebaseNS

open FateV2.Rules
open FateV2.Rules.FormalCtx
open FateV2.Rules.RebaseAbstract
open FateV2.Rules.RebaseAbstract.InvPair

universe u

/-- ⭐⭐⭐ **双向互逆，及其单射推论**。

对互逆对 `ip : InvPair O P`：
1. **左逆**：`ip.rebase (ip.pushfwd s) = s`；
2. **右逆**：`ip.pushfwd (ip.rebase t) = t`；
3. **单射**：`Function.Injective ip.rebase`。

**为什么两条互逆都必须在场**：
  只有左逆 ⟹ `pushfwd` 单射，但 `rebase` 未必满射；
  只有右逆 ⟹ `rebase` 满射，但 `pushfwd` 未必单射。
  **两条合起来才是互逆**（`InvPair` 的全名正是指此）。

**第 3 条的证明方向值得注意**：
  它用的是 **`pushfwd_rebase`（右逆）**，不是 `rebase_pushfwd`（左逆）。
  因为要证 `rebase` 单射，需要**消去 `rebase`** 的算子 ——
  即 `pushfwd` 作为 `rebase` 的**左逆**（`pushfwd ∘ rebase = id`）。

  **「单射对应左逆」这个一般原则在此具体化**：
  `rebase_injective` 的证明正是「左逆存在 ⟹ 单射」。 -/
theorem invpair_two_sided_and_injective (ip : InvPair O P) (s : Temporal O)
    (t : Temporal P) :
    (ip.rebase (ip.pushfwd s) = s)
      ∧ (ip.pushfwd (ip.rebase t) = t)
      ∧ (Function.Injective ip.rebase) :=
  ⟨ip.rebase_pushfwd s, ip.pushfwd_rebase t, ip.rebase_injective⟩

/-- ⭐⭐ **`InvPair` 与 `Equiv` 的构造层往返（两种表述同一）。**

1. `InvPair.toEquiv (InvPair.ofEquiv e) = e`（`Equiv → InvPair → Equiv` 恒等）；
2. 反向：`InvPair → Equiv → InvPair` 也是恒等。

**为什么这层往返值得单列**：
  它说明 `InvPair` 与 `Equiv` **是同一个东西的两种表述**。
  于是「互逆对」可以与「等价」互相转换：
  下游若已有 `Equiv`，可直接得到 `InvPair`；反之亦然。

  **这与第 171 轮 `LawRuleIR` 的「往返」是同一类陈述**，
  但结论更强：那里是**部分**往返（`PredId` 丢失），
  这里是**完全**往返（两个方向都恒等）。

  **「往返是否完全」是需要逐例检查的** —— 不能一概而论。 -/
theorem invpair_equiv_roundtrip {O P : Type u} (e : O ≃ P) (ip : InvPair O P) :
    (InvPair.toEquiv (InvPair.ofEquiv e) = e)
      ∧ (InvPair.ofEquiv (InvPair.toEquiv ip) = ip) :=
  ⟨toEquiv_ofEquiv e, ofEquiv_toEquiv ip⟩

end RebaseNS

end ThreeNodeRebaseCapstone

end FateV2.Integration
