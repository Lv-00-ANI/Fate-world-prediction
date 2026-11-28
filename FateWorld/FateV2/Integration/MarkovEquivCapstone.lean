import FateWorld.FateV2.Predict.MarkovEquivalence

/-!
# Integration · Predict · 全局/局部 Markov 等价链

## 本文件做什么

`Predict/MarkovEquivalence.lean` 有 **21 条定理**，被 **6 个模块 import**，
却没有任何一个调用它的名字。本文件消费其中三条核心结果：

| 定理 | 内容 |
|---|---|
| `localMarkov_iff_LM` | `LocalMarkov` 与 `DAGFactorization.LM` 是同一谓词 |
| `globalMarkov_implies_condMulLike_at_parent` | `GlobalMarkov` 在父集上给 `CondMulLike` |
| `globalMarkov_implies_localMarkov` | 加分离前提后，`GlobalMarkov` 蕴含逐点 `CondMulLike` |

## 组合的实质

这三条构成**一条方向明确的蕴含链**：

```
GlobalMarkov  --[在 dSep 前提下]-->  CondMulLike（逐点）
LocalMarkov   --[rfl]-->             LM
```

前者的「逐点」形式（`..._at_parent`）与「全称」形式
（`..._implies_localMarkov`）**不是**同一个命题 ——
后者需要 `∀ v` 的分离前提，前者只需单个 `v` 的。
本文件把两种量化形式并置，下游按需取用。

`localMarkov_iff_LM` 则是**纯 `rfl` 等价**：它说明库内有两个名字
指同一个谓词。把它与上两者并置，使下游明白「局部 Markov」
在两个命名空间里是同一个东西 —— 这是跨模块引用的必要前提。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace MarkovEquivCapstone

open FateV2.Modeling
open Finset
open FateV2.Modeling.Graph
open FateV2.Predict.MarkovEquivalence

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- ⭐⭐ **`LocalMarkov` 的两个名字是同一个谓词**。

`LocalMarkov G p ↔ DAGFactorization.LM G p`，且这是 `rfl`。

**为什么值得一条定理**：库内这个谓词有两个名字（`LocalMarkov` 与 `LM`），
分布在不同的命名空间。下游若要跨模块引用，必须先知道它们是同一个东西 ——
否则会以为需要证明两者等价。本定理把这个「同一性」显式化。 -/
theorem localMarkov_two_names {G : DAG V} {p : (V → α) → ℝ} :
    (LocalMarkov G p ↔ FateV2.Predict.DAGFactorization.LM G p) :=
  localMarkov_iff_LM

/-- ⭐⭐⭐ **`GlobalMarkov` 到 `CondMulLike` 的两种量化形式**。

给定 `GlobalMarkov G p`：
1. **单点形式**：对任意 `v`，只要 `v` 的分离条件成立，
   就有 `CondMulLike (parents v) {v} (univ \ {v}) p`；
2. **全称形式**：若**所有** `v` 的分离条件成立，
   则对所有 `v` 都有上述 `CondMulLike`。

**这两条不是同一个命题**：第 2 条需要 `∀ v` 的分离前提，第 1 条只需单个。
下游做「逐点」推理时用第 1 条即可，不必先证全称前提 ——
这是分开引用时容易搞混的方向。本文件把两者并置，明确这一差别。 -/
theorem globalMarkov_two_quantifications (G : DAG V) (p : (V → α) → ℝ)
    (hGM : GlobalMarkov G p) :
    (∀ v : V,
        G.dSep (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v}) →
        CondMulLike (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v}) p)
      ∧ ((∀ v : V,
            G.dSep (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v})) →
          ∀ v : V,
            CondMulLike (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v}) p) :=
  ⟨fun v hsep => globalMarkov_implies_condMulLike_at_parent G p hGM v hsep,
   fun hsep => globalMarkov_implies_localMarkov G p hGM hsep⟩

/-- ⭐⭐ **全局 Markov 的完整下降链：GM ⟹ 逐点 CondMulLike ⟹ 局部 Markov 名**。

把三条结果串起来：
1. `GlobalMarkov G p` 在分离前提下给出逐点 `CondMulLike`；
2. `LocalMarkov` 与 `LM` 是同一谓词（`rfl`）。

**组合的意义**：这正是「全局 Markov 公理 ⟹ 局部 Markov 公理」的
**标准教科书推导**在库内的落点。下游若要引用这条推导，
需要同时知道「下降怎么走」与「局部 Markov 叫什么名」——
两者来自不同定理，本定理把它们一次送上。 -/
theorem globalMarkov_descent_chain (G : DAG V) (p : (V → α) → ℝ)
    (hGM : GlobalMarkov G p)
    (hsep : ∀ v : V, G.dSep (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v})) :
    (∀ v : V, CondMulLike (G.parents v) ({v} : Finset V) ((univ : Finset V) \ {v}) p)
      ∧ (LocalMarkov G p ↔ FateV2.Predict.DAGFactorization.LM G p) :=
  ⟨globalMarkov_implies_localMarkov G p hGM hsep, localMarkov_iff_LM⟩

end MarkovEquivCapstone

end FateV2.Integration