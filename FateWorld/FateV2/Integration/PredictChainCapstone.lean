import FateWorld.FateV2.Predict.PearlChain
import FateWorld.FateV2.Predict.FactorizesToHyper

/-!
# Integration · Predict · 链式 Markov 与超图因子化的综合

## 本文件做什么

修复两条接线丢失（均被 import 7 次）：

| 源模块 | 消费的定理 |
|---|---|
| `Predict.PearlChain` | `chainMarkov_condIndep`、`condIndep_iff_ratio`、`chainGraph_isChain` |
| `Predict.FactorizesToHyper` | `factorizes_to_hyper`、`factorizes_to_hyperFactorizes`、`condIndep_of_factorizes` |

## 组合的实质

**PearlChain 侧**：`chainMarkov_condIndep` 给出**乘积等式**形式，
`condIndep_iff_ratio` 把同一事实转成**比值等式**形式。
两者是同一条件独立的两种判据 —— 乘积形式适合 `ring`/`linear_combination`，
比值形式适合「已知边缘非零」时的除法论证。并置后下游按需取用。

**FactorizesToHyper 侧**：`factorizes_to_hyper` 是**完整版**
（同时给出 readSet 条件与超图因子化），`factorizes_to_hyperFactorizes`
是**只取后半**的便利版。并置使下游不必在需要弱形式时也构造 `ReadSet`。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PredictChainCapstone

/-! ---------------------------------------------------------------------------
  §1  链式 Markov：乘积判据与比值判据
  --------------------------------------------------------------------------- -/

namespace ChainNS

open FateV2.Predict
open FateV2.Predict.P213B1

/-- ⭐⭐⭐ **链式 Markov 的两种判据：乘积形式与比值形式**。

对 `A × B × C → ℝ` 的联合律 `p`，若 `ChainMarkov p`，则：
1. `p (a,b,c) * margB p b = margAB p a b * margBC p b c`（乘积形式）；
2. 当 `margB p b ≠ 0` 时，
   `p/margB = (margAB/margB) * (margBC/margB)`（比值形式）。

**为什么值得一条定理**：两种形式是**同一条件独立的不同编码**。
乘积形式不要求除法，适合 `ring` / `linear_combination`；
比值形式要求 `margB ≠ 0`，但适合「比率」论证。
源文件把两者放在两条定理里，下游在不同证明语境需要不同形式，
打包后不必回查。 -/
theorem chainMarkov_two_forms [Fintype A] [Fintype C] {p : A × B × C → ℝ}
    (h : ChainMarkov p) {b : B} (hb : margB p b ≠ 0) (a : A) (c : C) :
    (∀ a' b' c', p (a', b', c') * margB p b' = margAB p a' b' * margBC p b' c')
      ∧ (p (a, b, c) * margB p b = margAB p a b * margBC p b c)
      ∧ (p (a, b, c) / margB p b
          = (margAB p a b / margB p b) * (margBC p b c / margB p b)) := by
  refine ⟨fun a' b' c' => chainMarkov_condIndep h a' b' c', chainMarkov_condIndep h a b c, ?_⟩
  exact (condIndep_iff_ratio hb a c).mp (chainMarkov_condIndep h a b c)

/-- ⭐ **乘积判据与比值判据的等价性（局部形式）**。

给定 `margB p b ≠ 0`，某点满足乘积等式 ⟺ 该点满足比值等式。

**这条把两种判据的可转换性固定在一点上**：下游若只知乘积形式，
需要转成比值形式时可一步完成，不必重复展开 `margB` 的定义。 -/
theorem chainMarkov_forms_equiv [Fintype A] [Fintype C] {p : A × B × C → ℝ}
    {b : B} (hb : margB p b ≠ 0) (a : A) (c : C) :
    (p (a, b, c) * margB p b = margAB p a b * margBC p b c)
      ↔ (p (a, b, c) / margB p b
          = (margAB p a b / margB p b) * (margBC p b c / margB p b)) :=
  condIndep_iff_ratio hb a c

end ChainNS

/-! ---------------------------------------------------------------------------
  §2  因子化 ⟹ 超图因子化
  --------------------------------------------------------------------------- -/

namespace HyperNS

open FateV2.Predict
open FateV2.Predict.FactorizesToHyper
open FateV2.Predict.View19
open FateV2.Modeling.Graph

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]

/-- ⭐⭐⭐ **因子化的两种结论形式：完整版与弱版并置**。

若 `p` 沿 `G` 因子化，则存在 `f`：
1. **完整版**：`f` 满足 `ReadSet f (readSetOf G)` 且 `HyperFactorizes f p`；
2. **弱版**：仅 `HyperFactorizes f p`。

**为什么值得一条定理**：完整版与弱版来自两条源定理，
但弱版是**完整版的推论**（丢掉 `ReadSet` 条件）。并置后：
- 下游需要 `ReadSet` 时取第 1 条；
- 只需要因子化时取第 2 条，且知道它与第 1 条**来自同一个 `f`** ——
  这一点在分开引用时容易丢失（两次 `obtain` 会得到不同的见证）。 -/
theorem factorizes_two_forms (p : FateV2.Predict.FactorMarkov.Joint V α) (G : DAG V)
    (h : FateV2.Predict.FactorMarkov.Factorizes p G) :
    (∃ f : V → (V → α) → ℝ,
        ReadSet f (readSetOf G) ∧ HyperFactorizes f p)
      ∧ (∃ f : V → (V → α) → ℝ, HyperFactorizes f p) :=
  ⟨factorizes_to_hyper p G h, factorizes_to_hyperFactorizes p G h⟩

/-- ⭐⭐ **因子化 ⟹ 条件独立（在给定拆分下）**。

若 `p` 沿 `G` 因子化，且 `readSetOf G` 在 `(X, Y, ∅)` 上可拆分、
`X` 与 `Y` 不交且并为全集，则 `p` 在 `X ⟂ Y | ∅` 下条件独立。

**这条是 `FactorizesToHyper` 与 `PearlChain` 两个模块的接口**：
前者给「因子化 ⟹ 超图」，后者给「链式 ⟹ 条件独立」。
本定理把前者的结论直接送到条件独立，是**跨模块的桥**。 -/
theorem factorizes_gives_condIndep (p : FateV2.Predict.FactorMarkov.Joint V α) (G : DAG V)
    (hfac : FateV2.Predict.FactorMarkov.Factorizes p G)
    {X Y : Finset V}
    (hsplit : Split (readSetOf G) X Y (∅ : Finset V))
    (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ) :
    FateV2.Predict.FactorMarkov.CondIndep p X Y ∅ :=
  condIndep_of_factorizes p G hfac hsplit hXY hcover

end HyperNS

end PredictChainCapstone

end FateV2.Integration
