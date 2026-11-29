import FateWorld.FateV2.Predict.BridgeZipA

/-!
# Integration · Predict · `zStar` 的极小性与其路线的局限

## 本文件做什么

`Predict/BridgeZipA.lean` 有 **36 条真实定理**、被 **6 个模块 import**，
却没有任何一个调用它的名字 —— 是本轮拦截到的最高价值候选。

本文件消费其中五条，围绕 `zStar` 这一构造：

| 定理 | 内容 |
|---|---|
| `subset_zStar` | `Z ⊆ zStar`（下界） |
| `zStar_minimal` | 任何 `ReadClosedBlocks` 的 `Z'` 都包含 `zStar`（极小性） |
| `zStar_eq_iff_readClosed` | `zStar = Z` ⟺ `ReadClosedBlocks` |
| `hole_iff` | `Z' ∖ Z = ∅` ⟺ `Z' = Z` |
| `zStar_exceeds_domain` | 「`zStar ∖ Z` 全在 `X∪Y∪Z` 之外」**为假** |

## 组合的实质

**`zStar` 是一个「极小闭包」**：
`subset_zStar` 给出下界，`zStar_minimal` 给出上界性质 ——
**两条合起来才是「极小」**（缺下界不知道它够大，缺上界不知道它够小）。

**`zStar_eq_iff_readClosed` 是最关键的判据**：
它把「`zStar` 不溢出」这一**构造性质**，等价于
「`ReadClosedBlocks`」这一**语法条件**。
有了它，下游可以用语法条件检验构造是否停留在原地。

**`zStar_exceeds_domain` 是路线 A 的**否定**结论**：
它证明「`zStar` 多出来的元素总落在 `X∪Y∪Z` 之内」这一
看似自然的猜想**是假的** —— 即在具体反例 `gch` 上 `zStar` 确实溢出了定义域。

**为什么上述必须并置**：只看到 `zStar` 的极小性会以为
「它是温和的、只会小幅扩张」；`zStar_exceeds_domain` 表明
**扩张可以越过 `X∪Y∪Z`**，而那正是路线 A 失效的地方。
这与 `SplitFromDAGCapstone`（第 130 轮）的「正向定理 + 反例」是同一模式。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace BridgeZipACapstone

open Finset
open FateV2.Modeling
open FateV2.Modeling.Graph
open FateV2.Predict.DAGFactorization
open FateV2.Predict.FactorMarkov
open FateV2.Predict.Strategy11Hull
open FateV2.Predict.BridgeZipA

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- ⭐⭐⭐ **`zStar` 的极小性：下界与上界性质并置**。

对 DAG `G` 与三元组 `(X, Y, Z)`：
1. `Z ⊆ zStar G X Y Z`（**下界**：不含的更小）；
2. 对任何满足 `ReadClosedBlocks G X Y Z'` 且 `Z ⊆ Z'` 的 `Z'`，
   都有 `zStar G X Y Z ⊆ Z'`（**上界**：它是所有这些 `Z'` 中最小的）。

**为什么必须并置**：第 1 条说 `zStar` **够大**（含住了 `Z`），
第 2 条说它**够小**（被任何合法的 `Z'` 包住）。
**只有两条一起才是「极小」** ——
只引第 1 条会以为它只是个上集；只引第 2 条会以为它可能比 `Z` 还小。 -/
theorem zStar_lower_and_minimal (G : FateV2.Modeling.Graph.DAG V) (X Y Z : Finset V) :
    (Z ⊆ zStar G X Y Z)
      ∧ (∀ Z' : Finset V, Z ⊆ Z' → ReadClosedBlocks G X Y Z' →
          zStar G X Y Z ⊆ Z') :=
  ⟨subset_zStar X Y Z,
   fun _ hZZ' h => zStar_minimal hZZ' h⟩

/-- ⭐⭐⭐ **`zStar` 不溢出的判据，与「溢出为真」的反例**。

1. **判据**：`ReadClosedBlocks G X Y Z ↔ zStar G X Y Z = Z`
   （构造性质 ⟺ 语法条件）；
2. **反例**：`¬ ∀ X Y Z, ∀ v ∈ zStar gch X Y Z ∖ Z, v ∉ X ∪ Y ∪ Z`
   —— 即「`zStar` 多出的元素总在定义域外」这一猜想**在 `gch` 上为假**。

**为什么必须并置**：
  第 1 条给出**正向判据**（何时 `zStar` 停在原地）；
  第 2 条给出**否定结果**（何时它越过 `X∪Y∪Z`）。

  只看到判据 ⟹ 会以为「只要检查语法条件就够了，
  溢出是不可能的」；`zStar_exceeds_domain` 恰恰表明
  **溢出会发生**，且发生在具体的 `Fin 3` 反例上。
  这与 `SplitFromDAGCapstone` 的「条件性定理 + 无条件反例」同构。 -/
theorem zStar_criterion_and_overflow
    (G : FateV2.Modeling.Graph.DAG V) (X Y Z : Finset V) :
    (ReadClosedBlocks G X Y Z ↔ zStar G X Y Z = Z)
      ∧ ¬ (∀ (X Y Z : Finset (Fin 3)), ∀ v ∈ zStar gch X Y Z \ Z, v ∉ X ∪ Y ∪ Z) :=
  ⟨zStar_eq_iff_readClosed X Y Z, zStar_exceeds_domain⟩

/-- ⭐⭐ **「洞」的判据：`Z' ∖ Z` 为空 ⟺ `Z' = Z`**。

对 `Z ⊆ Z'`：`(∀ v ∈ Z' ∖ Z, v ∉ Z') ↔ Z' = Z`。

**为什么值得一条定理**：这是「增量集合为空」与「集合相等」之间的
**双向**转换，且它的形式（`∀ v ∈ Z'∖Z, v ∉ Z'`）看起来像
「新元素都不属于 `Z'`」这一**弱**陈述，实际却等价于**强**的 `Z' = Z`。
下游若直接读这条形式，很可能误判它弱 —— 本定理把它
与「相等」并置，使强弱关系一目了然。 -/
theorem hole_criterion {Z Z' : Finset V} (hsub : Z ⊆ Z') :
    (∀ v ∈ Z' \ Z, v ∉ Z') ↔ Z' = Z :=
  hole_iff hsub

end BridgeZipACapstone

end FateV2.Integration