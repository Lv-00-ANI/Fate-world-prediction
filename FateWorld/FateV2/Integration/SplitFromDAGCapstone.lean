import FateWorld.FateV2.Predict.SplitFromDAG

/-!
# Integration · Predict · d-sep 与 split 的双向关系（含反例）

## 本文件做什么

`Predict/SplitFromDAG.lean` 有 **12 条定理**、被 **6 个模块 import**，
却没有任何一个调用它的名字。本文件消费其中四条核心结果：

| 定理 | 内容 |
|---|---|
| `split_of_dSep` | `dSep` + 覆盖 ⟹ `Split` |
| `split_of_dSep_emptyZ` | `Z = ∅` 时的特化 |
| `dSep_not_implies_split_fin3` | `dSep ⟹ Split` **不能**无条件加全称量词 |
| `colliderDAG_not_split` | 具体反例：`colliderDAG` 上 `dSep` 成立但 `Split` 不成立 |

## 组合的实质

这四条构成一幅**完整的图景**，缺任一条都会误导：

- 只有 `split_of_dSep`：会以为 `dSep ⟹ Split` 可以**无条件**用
  （实际上 `hcover` 是必须的假设）。
- 只有 `dSep_not_implies_split_fin3`：会以为 `dSep ⟹ Split` **完全不成立**
  （实际上在覆盖条件下成立）。

**两者并置才是精确的陈述**：`dSep` 蕴含 `Split` **当且仅当**加上覆盖
条件；去掉覆盖，全称断言就被反例推翻。这正是
「条件性定理」与「无条件反例」必须同时呈现的原因。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SplitFromDAGCapstone

open FateV2.Modeling
open FateV2.Modeling.Graph
open FateV2.Predict.SplitFromDAG

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]

/-- ⭐⭐⭐ **`dSep ⟹ Split`：覆盖条件下的成立，以及去掉覆盖后的反例**。

1. **正向（带覆盖）**：`G.dSep X Y Z` 且 `X ∪ Y ∪ Z = Finset.univ` ⟹
   `Split (readSetOf G) X Y Z`；
2. **反向（反例）**：`dSep ⟹ Split` 的**全称断言为假** ——
   存在 DAG 与三元组使前件成立、后件失败。

**为什么必须并置**：
  只引第 1 条 ⟹ 误以为覆盖条件可省；
  只引第 2 条 ⟹ 误以为该蕴含根本不成立。
  合起来才是精确陈述：**在覆盖条件下成立，无条件形式被反例推翻**。
这是「条件性定理」与「无条件反例」在库内同时存在的标准形态。 -/
theorem dSep_split_conditional_and_cex (G : DAG V) (X Y Z : Finset V)
    (hdsep : G.dSep X Y Z) (hcover : X ∪ Y ∪ Z = Finset.univ) :
    FateV2.Predict.View19.Split (FateV2.Predict.FactorizesToHyper.readSetOf G) X Y Z
      ∧ ¬ (∀ (G : DAG (Fin 3)) (X Y Z : Finset (Fin 3)),
            G.dSep X Y Z →
              FateV2.Predict.View19.Split
                (FateV2.Predict.FactorizesToHyper.readSetOf G) X Y Z) :=
  ⟨split_of_dSep G X Y Z hdsep hcover, dSep_not_implies_split_fin3⟩

/-- ⭐⭐ **`Z = ∅` 的特化，及其在具体反例上的失败**。

1. `G.dSep X Y ∅` 且 `X ∪ Y = Finset.univ` ⟹ `Split (readSetOf G) X Y ∅`；
2. 在 `colliderDAG`（`0 → 1 ← 2` 的对撞子图）上，
   `dSep {0} {1} ∅` **成立**但 `Split` **不成立**。

**第二条是本文件最有价值的反例**：它把「`Z = ∅` 时覆盖条件仍不可省」
钉在一个具体的三元图上。下游若要说明「d-sep 不够，还需要覆盖」，
可以直接引用这个例子，而不必自己构造。 -/
theorem emptyZ_split_and_collider_cex (G : DAG V) (X Y : Finset V)
    (hdsep : G.dSep X Y ∅) (hcover : X ∪ Y = Finset.univ) :
    FateV2.Predict.View19.Split (FateV2.Predict.FactorizesToHyper.readSetOf G) X Y ∅
      ∧ (¬ FateV2.Predict.View19.Split
            (FateV2.Predict.FactorizesToHyper.readSetOf colliderDAG)
            {0} {1} (∅ : Finset (Fin 3))) :=
  ⟨split_of_dSep_emptyZ G X Y hdsep hcover, colliderDAG_not_split⟩

/-- ⭐⭐ **因子化 + d-sep ⟹ 条件独立（`Z = ∅` 形态）**。

若 `p` 沿 `G` 因子化、`G.dSep X Y ∅`、且 `X ∪ Y = Finset.univ`，
则 `p` 在 `X ⟂ Y | ∅` 下条件独立。

**这条是 `SplitFromDAG` 与 `FactorizesToHyper` 两个模块的接口**：
它把「d-分离」直接送到「条件独立」，中间经过 `Split` 这一桥。
前两个定理给出 `Split`，本定理消费它得到 `CondIndep` ——
完整链条：`dSep + factorizes + cover ⟹ CondIndep`。 -/
theorem condIndep_of_dSep_and_factorizes
    (p : FateV2.Predict.FactorMarkov.Joint V α) (G : DAG V)
    (hfac : FateV2.Predict.FactorMarkov.Factorizes p G) {X Y : Finset V}
    (hdsep : G.dSep X Y ∅) (hcover : X ∪ Y = Finset.univ) :
    FateV2.Predict.FactorMarkov.CondIndep p X Y ∅ :=
  condIndep_of_factorizes_dSep p G hfac hdsep hcover

end SplitFromDAGCapstone

end FateV2.Integration