import FateWorld.FateV2.Predict.DSepMarkov
import FateWorld.FateV2.Core.Quote

/-!
# Integration · Predict/Core · 隔离顶点的 d-分离，与编码的往返保真

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.DSepMarkov` | 7 | 隔离顶点与 d-分离、active walk 的局部判定 |
| `Core.Quote` | 5 | 引号编码的往返保真与等价判据 |

## 消费的定理

`Predict.DSepMarkov`（namespace `FateV2.Predict.Stage2.DSepMarkov`）：
- `dSep_of_isolated`  隔离顶点 ⟹ `dSep {x} Y Z`
- `isActiveWalk_pair`  一条单边就是 active walk（`[a,b]`）
- `head_adj_of_reachable`  可达顶点必有出边

`Core.Quote`（namespace `FateV2.Core`）：
- `decode_encode_core`  `hyp`/`concl` 编码后可解码回来
- `encode_core_iff`  编码相等 **⟺** `hyp`/`concl` 相等
- `encode_eq_imp_core`  编码相等的**单向**推论

## 组合的实质

### 主题 A：图的局部结构与 d-分离

`dSep_of_isolated` 是一个**直接**判断 d-分离的充分条件：
若 `x` 是隔离顶点（无边），且 `x ∉ Y`、`x ∉ Z`、`Y` 与 `Z` 不交，
则 `{x}` 与 `Y` 在 `Z` 下 d-分离。

**为什么这条有用**：
  一般的 d-分离判定需要检查**所有 walk**（第 160 轮
  `dsep_reduced_to_walks` 正是把它化成全称断言）。
  但若顶点**隔离**，检查可省略 —— 立即成立。

  **这是「结构性简化判定」的例子**：
  图结构（隔离）使一个全局条件退化为局部检查。

`isActiveWalk_pair` 给出最基础的正例：一条边 `(a,b)` 就是 2-长 active walk。
**它是 `head_adj_of_reachable` 的技术前提**（后者需要 walk 长度 ≥ 2）。

`head_adj_of_reachable` 是**反向**的结构性结论：
若 `w ∈ bbReachableVertices Z X`，则 `X` 中某个顶点**必有出边**。
即：**可达性蕴含边的存在性**（不是任意图都能有非平凡可达）。

### 主题 B：编码的往返保真

`decode_encode_core` 说：`quoteFormula` 编出的参数表，`decodeArgs` 能解码回
一个 `Judgment` 且 `hyp`/`concl` **保持不变**。

⚠ 注意结论里**没有**要求 `Support` 与 `Status` 相同 ——
解码得到的 `k` 是 `⟨j.hyp, j.concl, Support.empty, Status.proven⟩`，
即 `Support` 被置为**空**、`Status` 被置为 **proven**。

**这是一个重要的**不**保真之处**，源文件在「尾项」里明确登记了。

`encode_core_iff` 给出**等价判据**：
`quoteJudgment j₁ = quoteJudgment j₂ ↔ (hyp 相等 ∧ concl 相等)`。

**为什么这是「编码是单射（核心部分）」的精确形式**：
  它说明编码**不丢失** `hyp`/`concl` —— 两个判定在这些字段上不同，
  编码就不同。

  但它**不**声称整体单射（因为 `Support`/`Status` 被丢弃）。

**`encode_eq_imp_core` 是单向版**，供直接使用。

### 两个模块的共同点

**都在处理「什么信息被保留、什么被丢弃」**：

| 模块 | 保留 | 丢弃 |
|---|---|---|
| `DSepMarkov` | 可达性的**结构**（必有出边） | 具体路径（只断言存在） |
| `Quote` | `hyp`/`concl` | `Support`/`Status` |

**这是「部分保真」的两种形态**：
- 图模块：保留**存在性**，丢弃**见证**；
- 编码模块：保留**部分字段**，丢弃**其余字段**。

两者都**诚实地界定了保真的范围**，而不是声称完全保真。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DSepQuoteCapstone

/-! ---------------------------------------------------------------------------
  §1  隔离顶点：d-分离的结构性简化
  --------------------------------------------------------------------------- -/

namespace DSepNS

open FateV2.Modeling
open Finset
open FateV2.Modeling.Graph
open FateV2.Predict.Stage2.DSepMarkov

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- ⭐⭐⭐ **隔离顶点 ⟹ d-分离（结构性简化判定）**。

若 `x` 隔离（`IsIsolated G x`）、`x ∉ Y`、`x ∉ Z`、`Y ⊥ Z`，
则 `G.dSep {x} Y Z`。

**为什么这是「结构性简化」而非「特例」**：
  一般的 d-分离判定要检查**所有 walk**（第 160 轮已接入的
  `dsep_reduced_to_walks` 把它化成全称断言）。
  但若顶点**隔离**，就没有任何 walk 能离开它 ——
  于是判定退化为**只检查集合关系**（`x ∉ Y`、`x ∉ Z`、`Y ⊥ Z`）。

  **这是图结构把全局条件化为局部检查的典型**：
  下游若能证明某顶点隔离，就不必再做 walk 枚举。

  ⚠ 三个前提都不可省：`x ∉ Y` 与 `x ∉ Z` 保证集合不交，
  `Y ⊥ Z` 保证 `Y` 与 `Z` 本身不交。 -/
theorem isolated_gives_dsep (G : DAG V) (x : V) (Y Z : Finset V)
    (h : IsIsolated G x) (hxY : x ∉ Y) (hxZ : x ∉ Z) (hYZ : Disjoint Y Z) :
    G.dSep {x} Y Z :=
  dSep_of_isolated G x Y Z h hxY hxZ hYZ

/-- ⭐⭐⭐ **可达性的结构后果：必有出边**。

若 `w ∈ G.bbReachableVertices Z X`，则存在 `x ∈ X` 与 `u : V`
使 `G.UAdj x u`（即 `X` 中某顶点有出边）。

**为什么这是「部分保真」的典型**：
  它保留的是**存在性**（"有某个顶点有出边"），
  **丢弃**的是**见证**（哪条路径、哪个具体顶点）。

  这个弱化不是缺陷：下游若只需要「可达蕴含非平凡结构」，
  存在性就够了；若需要具体路径，则要去查 `bbReachableVertices_iff_activeWalk`
  （本定理证明的第一步就用了它）。

  **「存在性 + 不提供见证」是有意的抽象层次选择**。 -/
theorem reachable_implies_edge (G : DAG V) {X Z : Finset V} {w : V}
    (hw : w ∈ G.bbReachableVertices Z X) :
    ∃ x ∈ X, ∃ u : V, G.UAdj x u :=
  head_adj_of_reachable G hw

end DSepNS

/-! ---------------------------------------------------------------------------
  §2  编码的往返：什么被保留，什么被丢弃
  --------------------------------------------------------------------------- -/

namespace QuoteNS

open FateV2.Core

universe u

/-- ⭐⭐⭐ **编码往返：`hyp`/`concl` 保真，但 `Support`/`Status` 被重置**。

对任意判定 `j : Judgment L`，存在 `k : Judgment L` 使：
1. `decodeArgs [quoteFormula j.hyp, quoteFormula j.concl] = some k`（可解码）；
2. `k.hyp = j.hyp`（假设保真）；
3. `k.concl = j.concl`（结论保真）。

**⚠ 必须诚实指出：`k` 的 `Support` 与 `Status` 被重置** ——
源文件的构造是 `⟨j.hyp, j.concl, Support.empty, Status.proven⟩`，
即 `Support` 变空、`Status` 变 `proven`。

**为什么这个披露很重要**：
  表面上「可解码」听起来像**完全往返**（编解码是互逆的）。
  但实际只保留了两个字段，另两个被**丢弃并重置**。

  若不加说明，下游会以为 `k = j`，进而误用
  「解码后的 `Support` 与原来相同」这类**假的**结论。

  **这是「部分保真」的第二种形态**（与 §1 的「存在性保真」相对：
  这里是「**字段级**保真」）。 -/
theorem quote_roundtrip_partial {L : Type u} (j : Judgment L) :
    ∃ k : Judgment L,
      (decodeArgs [quoteFormula j.hyp, quoteFormula j.concl] = some k)
        ∧ (k.hyp = j.hyp) ∧ (k.concl = j.concl) :=
  decode_encode_core j

/-- ⭐⭐⭐ **编码的单射性（限于核心字段），及其单向推论**。

1. **等价判据**：`quoteJudgment j₁ = quoteJudgment j₂ ↔
   (j₁.hyp = j₂.hyp ∧ j₁.concl = j₂.concl)`；
2. **单向**：`quoteJudgment j₁ = quoteJudgment j₂ ⟹
   (j₁.hyp = j₂.hyp ∧ j₁.concl = j₂.concl)`。

**为什么这是「单射」的**精确**形式**：
  它**不**声称 `quoteJudgment` 整体单射 ——
  因为 `Support`/`Status` 不参与编码，
  两个仅在这些字段上不同的判定会**编码相同**。

  它声称的是：**在 `(hyp, concl)` 这一对上，编码是单射的**。

  **这正是上一条「部分保真」的对偶陈述**：
  保真的部分（`hyp`/`concl`）上，编码是单射；
  丢弃的部分（`Support`/`Status`）上，编码**不区分**。

  ⚠ 第 2 项是第 1 项 `.mp` 的直接应用，单列是因为下游
  常用单向形式而不想走 `iff`。 -/
theorem quote_injective_on_core {L : Type u} (j₁ j₂ : Judgment L) :
    ((quoteJudgment j₁ = quoteJudgment j₂ ↔ (j₁.hyp = j₂.hyp ∧ j₁.concl = j₂.concl)))
      ∧ ((quoteJudgment j₁ = quoteJudgment j₂) → (j₁.hyp = j₂.hyp ∧ j₁.concl = j₂.concl)) :=
  ⟨encode_core_iff j₁ j₂, fun h => encode_eq_imp_core h⟩

end QuoteNS

end DSepQuoteCapstone

end FateV2.Integration