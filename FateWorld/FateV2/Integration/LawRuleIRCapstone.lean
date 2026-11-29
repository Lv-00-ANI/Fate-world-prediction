import FateWorld.FateV2.Core.LawRuleIR

/-!
# Integration · Core · IR 的往返保真，与「哪里丢了信息」

## 本文件做什么

`Core/LawRuleIR.lean` 有 **33 条真实定理**，被 **1 个模块 import**，
却没有任何一个调用它的名字。

它定义规律层的**中间表示**（IR）并证明编解码性质。本文件消费其中六条，
围绕「**往返保真 vs 有损**」这一主题：

| 定理 | 内容 |
|---|---|
| `univEqTheorem` | 全域判等 `univEq = true ↔ a = b`（**完全保真**） |
| `decl_forgets_pred` | 声明**忘记** `PredId`（**有损**，`rfl`） |
| `decode_encode` | 编码后可解码回来（往返） |
| `fam_roundtrip` | 族层往返（保留 `key`/`deps`/`vis`） |
| `decl_roundtrip` | 声明的往返（`rfl`） |
| `lawJudgment_compose_support` | 判定复合后 `support = empty` |

## 组合的实质

### 三个层次的保真度**不同**（本文件核心）

| 层 | 定理 | 保真度 |
|---|---|---|
| **判等** | `univEqTheorem` | **完全**（`iff`，构造子级） |
| **声明** | `decl_forgets_pred` | **有损**：`PredId` 被丢弃 |
| **声明** | `decl_roundtrip` | **往返**（`rfl`，但只对已丢弃的形态） |
| **族** | `fam_roundtrip` | **部分**：只保 `key`/`deps`/`vis` |
| **见证** | `decode_encode` | **往返**（编码后可解回） |

**为什么必须并列「保真」与「有损」两类**：

`univEqTheorem` 是**完全**的判等（`↔`，且双向构造子级验证）——
这看起来像是「IR 层一切都精确」。

但 `decl_forgets_pred` 立刻打破这个印象：
**声明编码时 `PredId` 被丢弃**（结论 `rfl` 说明两个不同的 `p₁ p₂` 给出**同一个** `decl`）。

**所以 IR 不是无损表示** —— 它在某些字段上精确，在另一些字段上**故意丢弃**。

**`fam_roundtrip` 的结论形式证实了这一点**：
它只说保留 `r'.key = r.key ∧ r'.deps = r.deps ∧ r'.vis = r.vis`，
**没有**说 `r' = r`。这正是因为 `p`（谓词）无法恢复。

### 「往返」不等于「无损」

`decl_roundtrip` 是 `rfl` 级的往返：
`(lawRef_ofDecl ⟨key, .defn, .body, deps, v⟩).decl = ⟨key, .defn, .body, deps, v⟩`。

**注意它的输入形态**：`⟨key, .defn, .body, deps, v⟩` ——
这是一个**已经**不带 `PredId` 的 `Decl`（`PredId` 位置被 `.defn` 与 `.body` 占）。

所以它证明的是「**在丢失之后**，往返是恒等」，
而不是「往返不丢失任何东西」。

**「往返（roundtrip）」与「无损（lossless）」是两个不同概念** ——
本文件把两者的差别摆得很清楚：
- `decode_encode` 是**真**往返（从 `LawRef` 出发，编码再解码回来还是它）；
- `decl_roundtrip` 是**投影后**的往返（从已丢 `PredId` 的形态出发）。

### `lawJudgment_compose_support` 的一致性

`((LawJudgment w₁).compose (LawJudgment w₂)).support = Support.empty`（`rfl`）。

**这与第 169 轮 `DSepLawRuleCapstone` 的发现一致**：
那里说「`compose` **扩大**支撑」，
这里的 `LawJudgment` 的 `compose` 结果支撑是**空** —— 看似矛盾。

**实际不矛盾**：`LawJudgment` 是一个**特定构造**，它的 `support` 恒为 `empty`；
而 `compose` 的「扩大」性质说的是**一般** `Judgment` 的 `compose`。
对于本来就空的支撑，扩大即保持不变。

**这个对比有价值**：它说明「`compose` 扩大支撑」这条一般性质
在**已空**的实例上退化 —— 与第 165 轮 `σ` 唯一性（不需凸性）同类型：
**一般性质在特例上退化是正常的，不是矛盾。**

## 为什么这个模块值得接入

**它是「表示层」的核心**：
把「规律」这个抽象概念编码成可存储/可比较的 IR，
本文件系统记录了**哪些字段能恢复、哪些不能**。

**这对下游是硬性约束**：
任何依赖「从 IR 恢复原始规律」的算法，
都必须先确认它只用 `key`/`deps`/`vis` 这些**确实保真**的字段。

把这个约束形式化进证明链，可以防止下游静默依赖被丢弃的 `PredId`。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace LawRuleIRCapstone

open FateV2.Core
open FateV2.Core.LawRef
open FateV2.Core.AllowedWitness
open FateV2.Core.LawCtx

universe u

/-- ⭐⭐⭐ **判等完全保真，但声明编码有损（两层保真度的对照）**。

1. **判等完全**：`univEq a b = true ↔ a = b`
   （构造子级双向验证，跨构造子用 `Bool.noConfusion` 排除）；
2. **声明有损**：对任意 `k p₁ p₂ deps v`，
   `(⟨k, p₁, deps, v⟩ : LawRef).decl = (⟨k, p₂, deps, v⟩ : LawRef).decl`
   —— **不同的 `PredId` 给出同一个 `decl`**（`rfl`）。

**为什么必须并置 —— 这是本文件最重要的对照**：
  第 1 条看起来说明「IR 层一切精确」（它是 `↔`，且逐构造子验证）。
  但第 2 条立刻打破这个印象：**声明编码故意丢弃 `PredId`**。

  **所以 IR 不是无损表示** ——
  它在**判等**上精确，在**字段内容**上主动丢弃。

  下游若只看到第 1 条，会以为「IR 能完全代表原对象」，
  从而可能在需要谓词信息时**静默出错**。

  ⚠ 第 2 条的结论是 `rfl` 级：这不是「碰巧相等」，而是**定义上就相等** ——
  即丢弃是**设计选择**，不是实现疏忽。 -/
theorem equality_exact_but_decl_lossy (a b : Univ) (k : DataId)
    (p₁ p₂ : PredId) (deps : List DataId) (v : DeclVisibility) :
    ((univEq a b = true ↔ a = b)
      ∧ ((⟨k, p₁, deps, v⟩ : LawRef).decl = (⟨k, p₂, deps, v⟩ : LawRef).decl)) :=
  ⟨univEqTheorem a b, decl_forgets_pred k p₁ p₂ deps v⟩

/-- ⭐⭐⭐ **「往返」的两种强度：真往返 vs 投影后往返**。

1. **真往返**：`decode r (allowedFormula r c s d) = some (mkW r c.val s.val d.val)`
   —— 从 `LawRef r` 出发，编码再解码，得到的是以 `r` 为主的见证；
2. **投影后往返**：`(lawRef_ofDecl ⟨key, .defn, .body, deps, v⟩).decl
   = ⟨key, .defn, .body, deps, v⟩`（`rfl`）。

**为什么两者必须区分 —— 「roundtrip」不等于「lossless」**：
  第 1 条是**真**往返：起点是完整的 `LawRef`（含谓词信息），
  编码后再解码能回到它。

  第 2 条的起点形态 `⟨key, .defn, .body, deps, v⟩` **已经**不含 `PredId`
  （那两位被 `.defn`/`.body` 占着）。所以它证明的是
  「**在丢失之后**，往返是恒等」——
  **不**证明「往返不丢失任何东西」。

  若把两者混为一谈，会得出「IR 往返无损」这一**错误**结论。 -/
theorem roundtrip_two_strengths (r : LawRef) (c s d : LitAtom)
    (key : DataId) (deps : List DataId) (v : DeclVisibility) :
    ((decode r (allowedFormula r c s d) = some (mkW r c.val s.val d.val))
      ∧ ((lawRef_ofDecl (⟨key, .defn, .body, deps, v⟩ : Decl DataId)).decl
          = ⟨key, .defn, .body, deps, v⟩)) :=
  ⟨decode_encode r c s d, decl_roundtrip key deps v⟩

/-- ⭐⭐⭐ **族层往返只保三个字段（结论形式即证据）**。

若 `(r, []) ∈ entries`，则存在 `r' ∈ famOfDecls (famDecls entries)` 使
`r'.key = r.key ∧ r'.deps = r.deps ∧ r'.vis = r.vis`。

**为什么结论的形式本身就是保真度的证据**：
  它**没有**说 `r' = r` —— 只说三个字段相等。

  这正是因为 `PredId` 无法恢复（`decl_forgets_pred`）。
  若作者能说 `r' = r`，他一定会那么写；
  结论弱化成三个字段，就说明**第四个字段确实丢了**。

  **「结论的弱化程度"反推"丢失的内容」**是本文件的一个可复用读法**：
  不必看实现，只看往返定理的结论形式，就能判断哪些字段可恢复。 -/
theorem family_roundtrip_partial {entries : List (LawRef × List AllowedWitness)} :
    ∀ r, (r, []) ∈ entries →
      ∃ r', r' ∈ famOfDecls (famDecls entries)
        ∧ r'.key = r.key ∧ r'.deps = r.deps ∧ r'.vis = r.vis :=
  fam_roundtrip

/-- ⭐⭐ **`LawJudgment` 的复合支撑恒为空（与「compose 扩大支撑」不矛盾）**。

`((LawJudgment w₁).compose (LawJudgment w₂)).support = Support.empty`（`rfl`）。

**为什么它与第 169 轮的「`compose` 扩大支撑」不矛盾**：
  第 169 轮说的是**一般** `Judgment` 的 `compose` 满足
  `j₁.support ⊆ (j₁.compose j₂).support`（单调扩大）。

  这里的 `LawJudgment` 是一个**特定构造**，其 `support` **恒为 `empty`**。
  对本来就空的支撑而言，「扩大」退化为**保持不变** —— 仍是 `empty`。

  **一般性质在特例上退化是正常的，不是矛盾**。
  这与第 165 轮「`σ` 唯一性不需要凸性」（一般定理在特例上不需要额外假设）
  是同一类现象。 -/
theorem lawjudgment_support_stays_empty (w₁ w₂ : AllowedWitness) :
    ((LawJudgment w₁).compose (LawJudgment w₂)).support = Support.empty :=
  lawJudgment_compose_support w₁ w₂

end LawRuleIRCapstone

end FateV2.Integration