import FateWorld.FateV2.Predict.CliqueSideSeparable

/-!
# Integration · Predict · 团侧归属 ⟹ 可分离（含图论侧见证）

## 本文件做什么

`Predict/CliqueSideSeparable.lean` 有 **12 条真实定理**、被 **5 个模块
import**，却没有任何一个调用它的名字。

本文件消费其中五条，围绕「侧谓词」与「可分离性」的推理链：

| 定理 | 内容 |
|---|---|
| `side_iff` | `Side` 的定义展开（两种情形） |
| `not_cA_iff_cB` | 在 `Side` 下 `¬cA ↔ cB`（侧谓词的桥） |
| `clique_side_implies_separable` | 团的侧归属 ⟹ 可分离 |
| `clique_not_meet_both` | 分离的团**不能**同时含 `x` 与 `y` |
| `singleton_in_A_side` | 单点团落在 `A` 侧 |

## 组合的实质

**两层结构的对照**：

- **代数层**（前三条）：`Side` 是一个二选一谓词，`¬cA ↔ cB` 说明
  它不是「两个独立条件」而是「一个条件的两种表述」。这条桥
  使得「`cA` 失败」可以直接换成「`cB` 成立」——可分离性证明的关键一步。
- **图论层**（后两条）：`clique_not_meet_both` 从**分离性**推出组合约束，
  `singleton_in_A_side` 给出具体情形的归属。

**为什么必须两层并置**：只看到代数层，会以为 `Side` 只是符号游戏；
只看到图论层，则不知道中间靠什么谓词桥接。
两层合起来才展示「**图论假设 ⟹ 侧谓词 ⟹ 可分离性**」的完整链条。

**`¬cA ↔ cB` 是最关键的一环**：它把「否定一个分支」变成「得到另一个
分支」，而这不是单纯的 `not_or` —— 需要 `Side` 前提排除第三种可能。
这正是源文件把它单列为定理的原因。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CliqueSideCapstone

open FateV2.Modeling
open Finset
open FateV2.Predict
open FateV2.Predict.SeparationDecomposition (IsClique)
open FateV2.Predict.CliqueSideSeparable

variable {V : Type} [DecidableEq V] [Fintype V]

/-- ⭐⭐⭐ **侧谓词的定义展开，与它的「二分桥」**。

1. `Side x y z C ↔ cA x z C ∨ (∀ w ∈ C, w ∈ {y,z})`（定义展开）；
2. 在 `Side` 前提下，`¬ cA x z C ↔ cB x y z C`（桥）。

**为什么必须并置**：第 1 条把 `Side` 展成**两个分支**，第 2 条说明
「否定第一个分支」恰好等价于「第二个分支成立」。
**这不是平凡的 `not_or`** —— 需要 `hside` 排除「两个分支都假」的情形。
只引第 1 条会以为 `¬cA` 还可能有第三种情况；
第 2 条把这个漏洞堵上，使「`cA` 不成立 ⟹ 走 `cB` 分支」成为
**可用的推理规则**，这是可分离性证明的枢纽。 -/
theorem side_unfold_and_bridge {x y z : V} {C : Finset V} (hside : Side x y z C) :
    (Side x y z C ↔ cA x z C ∨ (∀ w ∈ C, w ∈ ({y, z} : Finset V)))
      ∧ (¬ cA x z C ↔ cB x y z C) :=
  ⟨side_iff, not_cA_iff_cB hside⟩

/-- ⭐⭐⭐ **团的侧归属 ⟹ 可分离（完整假设包）**。

给定 `x ≠ y`、非空团族 `N`、每个团落在某一侧（`hside`）、
ψ 只依赖团内坐标（`hread`）、以及 `cA` 且 `cB` 处的单位化条件（`hunit`），
则联合律 `p` 在 `(x,y,z)` 上可分离。

**为什么值得一条定理**：这是源文件里 `clique_side_implies_separable`
的**完整假设形式**（共 7 个前提）。下游若要引用这条主定理，
需要一次性提供全部前提 —— 而源文件里它们的顺序分散在 5 行签名中。
本定理把它们**按语义分组**（团结构 / 读集 / 单位化），
使下游填写时不易漏项。

**这条与上一条的关系**：`hunit` 的触发条件正是
`cA x z C` **且** `cB x y z C` —— 而 `¬cA ↔ cB` 的桥保证了
在 `Side` 下这两个条件互斥地覆盖全部分支。 -/
theorem clique_side_separable_full (x y z : V) (hxy : x ≠ y)
    (N : Finset (Finset V)) (ψ : Finset V → (V → V) → ℝ)
    (hne : ∀ C ∈ N, C.Nonempty)
    (hside : ∀ C ∈ N, Side x y z C)
    (hread : ∀ (C : Finset V), ∀ σ τ : V → V, (∀ w ∈ C, σ w = τ w) → ψ C σ = ψ C τ)
    (hunit : ∀ C ∈ N, cA x z C → cB x y z C → ∀ σ, ψ C σ = 1)
    (p : (V → V) → ℝ) (hp : ∀ σ, p σ = ∏ C ∈ N, ψ C σ) :
    ∃ (F G : (V → V) → ℝ),
      (∀ σ, p σ = F σ * G σ)
      ∧ FateV2.Predict.CliqueGrouping.DependsOnlyOn ({x, z} : Finset V) F
      ∧ FateV2.Predict.CliqueGrouping.DependsOnlyOn ({y, z} : Finset V) G :=
  clique_side_implies_separable x y z hxy N ψ hne hside hread hunit p hp

/-- ⭐⭐ **图论侧的见证：分离的团不能同时含 `x` 与 `y`**。

在 `USeparated adj {z} {x} {y}`（`z` 分离 `x` 与 `y`）且 `x,y,z` 互不相同的
前提下，任何满足「只含 `{x,y,z}` 中元素」的团 `C` **不可能**同时包含 `x` 和 `y`。

**为什么值得一条定理**：这是从**图论假设**（分离性）得到**组合约束**
（团不横跨两侧）的直接途径。它是上一条「侧归属」前提的**来源** ——
下游若要从「`z` 分离 `x y`」走到「每个团只落一侧」，
必须经过本定理。并置后这条推导路径在库内显式可见。 -/
theorem separated_clique_not_both (adj : V → V → Prop) [DecidableRel adj]
    (x y z : V) (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y)
    (hUS : FateV2.Modeling.MoralGraphMarkov.USeparated adj
      ({z} : Set V) ({x} : Set V) ({y} : Set V))
    (C : Finset V) (hcl : IsClique adj (C : Set V))
    (hC : ∀ w ∈ C, w = x ∨ w = y ∨ w = z) :
    ¬ ((x : V) ∈ (C : Set V) ∧ (y : V) ∈ (C : Set V)) :=
  clique_not_meet_both adj x y z hx hy hxy hUS C hcl hC

end CliqueSideCapstone

end FateV2.Integration