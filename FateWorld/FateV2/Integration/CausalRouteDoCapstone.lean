import FateWorld.FateV2.Predict.CausalRouteDo

/-!
# Integration · Predict · doLaw 在干预下的稳定性

## 本文件做什么

`Predict/CausalRouteDo.lean` 有 **10 条真实定理**、被 **5 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中六条，围绕「`doLaw` 在干预下不变」这一主题：

| 定理 | 内容 |
|---|---|
| `doLaw_eq_push` | `doLaw M x` 是推前 |
| `doLaw_eq_L2_do` | `doLaw M x = M.L2_do x`（两个定义同源） |
| `doLaw_pU_preserved` | 干预后噪声分布不变 |
| `doLaw_stable_under_do` | `doLaw (doX M x) x' = doLaw M x'` |
| `doLaw_comp` | 两次干预等价于后一次 |
| `L3_determines_doLaw` | `L3_cf` 决定 `doLaw` |

## 组合的实质

**「稳定」的三层递进**：

1. **`doLaw_pU_preserved`**：干预**不动噪声分布** `pU` ——
   这是最底层的事实（`do` 只改结构方程 `sg`，不改 `pU`）。
2. **`doLaw_stable_under_do`**：在 1 的基础上，
   对已干预的模型**再干预**，得到的 `doLaw` 与直接干预完全相同。
3. **`doLaw_comp`**：两次干预的复合等价于**最后一次** ——
   这是 2 的迭代形式。

**三条缺一不可**：1 是 2 的技术来源（推前公式里 `pU` 不变，
只有 `(sg u).2` 这一支被替换）；2 是 3 的单步形式。
只看 3 不知道**为什么**成立；只看 1 不知道 `doLaw` 是否真稳定。

**`doLaw_eq_push` 与 `doLaw_eq_L2_do` 是「同一对象的两种表达」**：
前者是推前（`pU` 沿 `u ↦ (sg u).2 x`），后者是 `L2_do` 的定义式。
两者都是 `rfl`，但下游在不同语境需要不同形式 ——
做测度论用推前，做语义层用 `L2_do`。

**`L3_determines_doLaw` 是最强的一条**：它说明 `doLaw` **完全由**
`L3_cf` 决定 —— 即干预律是「反事实分布」的函数。
这与「`doLaw` 由 `pU` 与 `sg` 决定」是**不同**的陈述：
前者说的是**信息论意义**上 `doLaw` 不超出 `L3` 的信息量。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CausalRouteDoCapstone

open FateV2.Predict
open FateV2.Modeling
open FateV2.Predict.CausalRouteDo
open PearlHierarchy

/-- ⭐⭐ **`doLaw` 的两种等价表达，与噪声分布的保持**。

1. `doLaw M x = push M.pU (fun u => (M.sg u).2 x)`（推前形式，**测度论**接口）；
2. `doLaw M x = M.L2_do x`（`L2_do` 形式，**语义层**接口）；
3. `(doX M x).pU = M.pU`（干预**不动**噪声分布）。

**为什么三者必须并置**：
  第 1、2 条是同一对象的两种形式（都是 `rfl`），
  但下游做测度论证要用推前、做语义推导要用 `L2_do`。
  第 3 条则是第 1 条的**技术前提** —— 推前公式里之所以
  可以直接沿用 `M.pU`，正是因为干预不改变它。
  分开引用时这层依赖是隐形的。 -/
theorem doLaw_two_forms_and_pU_preserved {X Y : Type} [Fintype X] [DecidableEq Y]
    (M : SCM X Y) (x : X) :
    (FateV2.Modeling.SCMSemantics.doLaw M x
        = push M.pU (fun u => (M.sg u).2 x))
      ∧ (FateV2.Modeling.SCMSemantics.doLaw M x = M.L2_do x)
      ∧ ((DoCalculus.doX M x).pU = M.pU) :=
  ⟨doLaw_eq_push M x, doLaw_eq_L2_do M x, doLaw_pU_preserved M x⟩

/-- ⭐⭐⭐ **`doLaw` 在干预下稳定的两个层级**。

1. **单步**：`doLaw (doX M x) x' = doLaw M x'`
   （对已干预模型再干预，等同于直接干预）；
2. **复合**：`doLaw (doX (doX M x) x') x'' = doLaw M x''`
   （两次干预等价于最后一次）。

**为什么必须并置**：
  第 2 条是第 1 条的**迭代形式**，源文件里它正是
  「先 `rw [doLaw_stable_under_do]` 再 `rw [doLaw_stable_under_do]`」得到的。
  只引复合形式 ⟹ 不知道**为什么**成立（以为是整体性质）；
  只引单步形式 ⟹ 不知道它**能迭代**（以为只对一次干预有效）。

  并置后「干预是幂等半群作用」这一语义在 `doLaw` 层显式成立 ——
  这正是 `DoCalculus.do_idempotent` / `do_comp` 在**分布层**的对应。
  单看 `do` 的代数律（已在 PredictBatch1 接入）只是**结构层**的陈述，
  加上本定理才是**概率语义**上的陈述。 -/
theorem doLaw_stable_single_and_composite {X Y : Type} [Fintype X] [DecidableEq Y]
    (M : SCM X Y) (x x' x'' : X) :
    (FateV2.Modeling.SCMSemantics.doLaw (DoCalculus.doX M x) x'
        = FateV2.Modeling.SCMSemantics.doLaw M x')
      ∧ (FateV2.Modeling.SCMSemantics.doLaw
            (DoCalculus.doX (DoCalculus.doX M x) x') x''
          = FateV2.Modeling.SCMSemantics.doLaw M x'') :=
  ⟨doLaw_stable_under_do M x x', doLaw_comp M x x' x''⟩

/-- ⭐⭐⭐ **`L3_cf` 决定干预律 —— 信息论意义的依赖**。

若两个 SCM 的 `L3_cf`（反事实分布）相同，则它们的 `doLaw` 处处相同。

**为什么这条与前面几条**不同**：
  前面几条说「`doLaw` 由 `pU` 与 `sg` 决定」（**构造性**来源）；
  本定理说「`doLaw` 由 `L3_cf` 决定」（**信息论**来源）。

  后者是更强的陈述：它意味着**干预律不超出反事实分布的信息量** ——
  即 `L2` 层（干预）被 `L3` 层（反事实）**完全覆盖**。
  这正是 Pearl 层级结构在库内的一条具体落点。

  ⚠ 注意前提 `h : M.L3_cf = N.L3_cf` 是**函数相等**，
  不是逐点相等 —— 这条比看起来更强，因为 `L3_cf` 是`X × (X → Y) → ℝ` 的联合。 -/
theorem L3_determines_interventional_law {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq (X → Y)]
    (M N : SCM X Y) (h : M.L3_cf = N.L3_cf) :
    FateV2.Modeling.SCMSemantics.doLaw M = FateV2.Modeling.SCMSemantics.doLaw N :=
  L3_determines_doLaw M N h

end CausalRouteDoCapstone

end FateV2.Integration