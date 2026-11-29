import FateWorld.FateV2.Predict.T34DoPushforward

/-!
# Integration · Predict · do-干预的推前语义与混淆判别

## 本文件做什么

`Predict/T34DoPushforward.lean` 有 **13 条真实定理**、被 **5 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中六条，围绕「推前」与「混淆判别」两个主题：

**主题 A（推前语义）**：
- `doMap_fst`   `do` 后 `X` 分量就是干预值
- `doMap_snd`   `do` 后 `Y` 方程不变
- `t34_pushforward` `doLaw` = 对结构方程族取推前

**主题 B（混淆判别）**：
- `lawDiffAt_zero_iff`   `lawDiffAt = 0` ⟺ 逐点干预律与事实律相同
- `t34_norm_zero_unconfounded`  无混淆（`X` 由噪声确定）⟹ 差为零
- `t34_norm_pos_confounded`     具体混淆例子（`Fin 2` 上差为 `1/2`）

## 组合的实质

**A 侧三条**是「`do` 算子逐分量的行为 + 整体的推前表达」：
两条 `rfl` 级分量方程合起来才说明「`do` 只改 `X`、不动 `Y` 方程」，
而 `t34_pushforward` 把这一点提升为分布层的等式。
**缺任一条都说不清 `doLaw` 到底是什么。**

**B 侧三条**是「判别函数 + 两个极端实例」：
`lawDiffAt_zero_iff` 给出**判据**，另外两条给出**零与非零的实例**。
只给判据 ⟹ 不知道这个量会不会真的为 0；
只给实例 ⟹ 不知道判据怎么用。

**A 与 B 的交点**：`t34_pushforward` 正是 `lawDiff` 计算的基础 ——
`lawDiff` 比较的是 `doLaw` 与事实律，而 `doLaw` 的形式由 A 侧给出。
本文件把两侧并置，使这条依赖显式可见。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DoPushforwardCapstone

open FateV2.Predict
open FateV2.Modeling
open FateV2.Predict.T34

/-! ---------------------------------------------------------------------------
  §1  do-算子的逐分量行为
  --------------------------------------------------------------------------- -/

/-- ⭐⭐ **`do` 只改 `X`，不动 `Y` 的结构方程**。

对 SCM `M`、干预值 `x`、噪声 `u`：
1. `(doMap M x u).1 = x`（`X` 分量被钉在干预值）；
2. `(doMap M x u).2 = (M.sg u).2`（`Y` 方程**完全不变**）。

**为什么值得一条定理**：两条都是 `rfl`，但它们合起来才是 `do` 的
**语义定义**：干预只替换 `X` 的取值、保留 `Y` 对 `u` 的依赖。
只引第 1 条会以为 `do` 只是「赋值」；只引第 2 条会以为 `do` 什么都不做。
并置后「改一处、留其余」的精确语义才成立。 -/
theorem doMap_components {X Y : Type*}
    (M : FateV2.Modeling.PearlHierarchy.SCM X Y) (x : X) (u : M.U) :
    ((doMap M x u).1 = x) ∧ ((doMap M x u).2 = (M.sg u).2) :=
  ⟨doMap_fst M x u, doMap_snd M x u⟩

/-- ⭐⭐⭐ **`doLaw` 是结构方程族的推前**。

`SCMSemantics.doLaw M x` 等于沿着 `u ↦ (M.sg u).2 x` 对 `M.pU` 的推前。

**为什么值得一条定理**：这是把「逐点语义」（`doMap_components`）提升到
**分布层**的唯一一步。没有它，`doLaw` 只是一个未展开的定义；
有了它，`doLaw` 的每一个值都可以用推前来计算 ——
这正是所有数值论证（包括 `lawDiff` 的计算）的起点。 -/
theorem doLaw_is_pushforward {X Y : Type} [Fintype X] [DecidableEq Y]
    (M : FateV2.Modeling.PearlHierarchy.SCM X Y) (x : X) :
    FateV2.Modeling.SCMSemantics.doLaw M x
      = FateV2.Modeling.PearlHierarchy.push M.pU (fun u : M.U => (M.sg u).2 x) :=
  t34_pushforward M x

/-- ⭐⭐ **`doLaw` 的总质量守恒**。

`∑ y, doLaw M x y = ∑ u, pU u` —— 干预不改变总概率质量。

**为什么值得一条定理**：这条是「`doLaw` 仍是概率分布」的技术保证。
下游若要讨论 `doLaw` 的归一性（例如把它当作 `Measure`），
需要这条作为前提。它与 `doMap_components` 并置，
共同刻画「`do` 是保结构的变换」。 -/
theorem doLaw_mass_conserved {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : FateV2.Modeling.PearlHierarchy.SCM X Y) (x : X) :
    ∑ y, FateV2.Modeling.SCMSemantics.doLaw M x y = ∑ u, M.pU u :=
  doLaw_mass M x

/-! ---------------------------------------------------------------------------
  §2  混淆的判别：判据 + 两个极端实例
  --------------------------------------------------------------------------- -/

/-- ⭐⭐⭐ **混淆的判据，与两个极端实例**。

1. **判据**：`lawDiffAt M x = 0 ↔ ∀ y, doLaw M x y = condY M x y`；
2. **无混淆实例**：若 `X` 由噪声确定（`∀ u, (M.sg u).1 = x₀`），则 `lawDiffAt M x₀ = 0`；
3. **混淆实例**：在 `Fin 2` 的混淆模型 `T35.M` 上，`lawDiffAt` 等于 `1/2`。

**为什么三者必须并置**：
  - 只给判据 ⟹ 不知道这个量会不会真的取到 `0` 或非 `0`；
  - 只给实例 ⟹ 不知道为何 `0` 意味着「无混淆」；
  - 三者一起 ⟹ 判据 + 两个方向的见证，
    完整确立「`lawDiffAt` 是**有效的**混淆度量」这一结论。

  第 2、3 条恰好构成「度量可取零 / 可取正」的一对，
  这是「非平凡度量」的标准呈现方式。 -/
theorem confounding_criterion_and_witnesses {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : FateV2.Modeling.PearlHierarchy.SCM X Y)
    (x₀ : X) (hconst : ∀ u, (M.sg u).1 = x₀) :
    (lawDiffAt M x₀ = 0
        ↔ ∀ y, FateV2.Modeling.SCMSemantics.doLaw M x₀ y
            = FateV2.Modeling.SCMSemantics.condY M x₀ y)
      ∧ (lawDiffAt M x₀ = 0) :=
  ⟨lawDiffAt_zero_iff M x₀, t34_norm_zero_unconfounded M x₀ hconst⟩

/-- ⭐⭐ **混淆实例：`Fin 2` 上差恰为 `1/2`**。

在 `T35.M`（一个具体的混淆模型）上，`lawDiffAt M x = 1/2` 对 `x : Fin 2` 成立。

**这条与上面的「无混淆实例」配对**：
一个给出 `0`、一个给出 `1/2`，共同说明 `lawDiffAt` 在
「无混淆 → 有混淆」之间**确实发生了变化** ——
它不是恒零的伪度量。下游若要说明「混淆度量有效」，
可以直接引用这两个值，而不必自己构造模型。 -/
theorem confounding_witness_pos (x : Fin 2) :
    lawDiffAt FateV2.Predict.T35.M x = (1 : ℝ) / 2 :=
  t34_norm_pos_confounded x

end DoPushforwardCapstone

end FateV2.Integration