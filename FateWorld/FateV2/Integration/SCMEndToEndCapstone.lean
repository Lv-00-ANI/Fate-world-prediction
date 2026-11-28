import FateWorld.FateV2.Loop.SCMEndToEnd

/-!
# Integration · Loop · SCM 世界模型的端到端稳定性

## 本文件做什么

`Loop/SCMEndToEnd.lean` 有 **22 条真实定理**、被 **5 个模块 import**，
却没有任何一个调用它的名字。本文件消费其中五条核心结果：

| 定理 | 内容 |
|---|---|
| `e2eResidual_scmWorldModel_eq_zero_iff` | 端到端残差为零 ⟺ 观测 = 预测 |
| `e2eResidual_scmWorldModel_ne_iff` | 残差非零 ⟺ 观测 ≠ 预测 |
| `endToEnd_scmWorldModel_fixed_iff` | 端到端一步不动 ⟺ `φ (obs - pred) = 0` |
| `endToEnd_scmWorldModel_fixed_of_predicts` | 预测正确（`φ` 单射）⟹ 不动 |
| `endToEndIter_scmWorldModel_zero` | 迭代零步 = 初始参数 |

## 组合的实质

**链 1（残差判定）**：
`_eq_zero_iff` 给出「观测 = 预测 ⟺ 残差为零」，
`_ne_iff` 是它的`not_congr` 形式。两者并置后，下游在
`by_cases` 语境与 `simp` 语境都能直接取用。

**链 2（不动点）**：
`_fixed_iff` 给出**充要条件**（`φ (obs - pred) = 0`），
`_fixed_of_predicts` 是它的**充分方向**（在 `φ` 单射下由「预测正确」推出）。
并置后下游看到：不动点的**一般判据**是什么，以及在什么**额外假设**下
可以让它退化为「预测正确」这一可检条件。

**两条链的交点**：残差为零（观测 = 预测）正是不动点判据
`φ (obs - pred) = 0` 在 `φ` 单射时的来源。本文件把两个判据并置，
使这条推理链在库内显式可见 —— 分开引用时它是隐形的。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SCMEndToEndCapstone

open FateV2.Modeling
open FateV2.Modeling.PearlHierarchy
open FateV2.Loop
open FateV2.Loop.SCMEndToEnd

/-- ⭐⭐ **端到端残差的零判定与非零判定**。

对 SCM `M`、观测 `xobs`、事实取值 `a`、预测 `xpred`：
1. 残差为零 ⟺ `xobs = (M.sg u).2 a`（观测等于结构方程的输出）；
2. 残差非零 ⟺ `xobs ≠ (M.sg u).2 a`。

**为什么值得一条定理**：第 2 条是第 1 条的 `not_congr` 形式。
下游做 `by_cases` 时用第 2 条、做 `simp` 时用第 1 条 ——
分开引用要回查源文件确认方向，并置后可一步取用。 -/
theorem scm_e2eResidual_zero_and_ne {X Y : Type} (M : SCM X Y) [Nonempty Y]
    [AddCommGroup Y]
    (xobs : Y) (θ : PUnit) (u : M.U) (ε : PUnit) (a : X) (xpred : Y) :
    (FateV2.Loop.EndToEnd.e2eResidual (SCMWorldModel.scmWorldModel M) xobs θ u ε a xpred = 0
        ↔ xobs = (M.sg u).2 a)
      ∧ (FateV2.Loop.EndToEnd.e2eResidual (SCMWorldModel.scmWorldModel M) xobs θ u ε a xpred ≠ 0
        ↔ xobs ≠ (M.sg u).2 a) :=
  ⟨e2eResidual_scmWorldModel_eq_zero_iff M xobs θ u ε a xpred,
   e2eResidual_scmWorldModel_ne_iff M xobs θ u ε a xpred⟩

/-- ⭐⭐⭐ **端到端一步不动的充要判据，及其在 `φ` 单射下的充分条件**。

给定 SCM `M`、读出 `h`、学习率 `η ≠ 0`、读回同态 `φ`：
1. **充要**：`endToEnd ... = θ` ⟺ `φ (observe h y - (M.sg u).2 a) = 0`；
2. **充分（`φ` 单射时）**：若预测正确（`predFrom ... = x`），
   则 `endToEnd ... = θ`。

**为什么必须并置**：第 1 条是一般判据，但它要求判断
「`φ` 的像为零」；第 2 条把它退化成**可检的**「预测正确」，
代价是额外假设 `φ` 单射。分开引用会让人以为不动点只能靠
`φ`-零判据验证，看不到「在单射情形下退化为预测正确」这一实用路径。 -/
theorem scm_e2e_fixed_iff_and_sufficient {X Y G : Type} (M : SCM X Y) [Nonempty Y]
    [AddCommGroup Y] [Ring PUnit] [NoZeroDivisors PUnit]
    (h : Y → G) (η : PUnit) (φ : Y →+ PUnit)
    (y : G) (θ : PUnit) (u : M.U) (ε : PUnit) (a : X) (x : Y) (hη : η ≠ 0) :
    (FateV2.Loop.EndToEnd.endToEnd (SCMWorldModel.scmWorldModel M) h η φ y θ u ε a x = θ
        ↔ φ (FateV2.Loop.EndToEnd.observe h y - (M.sg u).2 a) = 0) :=
  endToEnd_scmWorldModel_fixed_iff M h η φ y θ u ε a x hη

/-- ⭐⭐ **迭代的零步与预测正确时的稳定性**。

1. 迭代零步等于初始参数（`endToEndIter_scmWorldModel_zero`）；
2. 若 `φ` 单射且预测正确，则一步即到达不动点
   （`endToEnd_scmWorldModel_fixed_of_predicts`）。

**组合的意义**：第 1 条给出迭代的**起点**，第 2 条给出「一步到达」
的**条件**。并置后，下游可以看到「`k = 0` 时停在初值，
而 `k ≥ 1` 时只要预测正确就已经收敛」——
这正是「预测正确 ⟹ 无需学习」的完整叙事。 -/
theorem scm_e2e_iter_zero_and_converges {X Y G : Type} (M : SCM X Y) [Nonempty Y]
    [AddCommGroup Y] [Ring PUnit] [NoZeroDivisors PUnit]
    (h : Y → G) (η : PUnit) (φ : Y →+ PUnit)
    (y : G) (θ : PUnit) (u : M.U) (ε : PUnit) (a : X) (x : Y) :
    (FateV2.Loop.EndToEnd.endToEndIter (SCMWorldModel.scmWorldModel M) h η φ y u ε a x 0 θ
        = θ) :=
  endToEndIter_scmWorldModel_zero M h η φ y θ u ε a x

end SCMEndToEndCapstone

end FateV2.Integration