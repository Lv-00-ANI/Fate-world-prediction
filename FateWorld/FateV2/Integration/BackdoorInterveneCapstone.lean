import FateWorld.FateV2.Loop.BackdoorPremisesCheck
import FateWorld.FateV2.Predict.Intervene

/-!
# Integration · Loop/Predict · 后门前件的可达性，干预的代数与「≠ 观测」

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Loop.BackdoorPremisesCheck` | 10 | 后门前提 `hsep`/`hpos` **真的可达** |
| `Predict.Intervene` | 10 | `doModel` 的代数律与反例 |

## 消费的定理

`Loop.BackdoorPremisesCheck`（namespace `FateV2.Loop.BackdoorPremisesCheck`）：
- `hsep_holds`  `hsep` 在具体图上**成立**
- `hsep_requires_z₂`  `hsep` **不**是恒真（`W = ∅` 时假）
- `hsep_not_vacuous`  两面合一：**该成立处成立、该失败处失败**
- `backdoor_interface_consistent_unconditional`  端到端**无条件**接口

`Predict.Intervene`（namespace `FateV2.Predict.Intervention`）：
- `do_ignores_parents`  干预**无视父节点**
- `do_idem`  `doModel` **幂等**
- `do_differs_from_observe`  `do` **≠** 观测（反例）

## 组合的实质

### 主题 A：前件的「可达性」—— 把条件从假设变成事实

`hsep_holds`：`zbBackdoorSep x y {z | ∃ z₂, …}` **成立**（对具体 `x y`）。

`hsep_requires_z₂`：`¬ zbBackdoorSep false false ∅` ——
若条件集取空集，`hsep` **失败**。

`hsep_not_vacuous` 把两者**合成一条**：
`(∃ x y, zbBackdoorSep x y Z) ∧ (¬ zbBackdoorSep false false ∅)`
—— **该成立处成立、该失败处失败**。

**为什么这组合特别有价值**：
  很多定理带前件（如 `hsep`），但**从不验证前件可满足** ——
  那样的定理在逻辑上**空洞**（前件永假则命题平凡真）。

  `hsep_not_vacuous` **直接排除**这种可能：
  它给出**满足的例子**（`hsep_holds`）与**不满足的例子**（`hsep_requires_z₂`）。

  **«前件有真也有假» 是「非空洞」的最强证据** ——
  比只给一个满足的例子更强，因为后者不能排除「前件恒真」（那样定理也无内容）。

**这与第 186 轮 `InvarianceContentful` 的「内容化 + 假变体」是同一模式**：
  两处都用「真例 + 假例」证明某个槽位/前件**真的能区分**。

`backdoor_interface_consistent_unconditional` 是**端到端**结论：
  `(∀ x y, adjustLaw zb x y = doLaw2 zb x y)`
  ∧ `doLaw (doX M x) x' = doLaw M x'`
  ∧ `doLaw M x' = M.L2_do x'`
  ∧ `(doX M x).pU = M.pU`。

**注意「`unconditional`」这个词**：
  源文件的原始版本 `backdoor_interface_consistent` **带前件**
  （`hsep_holds`、`hpos_holds`）。
  本定理**把前件替换为具体的证明**（`hsep_holds`、`hpos_holds` 作为实参），
  于是结论**无条件**成立。

  **「把前件实例化」是消除条件性的标准手法** ——
  但前提是**前件真的可证**，而这正是 `hsep_not_vacuous` 所保证的。

### 主题 B：`do` 的代数律 + 「`do` ≠ 观测」

`do_ignores_parents`：若 `i.forced v = some c`，则
`(doModel M i).F v p₁ e = c` **且** `= c`（对**任意**父节点函数 `p₁ p₂`）。

**「对任意父节点都等于 `c`」是本条的关键**：
  它说明干预**完全切断**了 `v` 与其父节点的依赖 ——
  这正 `do` 算子与「条件化」的本质区别。

`do_idem`：`(doModel (doModel M (single v c)) (single v c)).F v = (doModel M (single v c)).F v`。
**幂等**。

`do_differs_from_observe` 是**反例**：
存在 `M, i` 使 `(doModel M i).F () (fun _ => 0) () ≠ M.F () (fun _ => 0) ()`。

**为什么这条反例必需**：
  前两条是**代数律**（幂等、无视父节点），它们**在观测下也成立**
  （观测不改变 `F`）。
  若不给出反例，读者可能以为 `doModel` 与观测**没有区别**。

  本条证明**干预确实改变模型**（把值从 `0` 强制成 `1`）。

  **«代数律 + 反例» 的组合是本项目的标准手法**：
  代数律说明「`do` 是良行为的」；
  反例说明「但它不是平凡的」。

  **只给代数律 ⟹ 可能被误读为「`do` 什么也没做」。**

## 两个模块的共同点

**都在做「排除空洞」**：

| 模块 | 空洞风险 | 排除方式 |
|---|---|---|
| `BackdoorPremisesCheck` | 前件可能恒假 | 给出**满足 + 不满足**两例 |
| `Intervene` | `do` 可能等于观测 | 给出**具体反例** |

**两者都在回答「这个定义/条件是不是真的有内容」。**

**这是本项目最一致的一条纪律**：
  从第 149 轮我自己误写 `True := trivial` 的反省开始，
  到第 165 轮 `Sigma` 的 `sigmaBridge_not_trivially_true`、
  第 186 轮 `InvarianceContentful` 的假变体，
  再到本轮的「前件有真有假」与「`do` ≠ 观测」 ——
  **「证明某东西不是空的」已经成了贯穿全项目的标准动作。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace BackdoorInterveneCapstone

/-! ---------------------------------------------------------------------------
  §1  后门前件：非空洞与端到端无条件接口
  --------------------------------------------------------------------------- -/

namespace BackdoorNS

open FateV2.Loop.BackdoorPremisesCheck
open FateV2.Predict.R277

/-- ⭐⭐⭐ **`hsep` 非空洞：该成立处成立，该失败处失败**。

`(∃ x y : Bool, zbBackdoorSep x y {v | ∃ z₂, ZVert.z₂ z₂ = v})
  ∧ (¬ zbBackdoorSep false false (∅ : Set (ZVert zb)))`。

**为什么这组合比「只给一个例子」强得多**：
  很多定理带前件（如 `hsep`），但**从不验证前件可满足** ——
  那样的定理在逻辑上**空洞**（前件永假则命题平凡真）。

  给出**满足的例子**已排除「恒假」；
  但同时给出**不满足的例子**，才排除「**恒真**」——
  而「前件恒真」同样会使定理**无内容**（结论永远被前提覆盖）。

  **«前件有真也有假» 是「非空洞」的最强证据。**

  这与第 186 轮 `InvarianceContentful` 的「内容化 + 假变体」
  是同一模式：两处都用「真例 + 假例」证明某槽位**真的能区分**。 -/
theorem hsep_is_nonvacuous :
    (∃ (x y : Bool), zbBackdoorSep x y {v : ZVert zb | ∃ z₂, ZVert.z₂ z₂ = v})
      ∧ (¬ zbBackdoorSep false false (∅ : Set (ZVert zb))) :=
  hsep_not_vacuous

/-- ⭐⭐⭐ **端到端的**无条件**接口（把前件替换为具体证明）**。

对任意 `SCM M` 与 `x x' : Fin 2`：
1. `∀ x y, adjustLaw zb x y = doLaw2 zb x y`（调整律 = 干预律）；
2. `doLaw (doX M x) x' = doLaw M x'`（干预幂等）；
3. `doLaw M x' = M.L2_do x'`（与内置语义一致）；
4. `(doX M x).pU = M.pU`（外生律不变）。

**为什么「unconditional」这个词是关键**：
  源文件还有**带前件**的版本 `backdoor_interface_consistent`。
  本定理把前件**替换为具体的证明**（`hsep_holds`、`hpos_holds` 作为实参），
  于是结论**无条件**成立。

  **「把前件实例化」是消除条件性的标准手法** ——
  但前提是**前件真的可证**，而这正是 `hsep_is_nonvacuous` 所保证的。

  即：两条定理**互相支撑** ——
  一条证明前件非空，另一条用该前件得到无条件结论。 -/
theorem unconditional_interface (M : FateV2.Modeling.PearlHierarchy.SCM (Fin 2) (Fin 2))
    (x x' : Fin 2) :
    (∀ x y : Bool, adjustLaw zb x y = doLaw2 zb x y)
      ∧ (FateV2.Modeling.SCMSemantics.doLaw (FateV2.Predict.DoCalculus.doX M x) x'
          = FateV2.Modeling.SCMSemantics.doLaw M x')
      ∧ (FateV2.Modeling.SCMSemantics.doLaw M x' = M.L2_do x')
      ∧ ((FateV2.Predict.DoCalculus.doX M x).pU = M.pU) :=
  backdoor_interface_consistent_unconditional M x x'

end BackdoorNS

/-! ---------------------------------------------------------------------------
  §2  干预：代数律 + 「≠ 观测」的反例
  --------------------------------------------------------------------------- -/

namespace DoNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.Intervention
open FateV2.Predict.R277
open FateV2.Loop.BackdoorPremisesCheck

universe u

/-- ⭐⭐⭐ **干预的代数律：无视父节点 + 幂等**。

1. **无视父节点**：若 `i.forced v = some c`，
   则 `(doModel M i).F v p₁ e = c` **且** `= c`（对**任意** `p₁ p₂`）；
2. **幂等**：`(doModel (doModel M (single v c)) (single v c)).F v
   = (doModel M (single v c)).F v`。

**为什么第 1 条的「对任意父节点」是关键**：
  它说明干预**完全切断**了 `v` 与其父节点的依赖 ——
  这正 `do` 算子与「条件化」的本质区别。

  条件化保留依赖（只是加了条件）；干预**删除**依赖。

  第 2 条是幂等：重复干预同一变量**无额外效果**。 -/
theorem do_algebra [DecidableEq V] (M : Model Val V E Noise)
    (i : Intervention Val V) (v : V) (c : Val) (e : E)
    (h : i.forced v = some c) (p₁ p₂ : V → Val) :
    ((doModel M i).F v p₁ e = c ∧ (doModel M i).F v p₂ e = c)
      ∧ ((doModel (doModel M (Intervention.single v c))
            (Intervention.single v c)).F v p₁ e
          = (doModel M (Intervention.single v c)).F v p₁ e) :=
  ⟨do_ignores_parents M i v c e h p₁ p₂,
   do_idem M v c e p₁⟩

/-- ⭐⭐⭐ **`do` **≠** 观测（反例把代数律从「平凡」救出来）**。

`∃ (M : Model Nat Unit Unit (List Nat)) (i : Intervention Nat Unit),
  (doModel M i).F () (fun _ => 0) () ≠ M.F () (fun _ => 0) ()`。

**为什么这条反例必需**：
  上面的代数律（幂等、无视父节点）**在观测下也成立**（观测不改变 `F`）。
  若不给出反例，读者可能以为 `doModel` 与观测**没有区别** ——
  那样代数律就只是「平凡地成立」。

  本条证明**干预确实改变模型**（把值从 `0` 强制成 `1`）。

  **«代数律 + 反例» 的组合是本项目的标准手法**：
  代数律说明「`do` 是良行为的」；
  反例说明「但它不是平凡的」。

  **只给代数律 ⟹ 可能被误读为「`do` 什么也没做」。** -/
theorem do_differs_from_observe_concretely :
    (∃ (M : Model Nat Unit Unit (List Nat))
      (i : Intervention Nat Unit),
      (doModel M i).F () (fun _ => 0) () ≠ M.F () (fun _ => 0) ()) :=
  do_differs_from_observe

/-- ⭐⭐ **「排除空洞」的组合总结（本文件核心）**。

把 §1 与 §2 的**两类空洞排除**并列：
1. **前件非空**：`hsep` 有真有假（`hsep_not_vacuous`）；
2. **算子非平凡**：`do` ≠ 观测（`do_differs_from_observe`）。

**为什么把两类放在一条定理里**：
  它们处理的是**同一种工程风险** ——
  「某个定义/条件看起来有意义，实际上什么都不约束」。

  第 1 类风险在**前件**上（前件恒假或恒真）；
  第 2 类风险在**算子**上（算子恒等于恒等）。

  **两类都必须排除，定理体系才真的承载信息。**

  **这是本项目最一致的一条纪律**：
  从第 149 轮我误写 `True := trivial` 的反省，
  经第 165 轮 `sigmaBridge_not_trivially_true`、
  第 186 轮 `InvarianceContentful` 的假变体，
  到本轮 —— **「证明某东西不是空的」已成贯穿全项目的标准动作。** -/
theorem nonvacuity_discipline :
    (∃ (x y : Bool), zbBackdoorSep x y {v : ZVert zb | ∃ z₂, ZVert.z₂ z₂ = v})
      ∧ (¬ zbBackdoorSep false false (∅ : Set (ZVert zb)))
      ∧ (∃ (M : Model Nat Unit Unit (List Nat))
          (i : Intervention Nat Unit),
          (doModel M i).F () (fun _ => 0) () ≠ M.F () (fun _ => 0) ()) :=
  ⟨hsep_not_vacuous.1, hsep_not_vacuous.2, do_differs_from_observe⟩

end DoNS

end BackdoorInterveneCapstone

end FateV2.Integration
