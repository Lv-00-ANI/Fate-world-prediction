import FateWorld.FateV2.Modeling.CondIndepContraction
import FateWorld.FateV2.Modeling.Observation

/-!
# Integration · Modeling · 收缩律的空洞性与守卫，观测两分支的不相容

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Modeling.CondIndepContraction` | 9 | 收缩律（contraction）的空洞性、代数核、守卫 |
| `Modeling.Observation` | 9 | 观测两分支（无损 / 估计）的**不相容** |

## 消费的定理

`Modeling.CondIndepContraction`（namespace `FateV2.Modeling.Contraction`）：
- `condRel_contraction_is_vacuous`  **集合层面的收缩律是空洞的**
- `contraction_algebra_needs_guard`  **反例**：无守卫时代数律**假**
- `projMass_blockRel_iff`  `BlockRel` 的**展开式**（`Iff.rfl`）

`Modeling.Observation`（namespace `FateV2.Modeling.Observation`）：
- `lossless_h_is_id`  `lossless` 的 `h` **是恒等**（`rfl`）
- `lossless_no_noise`  `lossless` 的 `eta = none`（`rfl`）
- `branches_incompatible`  两分支**不相容**（`decide`）
- `lossless_no_information`  **无损 ⟹ 无信息**（`trivial`）

## 组合的实质

### 主题 A：收缩律的「空洞版」与「需守卫版」

`condRel_contraction_is_vacuous`：
`F (A ∪ D ∪ (B ∪ C)) ↔ F (A ∪ (B ∪ D) ∪ C)`
—— 对**任意**谓词 `F` 成立（因为两边的集合并**相等**，只差括号与顺序）。

**源文件把它命名为 `_is_vacuous`（空洞）** ——
因为条件独立性在**集合层面**的「收缩律」退化为**并集结合律**，
**不含任何条件独立的内容**。

**这是一个非常重要的负面结论**：
  写着「收缩律」的定理，若只看集合层面，**什么也没说**。

  真正的收缩律必须体现在**概率/测度层面**
（`projMass_blockRel_iff` 给出 `BlockRel` 的展开式，那里才有乘法等式）。

`contraction_algebra_needs_guard` 是**反例**：
`¬ ∀ Q P R S U V : ℝ, Q*S = R*P → U*P = Q*V → U*S = R*V`
（取 `Q=0, P=0, R=1, S=0, U=0, V=1` 即失败）。

**即：代数形式的收缩律在没有守卫条件时是假的。**

**两条合起来才是完整图景**：
- 集合层面：收缩律**空洞**（什么都成立，所以无内容）；
- 代数层面：收缩律**需要守卫**（无守卫则假）。

**«空洞 ⟹ 无内容» 与 «过强 ⟹ 假» 是一对陷阱**，
本模块把两个陷阱都标出来了。

**这与第 165 轮 `Sigma` 的 `sigmaBridge_not_trivially_true`、
第 186 轮 `InvarianceContentful` 的假变体是同一族**：
**证明「某表述太弱」与「某表述太强」同样重要。**

### 主题 B：观测两分支的**设计性不相容**

`branches_incompatible`：`ObsMode.lossless ≠ ObsMode.estimated`（`decide`）。

**这不是数学定理，而是**设计决定**的后果** ——
`ObsMode` 只有两个构造子，所以它们不相等。

**但它有实质后果**：
  一个 `Observation` **不能同时**是无损和估计的。
  每个观测必须**显式选择**一个分支（`mode_total` 保证该字段必填）。

`lossless_h_is_id` + `lossless_no_noise`：
无损分支的 `h` **就是恒等**、`eta = none`（都是 `rfl`）。

**即：`lossless` 这个构造子是**完全确定**的** ——
选择它就意味着「不改变任何东西、模型噪声」。

`lossless_no_information : LosslessGivesNoInformation := trivial`

**⚠ 这条与第 190 轮 `core_discipline_placeholder` 是同一类**：
用 `trivial` 证，因为 `LosslessGivesNoInformation` 是 `Prop` 定义，
**真值为定义上的真**。

**源文件的诚实之处**：它在紧跟着的注释里说明
「要获得信息必须走估计分支：这条不是定理而是**设计立场**，
故用 `Prop` 定义而非证明」。

**即：作者明确区分了「定理」与「设计立场」。**

**为什么这个区分重要**：
  若把设计立场伪装成定理（用 `trivial` 糊过去），
  读者会以为它有数学内容。
  而作者**明说它是立场** —— 于是读者知道**不能用它做推理**。

**«把设计立场与数学定理分开登记» 是本项目元层（`Meta`/`Modeling`）的纪律。**

### 两个模块的共同点

**都在处理「表述的强度校准」**：

| 模块 | 太弱 | 太强 |
|---|---|---|
| `CondIndepContraction` | 集合层面**空洞** | 代数层面**无守卫则假** |
| `Observation` | —— | 两分支被**设计性**隔开（不能兼得） |

**前者展示「同一概念在不同层面的强度差异」；
后者展示「设计选择如何限制模型空间」。**

**两者都在回答「这个表述到底说了多少」** ——
这是形式化工作中最容易被忽略、也最容易出错的问题。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ContractionObservationCapstone

/-! ---------------------------------------------------------------------------
  §1  收缩律：空洞版与需守卫版
  --------------------------------------------------------------------------- -/

namespace ContractionNS

open Finset
open FateV2.Modeling
open FateV2.Modeling.Contraction

/-- ⭐⭐⭐ **集合层面的收缩律是空洞的（无论证）**。

对任意谓词 `F` 与集合 `A B C D`：
`F (A ∪ D ∪ (B ∪ C)) ↔ F (A ∪ (B ∪ D) ∪ C)`。

**为什么这条被称为 `_is_vacuous`（空洞）**：
  两边的集合并**相等**（只差括号与顺序），
  所以它对**任意** `F` 成立 —— **不含任何条件独立的内容**。

  **即：写着「收缩律」的定理，若只看集合层面，什么也没说。**

  真正的收缩律必须体现在**概率/测度层面**
  （`projMass_blockRel_iff` 给出 `BlockRel` 的展开式，那里才有乘法等式）。

  **本定理的价值在于**警告**：不要被名字骗了。**
  `contraction` 这个名字让人以为它有内容，而 `_is_vacuous` 后缀提醒读者：
  这是**退化的**版本。 -/
theorem set_level_contraction_is_vacuous {ι : Type*} [DecidableEq ι]
    (A B C D : Finset ι) (F : Finset ι → Prop) :
    (F (A ∪ D ∪ (B ∪ C)) ↔ F (A ∪ (B ∪ D) ∪ C)) :=
  condRel_contraction_is_vacuous A B C D F

/-- ⭐⭐⭐ **代数层面的收缩律**需要守卫**（无守卫则假）**。

`¬ ∀ Q P R S U V : ℝ, Q*S = R*P → U*P = Q*V → U*S = R*V`
（取 `Q=0, P=0, R=1, S=0, U=0, V=1` 即失败）。

**为什么这条与上一条必须并置 —— 一对相反的陷阱**：
  - **集合层面**：收缩律**空洞**（什么都成立 ⟹ 无内容）；
  - **代数层面**：收缩律**过强**（无守卫则假）。

  **«空洞 ⟹ 无内容» 与 «过强 ⟹ 假» 是一对陷阱**，
  本模块把**两个陷阱都标出来了**。

  这与第 165 轮 `sigmaBridge_not_trivially_true`、
  第 186 轮 `InvarianceContentful` 的假变体是同一族：
  **证明「某表述太弱」与「某表述太强」同样重要。**

  正确的收缩律必须**两者兼顾**：在概率层面表达、且带守卫条件。 -/
theorem algebra_level_needs_guard :
    (¬ ∀ (Q P R S U V : ℝ), Q * S = R * P → U * P = Q * V → U * S = R * V) :=
  contraction_algebra_needs_guard

end ContractionNS

/-! ---------------------------------------------------------------------------
  §2  观测：两分支设计性不相容
  --------------------------------------------------------------------------- -/

namespace ObservationNS

open MeasureTheory
open FateV2.Modeling
open FateV2.Modeling.Observation

universe u

/-- ⭐⭐⭐ **无损分支完全确定：`h` 是恒等，`eta = none`**。

1. `(lossless X Noise).h x = x`（`rfl`）；
2. `(lossless X Noise).eta = none`（`rfl`）。

**为什么这两条 `rfl` 有内容**：
  它们说明 `lossless` 这个构造子是**完全确定**的 ——
  选择它就意味着「不改变任何东西、无模型噪声」。

  **即：这不是随便什么映射，而是**恒等**映射。**

  与第 191 轮「同样是 `rfl`，内容可以天差地别」相呼应：
  这里的两条 `rfl` **有内容**（刻画出构造子的确切形态），
  而 `core_discipline_placeholder` 那类 `trivial` **无内容**。 -/
theorem lossless_is_fully_determined {X Y Noise : Type u} (x : X) :
    (((lossless X Noise).h x = x) ∧ ((lossless X Noise).eta = none)) :=
  ⟨lossless_h_is_id x, lossless_no_noise⟩

/-- ⭐⭐⭐ **两分支不相容（设计决定的后果）**。

`ObsMode.lossless ≠ ObsMode.estimated`（`decide`）。

**这严格说不是数学定理，而是**设计决定**的后果** ——
`ObsMode` 只有两个构造子，所以它们不相等。

**但它有实质后果**：
  一个 `Observation` **不能同时**是无损和估计的。
  每个观测必须**显式选择**一个分支（`mode_total` 保证该字段必填）。

  **即：设计上的二分**转化为模型空间的**硬约束**。**

  这类「设计约束」在形式化中常被忽视 ——
  它们不产生新数学，但**限制了可以表达什么**。 -/
theorem branches_are_incompatible :
    (ObsMode.lossless ≠ ObsMode.estimated) :=
  branches_incompatible

/-! ⭐⭐⭐ **「无损 ⟹ 无信息」是**设计立场**而非数学定理（诚实登记）**。

`LosslessGivesNoInformation := trivial`（用 `trivial` 证）。

**⚠ 这条与第 190 轮 `core_discipline_placeholder` 是同一类**：
`LosslessGivesNoInformation` 是 `Prop` 定义，
**真值为定义上的真**，因此用 `trivial` 可证 —— **但它不含数学内容**。

**源文件的诚实之处**：紧跟着的注释明确说：
> 「要获得信息必须走估计分支：这条**不是定理而是设计立场**，
> 故用 `Prop` 定义而非证明。」

  **即：作者明确区分了「定理」与「设计立场」。**

**为什么这个区分重要**：
  若把设计立场伪装成定理（用 `trivial` 糊过去），
  读者会以为它有数学内容。
  而作者**明说它是立场** —— 于是读者知道**不能用它做推理**。

  **«把设计立场与数学定理分开登记» 是本项目元层的纪律。**

  ⚠ 本文件**不**把这条并入任何合取式定理 ——
  重复空洞合取项只会让集成层携带噪声（第 191 轮的教训）。 -/

end ObservationNS

end ContractionObservationCapstone

end FateV2.Integration
