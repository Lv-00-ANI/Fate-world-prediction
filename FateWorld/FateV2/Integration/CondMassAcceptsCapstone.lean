import FateWorld.FateV2.Predict.CondMassTower
import FateWorld.FateV2.Error.AcceptsGeneral

/-!
# Integration · Predict/Error · 条件质量的塔分解，与判定的泛化层

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.CondMassTower` | 26 | 条件质量（`condMass`）的**塔分解** |
| `Error.AcceptsGeneral` | 24 | 判定（`accepts`）在**一般有序群**上的泛化 |

## 消费的定理

`Predict.CondMassTower`（namespace `FateV2.Predict.CondMassTower`）：
- `mass_union_eq_condMass_mul`  并集质量 = 条件质量 × 基底质量
- `condMass_tower_add`  **塔分解**（两因子）
- `condMass_tower_add_comm`  塔分解的**交换形式**
- `mass_const_mul`  质量的**常数提取**

`Error.AcceptsGeneral`（namespace `FateV2.Error.AcceptsGeneral`）：
- `acceptsG_nonsym_upper`  **非对称**的单侧估计（只需上界）
- `accepts_eq_acceptsG`  具体版与泛化版**逐字等价**（`Iff.rfl`）
- `accepts_general_summary`  **五项汇总**

## 组合的实质

### 主题 A：塔分解的核心结构

`condMass_tower_add`：
`condMass S (T ∪ U) = condMass S T · condMass (S ∪ T) U`。

**这个分解式的形状值得注意**：
  右端第二个因子不是 `condMass S U`，而是 `condMass (S ∪ T) U` ——
  **基集从 `S` 扩大到了 `S ∪ T`**。

  这正是「条件概率的链式法则」的精确形式：
  要算「给定 `S` 后 `T ∪ U` 的质量」，必须先「给定 `S` 后 `T`」，
  再「给定 `S ∪ T` 后 `U`」。

**`condMass_tower_add_comm` 给出交换形式**：
`condMass S (U ∪ T) = condMass S U · condMass (S ∪ U) T`。

**为什么需要两条**：
  两条只是**并的顺序**不同（`T ∪ U` vs `U ∪ T`），
  但**第二个因子的基集**相应变为 `S ∪ T` vs `S ∪ U`。
  即：交换并的顺序会**改变后续因子的基集** ——
  这是链式法则的非平凡之处。

  **若只有一条，下游在需要另一种顺序时无处可用**。

`mass_union_eq_condMass_mul` 是**基础关系**：
`mass (S ∪ T) = condMass S T · mass S`。
即条件质量是「质量之比」—— 塔分解的每一步都是这个关系的应用。

### 主题 B：泛化的**方向**：从实数到一般有序群

`accepts_eq_acceptsG` 是 `Iff.rfl`：
`accepts σ ε e ↔ acceptsG σ ε e`（在 `ℝ` 上）。

**为什么这条 `Iff.rfl` 恰恰是**重要**的**：
  它说明泛化**没有改变语义** —— 两者是**同一个**谓词，
  只是 `acceptsG` 定义在更一般的类型上。

  若它需要实质证明，就说明泛化过程中「某个细节变了」；
  而 `Iff.rfl` 表明**没有变**。

  **「泛化不改语义」是一个需要被验证而非默认的性质**，
  这里验证的方式是：定义就是同一形式。

`acceptsG_nonsym_upper` 展示泛化的**真正收益**：
在**一般 `AddCommGroup` + `LE` + `AddRightMono` + 传递性**上，
只需 `σ ≤ σ̂ + δ`（**单侧**上界）就能推出 `e ≤ σ̂ + (ε + δ)`。

**为什么「单侧」值得单列**：
  具体版（第 148 轮 `SigmaToVerdictCapstone`）用的是
  `|σ̂ - σ| ≤ δ`（**双侧**）。
  泛化版说明：**上界方向足够时，不必要求双侧** ——
  因为结论也只有一个方向。

  **「假设强度与结论强度匹配」** 是数学工程的一个原则：
  若只要上界结论，就不该要求双侧假设。

### 两个模块的共同点

**都在处理「分解」与「泛化」**：

| 模块 | 手段 | 效果 |
|---|---|---|
| `CondMassTower` | **分解**（乘积形式） | 把多步条件拆成单步 |
| `AcceptsGeneral` | **泛化**（一般类型） | 把具体版提升为抽象版 |

**两者都是「结构化」操作**：
前者把复杂概率量拆成**因子的乘积**，
后者把具体判定抽象为**类型的约束**。

**它们的共同前提是同一个原则**：
**每一步都必须是"可检验的小步"** ——
塔分解的每步是质量之比（可算），
泛化的每个实例是类型实例（可检查）。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CondMassAcceptsCapstone

/-! ---------------------------------------------------------------------------
  §1  塔分解：两个顺序，两种基集
  --------------------------------------------------------------------------- -/

namespace CondMassNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.CondMassTower

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- ⭐⭐⭐ **塔分解的两种顺序（基集随之改变）**。

1. **基础关系**：`mass (S ∪ T) p y = condMass S T p y * mass S p y`
   （条件质量 = 质量之比）；
2. **塔（顺序一）**：`condMass S (T ∪ U) = condMass S T · condMass (S ∪ T) U`；
3. **塔（顺序二）**：`condMass S (U ∪ T) = condMass S U · condMass (S ∪ U) T`。

**为什么「两种顺序」必须并列 —— 这是本模块最非平凡的一点**：
  两条塔分解只是**并的顺序**不同（`T ∪ U` vs `U ∪ T`），
  但**第二个因子的基集不同**：`S ∪ T` vs `S ∪ U`。

  即：交换并的顺序会**改变后续因子的基集** ——
  这正是条件链式法则的非平凡之处。

  **若只引一条，下游在需要另一种顺序时无处可用**；
  且若误以为「两种顺序给出同一个第二因子」，会得到错误结论。

  第 1 条是每一步的技术基础：塔分解的每次应用都是「质量之比」。 -/
theorem tower_two_orders {S T U : Finset V} {p : (V → α) → ℝ} {y : V → α}
    (hS : mass S p y ≠ 0) (hST : mass (S ∪ T) p y ≠ 0)
    (hSU : mass (S ∪ U) p y ≠ 0) :
    (condMass S (T ∪ U) p y = condMass S T p y * condMass (S ∪ T) U p y)
      ∧ (condMass S (U ∪ T) p y = condMass S U p y * condMass (S ∪ U) T p y) :=
  ⟨condMass_tower_add hS hST, condMass_tower_add_comm hS hSU⟩

/-- ⭐⭐ **基础关系与常数提取（塔分解的两个技术件）**。

1. `mass (S ∪ T) p y = condMass S T p y * mass S p y`（需 `mass S p y ≠ 0`）；
2. `mass S (fun w => c * g w) y = c * mass S g y`（质量的**常数提取**）。

**为什么这两条都是「技术件」而值得并列**：
  第 1 条把**质量**与**条件质量**联系起来 —— 塔分解的每一步都用到它。
  第 2 条说明质量对**函数**是**线性**的（常系数可提出）。

  两条合起来使「塔分解」可被**计算**：
  若要做数值推导，需要这两个变换规则。 -/
theorem mass_basics {S T : Finset V} {p : (V → α) → ℝ} {y : V → α} {g : (V → α) → ℝ}
    (c : ℝ) (h : mass S p y ≠ 0) :
    (mass (S ∪ T) p y = condMass S T p y * mass S p y)
      ∧ (mass S (fun w => c * g w) y = c * mass S g y) :=
  ⟨mass_union_eq_condMass_mul h, mass_const_mul S c g y⟩

end CondMassNS

/-! ---------------------------------------------------------------------------
  §2  泛化：语义不变，但假设可弱化
  --------------------------------------------------------------------------- -/

namespace AcceptsNS

open FateV2.Error
open FateV2.Error.AcceptsGeneral

/-- ⭐⭐⭐ **泛化不改语义，但允许弱化假设（两者并置）**。

1. **语义不变**：`accepts σ ε e ↔ acceptsG σ ε e`（`ℝ` 上，`Iff.rfl`）；
2. **假设可弱化**：在一般 `AddCommGroup` + `LE` + `AddRightMono` + 传递性下，
   `σ ≤ σ̂ + δ`（**单侧**上界）且 `acceptsG σ ε e` ⟹ `e ≤ σ̂ + (ε + δ)`。

**为什么这两条必须并置 —— 这是本文件最重要的辨析**：
  第 1 条说「泛化**没有**改变语义」（`Iff.rfl`，定义就是同一形式）。
  第 2 条说「泛化**确实**带来了收益」：假设从**双侧**弱化为**单侧**。

  **这不矛盾**：语义不变不等于"什么都一样" ——
  泛化改变的是**可用假设的形态**，不是**谓词的含义**。

  具体版（第 148 轮）要求 `|σ̂ - σ| ≤ δ`（双侧）；
  泛化版只需 `σ ≤ σ̂ + δ`（单侧上界）——
  因为结论 `e ≤ σ̂ + (ε + δ)` 也只有上界方向。

  **「假设强度与结论强度匹配」** 是这里的工程原则：
  只要上界结论，就不该要求双侧假设。 -/
theorem generalization_keeps_meaning_but_weakens {σ ε e : Real}
    {β : Type} [AddCommGroup β] [LE β] [AddRightMono β]
    [IsTrans β (fun x y => x ≤ y)] {σ' σhat' ε' δ' e' : β}
    (hhi : σ' ≤ σhat' + δ') (h : acceptsG σ' ε' e') :
    ((FateV2.ErrorN.accepts σ ε e ↔ acceptsG σ ε e)
      ∧ e' ≤ σhat' + (ε' + δ')) :=
  ⟨accepts_eq_acceptsG σ ε e, acceptsG_nonsym_upper hhi h⟩

/-- ⭐⭐⭐ **五项汇总：泛化层的完整性质包**。

`accepts_general_summary` 一次给出五项：
1. **定义是纯合取**：`acceptsG σ ε e ↔ (σ - ε ≤ e ∧ e ≤ σ + ε)`（`Int`）；
2. **带宽退化**：`acceptsG σ 0 σ`（`ε = 0` 时带宽是单点）；
3. **带宽加零不变**：`acceptsG σ (ε + 0) e ↔ acceptsG σ ε e`；
4. **与具体版逐字等价**：`accepts σ ε e ↔ acceptsG σ ε e`（`ℝ`）；
5. **交换律被用到**：`a + (b + c) = a + (c + b)`（`Int`）。

**为什么直接引用而不拆开**：
  源定理本身已是五项合取。第 144 轮的教训：
  **源定理已是合取时，直接引用比手工拆开重组更安全**
  （手工重组容易漏项）。

  **五项的分工**：
  - 第 1 项是**定义展开**（无内容）；
  - 第 2、3 项是**退化情形**（`ε = 0` 与 `+ 0`）；
  - 第 4 项是**泛化的语义保持**；
  - 第 5 项是**证明中用到的算术事实**（显式登记，不隐藏）。

  第 5 项尤其值得注意：它登记「证明依赖交换律」这一事实，
  而不是让读者自己发现。 -/
theorem accepts_general_package :
    (∀ (σ ε e : Int), acceptsG σ ε e ↔ (σ - ε ≤ e ∧ e ≤ σ + ε))
      ∧ (∀ (σ : Int), acceptsG σ 0 σ)
      ∧ (∀ (σ ε e : Int), acceptsG σ (ε + 0) e ↔ acceptsG σ ε e)
      ∧ (∀ (σ ε e : Real), FateV2.ErrorN.accepts σ ε e ↔ acceptsG σ ε e)
      ∧ (∀ (a b c : Int), a + (b + c) = a + (c + b)) :=
  accepts_general_summary

end AcceptsNS

end CondMassAcceptsCapstone

end FateV2.Integration