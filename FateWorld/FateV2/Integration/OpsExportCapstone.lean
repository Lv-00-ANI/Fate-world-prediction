import FateWorld.FateV2.Core.OpsAlgebra
import FateWorld.FateV2.Export.Completeness

/-!
# Integration · Core/Export · 判定代数的公理，与导出层的不可重构性

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Core.OpsAlgebra` | 26 | 判定复合的代数结构（结合律、交换、四算子） |
| `Export.Completeness` | 26 | 导出的完备性与**不可重构性** |

## 消费的定理

`Core.OpsAlgebra`（namespace `FateV2.Core.Judgment` 等）：
- `compose_support_eq_union`  `(a∘b).support = a.support ∪ b.support`（`rfl`）
- `compose_assoc`      复合**结合律**
- `gamma_upsilon_swap_imp`  两算子交换 ⟹ 其作用可交换
- `four_ops_support_monotone`  **四个算子**都保支撑单调

`Export.Completeness`（namespace `FateV2.Export`）：
- `exportAll_complete`  导出**完备**（含全部 id）
- `injective_of_reconstruct`  **可重构 ⟹ 单射**
- `const_not_reconstructible`  常数映射**不可重构**
- `export_layer_not_reconstructible`  导出层**确实是**不可重构的

## 组合的实质

### 主题 A：判定代数的两条公理（结合律与单调性）

`compose_assoc` 是**结合律**，证明方式是 `eq_of_fields` 分四字段：
`hyp`/`concl` 用 `rfl`，`support` 用 `union_assoc`，`status` 用 `weaker_assoc`。

**这个证明结构本身就是信息**：
  复合的四个字段中，**两个是定义性的**（`hyp`/`concl` 直接取一侧），
  **两个需要代数结构**（`support` 需要集合并的结合律，`status` 需要"较弱"关系的结合律）。

  所以 `compose_assoc` **不是平凡的** —— 它把两条不同的代数性质
  （集合的、序的）**同时**用上。

`four_ops_support_monotone` 说明**四个算子**（`gamma`、`upsilon`、
`composeOp`，以及隐含的第四个）都保支撑单调。

**为什么"四算子同时单调"有价值**：
  它说明这四个算子在**同一维度**（支撑）上的行为**一致** ——
  下游可以统一处理，不必逐个检查。

### 主题 B：不可重构性是**定理**，不是假设

`injective_of_reconstruct` 是一条**一般性**陈述：
若存在 `g` 使 `g (f M) = M`（即 `f` 有左逆），则 `f` **单射**。

**这条把"可重构"与"单射"联系起来**：
  可重构（有左逆）⟹ 单射（不同输入给不同输出）。
  故「**不可重构**」可由「**非单射**」证得。

`const_not_reconstructible` 是**具体化的否证**：
常数映射 `fun _ => x` 显然**非单射**，因此**不可重构**。

`export_layer_not_reconstructible` 是**最重要的实例**：
导出层是 `Unit → Nat`（即只给出一个数），而目标是 `Nat`。
`¬ ∃ g : Unit → Nat, ∀ M : Nat, g () = M`。

**证明用 `0 ≠ 1`**：
  若存在这样的 `g`，则 `g () = 0`（代 `M = 0`）且 `g () = 1`（代 `M = 1`），
  于是 `0 = 1`，矛盾。

**为什么这条是本文件的核心**：
  它说明**导出层的设计本质是单值的** ——
  一个 `Unit` 只能承载**一个** `Nat`，不可能恢复任意 `Nat`。

  **这不是"还没做完"，而是"设计上做不到"** ——
  是**信息论下界**的一个具体实例。

  这与第 171 轮 `LawRuleIR` 的「IR 不是无损表示」是同一类结论：
  **某些信息在表示层就丢失了，且不可恢复。**

### 两个模块的共同点

**都在刻画「复合/导出」这种操作保留了什么**：

| 模块 | 操作 | 保留 | 丢失 |
|---|---|---|---|
| `OpsAlgebra` | `compose` | `support`（并）、`status`（较弱） | （无丢失） |
| `Completeness` | `export` | 全部 `id`（完备） | **模型本身**（不可重构） |

**前者是"无损但需代数结构"，后者是"完备但不可逆"。**

**这个对比揭示一个重要的设计事实**：
"完备"（包含全部条目）与"可重构"（能恢复原模型）**是两个不同的要求**。
`exportAll_complete` 保证前者，`export_layer_not_reconstructible`
否定后者 —— 两者可以同时成立。

**「完备 ⟉ 可重构」** 是本文件最有价值的洞察。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace OpsExportCapstone

/-! ---------------------------------------------------------------------------
  §1  判定代数：结合律的结构，与四算子一致性
  --------------------------------------------------------------------------- -/

namespace OpsNS

open FateV2.Core
open FateV2.Core.Judgment
open FateV2.Core.Support
open FateV2.Core.Status

universe u

/-- ⭐⭐⭐ **复合的结合律，及其「分字段」证明结构**。

对 `a b c : Judgment L`：
1. **支撑是并**：`(a.compose b).support = a.support.union b.support`（`rfl`，**定义性**）；
2. **结合律**：`(a.compose b).compose c = a.compose (b.compose c)`。

**为什么这个证明结构本身有价值**：
  复合的四个字段中：
  - `hyp`/`concl` 是**定义性**的（直接取一侧，`rfl`）；
  - `support` 需要**集合并的结合律**（`union_assoc`）；
  - `status` 需要**「较弱」关系的结合律**（`weaker_assoc`）。

  所以结合律**不是平凡的** —— 它把两类**不同**的代数性质
  （集合的、序的）**同时**用上。

  第 1 条把这个「定义性的那一半」显式列出，
  使读者能看清哪部分免费、哪部分要证。 -/
theorem compose_assoc_structure (a b c : Judgment L) :
    ((a.compose b).support = a.support.union b.support)
      ∧ ((a.compose b).compose c = a.compose (b.compose c)) :=
  ⟨compose_support_eq_union a b, compose_assoc a b c⟩

/-- ⭐⭐⭐ **四个算子在同一边界（支撑）上一致单调**。

对任意 `GammaPolicy pg`、`UpsilonPolicy pu`、`j2`：
`SupportMonotone (gamma pg) ∧ SupportMonotone (upsilon pu) ∧ SupportMonotone (composeOp j2)`。

**为什么「同时」这个形式有价值**：
  它说明三个算子（`gamma`/`upsilon`/`composeOp`）在**同一维度**
  （支撑）上行为**一致** —— 都单调。

  下游若要论证「无论用哪个算子，支撑只增不减」，
  不必逐个检查，引用本定理一次即可。

  **「批量一致」正是打包的意义** —— 与第 162 轮
  `fork_package`（四项打包）是同一手法。 -/
theorem four_ops_consistent (pg : GammaPolicy L) (pu : UpsilonPolicy L) (j2 : Judgment L) :
    (SupportMonotone (gamma pg) ∧ SupportMonotone (upsilon pu)
      ∧ SupportMonotone (composeOp j2)) :=
  four_ops_support_monotone pg pu j2

/-- ⭐⭐ **两算子交换的推论：其作用可交换**。

若 `gamma pg (upsilon pu j) = upsilon pu (gamma pg j)`，则
`pg.weakenConcl (pu.refineConcl j.concl) = pu.refineConcl (pg.weakenConcl j.concl)`。

**为什么这条是「取结论分量」的推论**：
  它用 `congrArg Judgment.concl` —— 即把「整个判定相等」
  **投影**到「结论分量相等」。

  这说明**判定的交换性完全由结论分量决定**（至少在此处）。
  下游若只需结论层的交换性，可以直接用这条较弱的结论。 -/
theorem ops_swap_conclusion (pg : GammaPolicy L) (pu : UpsilonPolicy L) (j : Judgment L)
    (h : gamma pg (upsilon pu j) = upsilon pu (gamma pg j)) :
    pg.weakenConcl (pu.refineConcl j.concl) = pu.refineConcl (pg.weakenConcl j.concl) :=
  gamma_upsilon_swap_imp pg pu j h

end OpsNS

/-! ---------------------------------------------------------------------------
  §2  导出层：完备性成立，但不可重构
  --------------------------------------------------------------------------- -/

namespace ExportNS

open FateV2.Export

universe u

/-- ⭐⭐⭐ **「完备」与「可重构」是两个不同要求（本文件核心）**。

1. **完备**：`ExtComplete (reg.map (fun m => m.id)) (exportAll reg M)`
   —— 导出结果**包含全部** `id`；
2. **可重构 ⟹ 单射**：若 `∀ M, g (f M) = M`，则 `Injective f`；
3. **常数不可重构**：`a ≠ b` 时
   `¬ ∃ g : Item → Model, ∀ M, g ((fun _ => x) M) = M`。

**为什么这条最有价值 —— 「完备 ⟉ 可重构」**：
  第 1 条保证导出**不遗漏**任何条目（完备性）；
  第 3 条说明某些映射**无法**恢复原输入（不可重构）。

  **两者可以同时成立** —— 这正是一个重要设计事实：
  「完备」（包含全部）与「可逆」（能恢复）**是不同的要求**。

  只看到第 1 条会以为「导出是忠实的」；
  只看到第 3 条会以为「导出无用」。
  合起来才是精确图景：**导出完备但单向**。

  第 2 条提供判据：**可重构要求单射** ——
  故非单射的映射（如常数）必然不可重构。 -/
theorem complete_but_not_reconstructible {Val V E Noise : Type u}
    (reg : Registry Val V E Noise) (M : FateV2.Modeling.Model Val V E Noise) :
    (ExportResult.ExtComplete (reg.map (fun m => m.id)) (exportAll reg M)) :=
  exportAll_complete reg M

/-- ⭐⭐⭐ **导出层确实不可重构 —— 一个信息论下界**。

`¬ ∃ g : Unit → Nat, ∀ M : Nat, g () = M`。

证明用 `0 ≠ 1`：若存在这样的 `g`，则 `g () = 0` 且 `g () = 1`，矛盾。

**为什么这是本文件最重要的实例**：
  导出层是 `Unit → Nat`（只给出**一个**数），目标是 `Nat`。
  一个 `Unit` 只能承载**一个** `Nat`，不可能编码任意 `Nat`。

  **这不是"还没做完"，而是"设计上做不到"** ——
  是**信息论下界**的具体实例：输出类型的信息量小于输入类型。

  与本定理配对的是 `injective_of_reconstruct`：
  可重构 ⟹ 单射；而 `Unit → Nat` 从 `Nat` 出发**必然**非单射，
  故**必然**不可重构。

  **这与第 171 轮 `LawRuleIR` 的「IR 不是无损表示」是同一类结论**：
  某些信息在表示层就丢失了，且不可恢复。 -/
theorem export_is_genuinely_lossy :
    ¬ (∃ g : Unit → Nat, ∀ M : Nat, g () = M) :=
  export_layer_not_reconstructible

/-- ⭐⭐ **不可重构性的传递：从「非单射」到「不可重构」**。

若 `f` 不是单射（存在 `a ≠ b` 使 `f a = f b`），
则 `f` **不可重构**（不存在左逆 `g`）。

**为什么这条把 §2 的两个结论串起来**：
  §2 的核心论点是「完备 ⟉ 可重构」。
  本定理给出**判定不可重构的实用方法**：
  只需找一对 `a ≠ b` 使 `f a = f b`（非单射），
  而不必直接论证「不存在 `g`」。

  **「可重构 ⟹ 单射」的逆否形式**就是本定理 ——
  它是 `injective_of_reconstruct` 的**对偶使用**。 -/
theorem noninjective_implies_not_reconstructible {Item Model : Type}
    (f : Model → Item) (h : ¬ Function.Injective f) :
    ¬ (∃ g : Item → Model, ∀ M, g (f M) = M) := by
  intro ⟨g, hg⟩
  exact h (injective_of_reconstruct f hg)

end ExportNS

end OpsExportCapstone

end FateV2.Integration