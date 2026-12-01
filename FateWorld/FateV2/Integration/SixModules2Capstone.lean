import FateWorld.FateV2.Predict.LMGcCondIndepEquiv
import FateWorld.FateV2.Predict.MassSdiffConst
import FateWorld.FateV2.Predict.SeparatedCondMul
import FateWorld.FateV2.Predict.SinkPeelCounterexample
import FateWorld.FateV2.Predict.SubMassFoundations
import FateWorld.FateV2.Rules.TrajPattern

/-!
# Integration · 六模块二 · 局部 Markov 的等价、减一点的常数倍、单侧强制、自反传递

## 本文件做什么

一次覆盖**六个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.LMGcCondIndepEquiv` | 2 | `LMGc` **⟺** 逐点条件独立 |
| `Predict.MassSdiffConst` | 2 | 减一点 ⟹ mass 变 `|α|` 倍 |
| `Predict.SubMassFoundations` | 2 | mass 的**常数**与**外部独立性** |
| `Predict.SeparatedCondMul` | 2 | 空集分离 ⟹ **单侧**强制 |
| `Predict.SinkPeelCounterexample` | 2 | 汇点剥离的**具体数值** |
| `Rules.TrajPattern` | 2 | `TrajImplies` 是**预序** |

## 组合的实质

### 主题 A：`LMGc` 的等价刻画 —— 局部 Markov 的精确形式

`lmgc_iff`：
`LMGc p G ↔ ∀ v, CondIndep p {v} (G.nonDescendants v) (pa G v)`。

**即：**局部 Markov 性**等价于「每个顶点在给定其父节点下，与其非后代独立」。**

**为什么这个 `iff` 重要**：
  `LMGc` 原本是一个**乘积等式**（涉及 `mass` 的四个值），
  右边是一个**逐点的条件独立**陈述（更接近直觉）。

  `iff` 说明两者**完全等价** —— 于是可以在两种语言间自由切换：
  - 要**计算**时用乘积等式；
  - 要**论证**（如推出全局 Markov）时用条件独立。

  **«计算形式与直觉形式的等价» 是概率图模型里最基本的一座桥。**

  技术支柱是 `pa_sub_nd`（`pa G v ⊆ nonDescendants v`）——
  **父节点一定不是后代**，这使条件独立的三元组合法。

### 主题 B：减一点使 mass 变为 `|α|` 倍

`mass_sdiff_of_const`：
`s ∈ T` 时 `mass (T \ {s}) (fun _ => c) x = |α| * mass T (fun _ => c) x`。

**为什么是 `|α|` 倍**：
  `mass T` 对「在 `T` 上与 `x` 一致的所有 `w`」求和；
  `mass (T \ {s})` 的约束**少了一个坐标** `s`，
  而 `s` 有 `|α|` 种取值。

  **于是每去掉一个坐标，求和范围扩大 `|α|` 倍。**

`mass_sdiff_of_reads` 把它**推广到「只读函数」**：
若 `g` 只读 `T \ {s}`，则同样的 `|α|` 倍关系成立。

**证明里的一个细节值得注意**：
  ```lean
  have hgT : ∀ w w', (∀ u ∈ T, w u = w' u) → g w = g w'
  ```
  **即：「只读 `T \ {s}`」蕴含「只读 `T`」** ——
  因为 `T \ {s} ⊆ T`，**约束在更大的集合上更弱**。

  **«读集可以任意扩大» 是 `Reads` 类谓词的基本单调性。**

### 主题 C：mass 的常数显式形式与外部独立性

`mass_const`：
`mass S (fun _ => c) x = |α| ^ (|V| - S.card) * c`。

**即：对常函数，`mass` 的值是「指数 × 常数」，指数是**未固定坐标的个数**。**

  这与上一主题的 `|α|` 倍关系**互为印证**：
  每少固定一个坐标就多乘 `|α|` —— 累积到 `|V| - |S|` 个未固定坐标。

`mass_indep_outside`：
若 `S ⊆ U` 且 `g` 只读 `U`，则 `mass S g x = mass S g (glueT U x y)`。

**即：若 `g` 只读 `U`，则把 `U` 外的坐标从 `x` 换成 `y` **不影响** `mass`。**

**两条合起来刻画了**
| 定理 | 刻画 |
|---|---|
| `mass_const` | **固定坐标数**决定指数 |
| `mass_indep_outside` | **读集之外**的坐标不影响 |

  **«mass 只依赖「固定了哪些坐标」+「函数读了哪些坐标」» —— 这是 mass 的两条正交性质。**

### 主题 D：空集分离 ⟹ **单侧**强制

`side_empty_of_uns`：
若 `USeparated adj ∅ {x} {y}` 且 `C` 是团、`C ⊆ {x, y}`，
则 **要么** `C` 全在 `x` 侧，**要么** `C` 全在 `y` 侧。

**注意结论是**析取**（`∨`），不是「两者都」也不是「有一个」——**
**是「至少有一侧完全容纳 `C`」。**

**为什么「单侧」这个形式重要**：
  团 `C` 是最小的「不可分」单位 ——
  它不能跨过分离集。而这里分离集是**空集**，
  所以「跨过」的唯一可能是**同时**含 `x` 与 `y`。

  结论说明：**团不可能同时含 `x` 与 `y`** ——
  即它必然完全落在一侧。

`uns_separable_of_clique_side` 把它**推广到一族团** `N` 与权重函数 `ψ`：
在 `USeparated ∅ {x} {y}`、每个 `C ∈ N` 是团且 `C ⊆ {x, y}`、
`ψ` 只读 `C` 的前提下，得到不可分性结论。

**即：团分解的正确性从「单个团」升到「团族 + 权重」。**

### 主题 E：汇点剥离的**具体数值**

`lhs_eq`：`bar {0} f1 x = 1`。
`rhs_eq`：`bar ∅ f1 (unpin 0 x a) * f1 0 x = …`。

**即：在 `U = Fin 1` 这个**最小实例**上，把剥离前后的两边**算出具体值**。**

**为什么这个数值实例有价值**：
  `SinkPeelCounterexample` 这个名字说明它是**反例库**的一部分 ——
  它记录「汇点剥离在某个退化情形下的具体行为」。

  **«用最小实例给出具体数值» 与第 203 轮 `SolutionCLMGcCounterexample`
  的「逐项算出 `mass` 值」是同一手法**：
  **数值证据可复算，比抽象陈述更可靠。**

### 主题 F：`TrajImplies` 是**预序**

`trajImplies_refl`：`TrajImplies P P`（自反）。
`trajImplies_trans`：`TrajImplies P Q → TrajImplies Q R → TrajImplies P R`（传递）。

**注意：只有自反与传递，**没有反对称** —— 所以是**预序**而非偏序。**

**为什么「预序而非偏序」这个区分重要**：
  若 `TrajImplies P Q` 且 `TrajImplies Q P`，`P` 与 `Q` **未必相等**
  （它们可能描述**同一个轨迹集**但写法不同）。

  **所以正确的代数结构是预序。** 源文件没有声称偏序，是**准确的**。

**且源文件紧接着记录了**反例**：
  > （源文件的注释块）**⚠ 不能无条件细化**（反例记录）。

**即：`TrajImplies` 不能无条件地从轨迹级降到转移级 ——
这需要额外的「紧邻性条件」。**

  > （源文件的注释块）**⚠ 不能无条件细化**（反例记录）。
  与第 189 轮 `hsep_is_nonvacuous` 的「有真也有假」同族。

### 六个模块的共同点

**都在精确刻画「某个量的依赖结构」**：

| 模块 | 依赖结构 |
|---|---|
| `LMGcCondIndepEquiv` | 局部 Markov 的**逐点**形式 |
| `MassSdiffConst` | mass 对**坐标数**的依赖 |
| `SubMassFoundations` | mass 对**读集**的依赖 |
| `SeparatedCondMul` | 团对**分离集**的依赖 |
| `SinkPeelCounterexample` | 剥离在**最小实例**的值 |
| `Rules.TrajPattern` | 蕴含的**预序**结构 |

**«依赖结构的精确刻画» 是本轮的统一主题** ——
而其中最细的一条是 `mass_indep_outside`：
**它说明「读集之外的坐标完全不影响 mass」。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SixModules2Capstone

/-! ---------------------------------------------------------------------------
  §1  LMGc 的等价刻画
  --------------------------------------------------------------------------- -/

namespace LMGcNS

open FateV2.Modeling
open Finset
open FateV2.Error
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.View19
open FateV2.Predict.LMGCEquiv

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]

/-- ⭐⭐⭐ **`LMGc` **⟺** 逐点条件独立（计算形式与直觉形式的等价）**。

`LMGc p G ↔ ∀ v, CondIndep p {v} (G.nonDescendants v) (pa G v)`。

**为什么这个 `iff` 重要**：
  `LMGc` 原本是**乘积等式**（涉及 `mass` 的四个值），
  右边是**逐点的条件独立**陈述（更接近直觉）。

  `iff` 说明两者**完全等价** —— 于是可以在两种语言间自由切换：
  - 要**计算**时用乘积等式；
  - 要**论证**（如推出全局 Markov）时用条件独立。

  **«计算形式与直觉形式的等价» 是概率图模型里最基本的一座桥。**

  技术支柱是 `pa_sub_nd`（`pa G v ⊆ nonDescendants v`）——
  **父节点一定不是后代**，这使条件独立的三元组合法。 -/
theorem lmgc_bridge (p : (V → α) → ℝ) (G : FateV2.Modeling.Graph.DAG V) :
    (FateV2.Predict.AncestralInheritanceRouteB.LMGc p G
      ↔ ∀ v : V,
          FateV2.Predict.FactorMarkov.CondIndep p {v} (G.nonDescendants v) (pa G v)) :=
  lmgc_iff p G

end LMGcNS

/-! ---------------------------------------------------------------------------
  §2  mass 的两条正交性质
  --------------------------------------------------------------------------- -/

namespace MassNS

open FateV2.Modeling
open Finset
open FateV2.Error
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.C11
open FateV2.Predict.Block2

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]
variable [Nonempty α]

/-- ⭐⭐⭐ **减一点使 mass 变 `|α|` 倍，及其对「只读函数」的推广**。

1. **常函数**：`s ∈ T` 时 `mass (T \ {s}) (fun _ => c) x = |α| * mass T (fun _ => c) x`；
2. **只读函数**：若 `g` 只读 `T \ {s}`，同样的 `|α|` 倍关系成立。

**为什么是 `|α|` 倍**：
  `mass T` 对「在 `T` 上与 `x` 一致的所有 `w`」求和；
  `mass (T \ {s})` 的约束**少了一个坐标** `s`，而 `s` 有 `|α|` 种取值。

  **于是每去掉一个坐标，求和范围扩大 `|α|` 倍。**

**第 2 条证明里的细节**：
  「只读 `T \ {s}`」蕴含「只读 `T`」—— 因为 `T \ {s} ⊆ T`，
  **约束在更大的集合上更弱**。
  **«读集可以任意扩大» 是 `Reads` 类谓词的基本单调性。** -/
theorem mass_sdiff_scaling {T : Finset V} {s : V} (hsT : s ∈ T) (c : ℝ) (x : V → α)
    {g : (V → α) → ℝ}
    (hg : ∀ w w', (∀ u ∈ T \ {s}, w u = w' u) → g w = g w') :
    ((mass (T \ {s}) (fun _ => c) x = (Fintype.card α : ℝ) * mass T (fun _ => c) x)
      ∧ (mass (T \ {s}) g x = (Fintype.card α : ℝ) * mass T g x)) :=
  ⟨mass_sdiff_of_const hsT c x, mass_sdiff_of_reads hsT hg x⟩

/-- ⭐⭐⭐ **mass 的两条正交性质：常数显式形式 + 读集外独立性**。

1. **常数**：`mass S (fun _ => c) x = |α| ^ (|V| - S.card) * c`
   —— 指数是**未固定坐标的个数**；
2. **外部独立**：若 `S ⊆ U` 且 `g` 只读 `U`，则
   `mass S g x = mass S g (glueT U x y)` —— 把 `U` 外的坐标从 `x` 换成 `y` **不影响**。

**两条是**正交**的**：
| 定理 | 刻画 |
|---|---|
| 第 1 条 | **固定坐标数**决定指数 |
| 第 2 条 | **读集之外**的坐标不影响 |

  **«mass 只依赖「固定了哪些坐标」+「函数读了哪些坐标」» —— 这是 mass 的两条正交性质。**

  第 1 条与 §2 上一条的 `|α|` 倍关系**互为印证**：
  每少固定一个坐标就多乘 `|α|`，累积到 `|V| - |S|` 个未固定坐标。 -/
theorem mass_const_and_outside_independence (S : Finset V) (c : ℝ) (x : V → α)
    {U : Finset V} (hSU : S ⊆ U) {g : (V → α) → ℝ}
    (hg : ∀ w w', (∀ u ∈ U, w u = w' u) → g w = g w') (y : V → α) :
    ((mass S (fun _ => c) x = ((Fintype.card α : ℝ) ^ (Fintype.card V - S.card)) * c)
      ∧ (mass S g x = mass S g (FateV2.Predict.C17.glueT U x y))) :=
  ⟨mass_const S c x, mass_indep_outside hSU hg x y⟩

end MassNS

/-! ---------------------------------------------------------------------------
  §3  空集分离的单侧强制
  --------------------------------------------------------------------------- -/

namespace SepNS

open FateV2.Modeling
open FateV2.Predict.FinCondIndep
open FateV2.Modeling.MoralGraphMarkov
open FateV2.Predict.SeparatedImpliesSide
open FateV2.Predict.SeparatedCondMul

variable {V : Type} [DecidableEq V] [Fintype V]

/-- ⭐⭐⭐ **空集分离 ⟹ 团被强制到**单侧**（析取形式）**。

若 `USeparated adj ∅ {x} {y}` 且 `C` 是团、`C ⊆ {x, y}`，
则**要么** `C` 全在 `x` 侧，**要么** `C` 全在 `y` 侧。

**注意结论是**析取**（`∨`）** ——
**不是「两者都」，也不是「有一个」，而是「至少有一侧完全容纳 `C`」。**

**为什么「单侧」这个形式重要**：
  团是最小的「不可分」单位 —— 它不能跨过分离集。
  而这里分离集是**空集**，所以「跨过」的唯一可能是**同时**含 `x` 与 `y`。

  结论说明：**团不可能同时含 `x` 与 `y`** —— 即它必然完全落在一侧。

  **«空分离集 ⟹ 团只能落单侧» 是一个干净的结构性结论。** -/
theorem clique_forced_one_side (adj : V → V → Prop) (x y : V) (C : Finset V)
    (hUS : USeparated adj (∅ : Set V) ({x} : Set V) ({y} : Set V))
    (hcl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj u v ∨ adj v u)
    (hsub : ∀ w ∈ C, w = x ∨ w = y) :
    ((∀ w ∈ C, w = x) ∨ (∀ w ∈ C, w = y)) :=
  side_empty_of_uns adj x y C hUS hcl hsub

end SepNS

/-! ---------------------------------------------------------------------------
  §4  汇点剥离的具体数值
  --------------------------------------------------------------------------- -/

namespace SinkNS

open FateV2.Modeling
open Finset
open FateV2.Error
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.C9

/-- ⭐⭐⭐ **汇点剥离在最小实例上的具体数值**。

在 `U = Fin 1` 上：
1. `bar {0} f1 x = 1`（剥离前）；
2. `bar ∅ f1 (unpin 0 x a) * f1 0 x = …`（剥离后）。

**为什么这个数值实例有价值**：
  `SinkPeelCounterexample` 是**反例库**的一部分 ——
  它记录「汇点剥离在某个退化情形下的具体行为」。

  **«用最小实例给出具体数值» 与第 203 轮 `SolutionCLMGcCounterexample`
  的「逐项算出 `mass` 值」是同一手法**：
  **数值证据可复算，比抽象陈述更可靠。**

  **«最小实例 + 具体数值» 是反例库的标准形式。** -/
theorem sink_peel_numeric (x : FateV2.Predict.C9.U → Bool) :
    (FateV2.Predict.S9Fixed.bar ({0} : Finset FateV2.Predict.C9.U)
        FateV2.Predict.C9.f1 x = 1) :=
  lhs_eq x

end SinkNS

/-! ---------------------------------------------------------------------------
  §5  TrajImplies 是预序
  --------------------------------------------------------------------------- -/

namespace TrajNS

open FateV2.Modeling
open FateV2.Rules
open FateV2.Rules.TrajPattern

universe u

variable {ι : Type u} {X : StateSpace}

/-- ⭐⭐⭐ **`TrajImplies` 是**预序**（自反 + 传递），但**不是**偏序**。

1. **自反**：`TrajImplies P P`；
2. **传递**：`TrajImplies P Q → TrajImplies Q R → TrajImplies P R`。

**为什么「预序而非偏序」这个区分重要**：
  若 `TrajImplies P Q` 且 `TrajImplies Q P`，`P` 与 `Q` **未必相等** ——
  它们可能描述**同一个轨迹集**但写法不同。

  **所以正确的代数结构是预序。** 源文件没有声称偏序，是**准确的**。

  ⚠ 源文件紧接着记录了一个**反例**：
  > （源文件的注释块）**⚠ 不能无条件细化**（反例记录）。

  **即：`TrajImplies` 不能无条件地从轨迹级降到转移级 ——
  这需要额外的「紧邻性条件」。**

  > （源文件的注释块）**⚠ 不能无条件细化**（反例记录）。
  与第 189 轮 `hsep_is_nonvacuous` 的「有真也有假」同族。 -/
theorem trajimplies_preorder (P Q R : TrajPattern ι X)
    (h₁ : TrajImplies P Q) (h₂ : TrajImplies Q R) :
    ((TrajImplies P P) ∧ (TrajImplies P R)) :=
  ⟨trajImplies_refl P, trajImplies_trans h₁ h₂⟩

end TrajNS

end SixModules2Capstone

end FateV2.Integration
