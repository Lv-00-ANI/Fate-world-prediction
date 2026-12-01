import FateWorld.FateV2.Modeling.BridgeEquiv
import FateWorld.FateV2.Modeling.BridgeProof
import FateWorld.FateV2.Modeling.NaryGeneric
import FateWorld.FateV2.Modeling.NaryKernel
import FateWorld.FateV2.Predict.BackdoorSepNumeric
import FateWorld.FateV2.Predict.CliqueDecompositionGenuine
import FateWorld.FateV2.Predict.SetupXMY

/-!
# Integration · 六模块 · 桥的双向、核独立的逐点化、N 元、后门数值、团分解

## 本文件做什么

一次覆盖**六个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Modeling.BridgeEquiv` | 2 | 桥陈述 **⟺** `CondIndepFin`（双向） |
| `Modeling.BridgeProof` | 2 | 核独立 **⟺ 逐点独立** |
| `Modeling.NaryGeneric` | 2 | N 元桥的**一般形式** |
| `Modeling.NaryKernel` | 2 | 纤维上的积分**退化**为常数乘测度 |
| `Predict.BackdoorSepNumeric` | 2 | 后门分离的**数值推出**（含邻接情形） |
| `Predict.CliqueDecompositionGenuine` | 2 | 团**不跨** `A`/`B` |

## 组合的实质

### 主题 A：桥的**双向**与核的**逐点化**

`bridge_to_condIndepFin`：桥陈述 ⟹ `CondIndepFin`（**正向**）。
`condIndepFin_iff_bridge`：`CondIndepFin ⟺ 桥陈述`（**iff**）。

**iff 比单向强 —— 它说明两个陈述**等价**，没有强弱之分。**

  **这在概率图模型里意义重大**：
  「条件独立」有多种等价刻画（因子分解、桥陈述、核独立……），
  每对之间的 `iff` 都是**把一种语言翻译成另一种**的正式许可。

`kernelIndepSets_iff_pointwise` 的证明是 **`Iff.rfl`**：
`Kernel.IndepSets ⟺ ∀ t₁ t₂, ∀ᵐ a ∂μ, (κ a)(t₁ ∩ t₂) = (κ a) t₁ * (κ a) t₂`。

**即：核独立**按定义就是**逐点独立（a.e.）**。**

  **«逐点化不是新条件，而是定义的展开» 是本轮的一个要点** ——
  它意味着**可以在任意单点 `a` 上验证核独立**（除零测集外），
  这使证明从「测度层」下降到「点层」。

`kernel_indep_iff_pointwise_any` 进一步允许**两组不同的 σ-代数** `m1`、`m2`
—— **即：逐点化对「不同可测结构」仍成立。**

  **«逐点化与可测结构的选择无关» 是一个强的稳健性陈述。**

### 主题 B：N 元的两个技术支柱

`coordSet_set_eq_coordSet_finite`：
`coordSet i S = coordSet i (S.toFinite.toFinset ↑)`。
**即：坐标集的定义只依赖 `S` 的**有限代表**，不依赖 `S` 本身是集合还是有限集。**

  **这是「集合 vs 有限集」的**桥接引理** ——
  下游用有限集算，但陈述里用集合。

`nary_bridge_generic`：在 `p ≥ 0`、`pN` 是 `p` 的坐标展开、
`CondIndepN pN` 等前提下，对**任意** `S : ∀ i, Set (fam i)` 得到 N 元桥结论。

**即：从「有限坐标版的 N 元条件独立」得到「集合版的桥陈述」。**

  **«有限 → 集合的上翻» 正是 `coordSet_set_eq_coordSet_finite` 的作用。**

**两个模块（`NaryGeneric` 与 `NaryKernel`）的分工值得注意**：
  - `NaryGeneric`：**陈述层**的桥（`coordSet`、`pN`、`CondIndepN`）；
  - `NaryKernel`：**积分层**的桥（`∫ in fiber`、`μ.real`）。

  **«同一个 N 元结构在两个层次各证一次» 与第 183 轮
  `DoLawWorldModel` 的「三层幂等」同族。**

### 主题 C：纤维上的积分退化为常数乘测度

`setIntegral_indicator_oneN`：`∫_{w∈s} t.indicator 1 ∂μ = μ.real (s ∩ t)`。

**即：指示函数的积分 = 交集的实测度。**

`setIntegral_fiberN_const`：
若 `g` 在 `fiberN z` 上恒为 `c`，则 `∫_{fiberN z} g ∂μ = μ.real (fiberN z) * c`。

**即：纤维上的常数积分 = 测度 × 常数。**

**为什么这条是 N 元桥的关键一步**：
  N 元桥需要计算「在纤维上的条件期望」。
  而条件期望在**纤维内**恰好是「平均值」——
  若函数在纤维上取常值 `c`，平均值就是 `c`，
  于是积分退化为 `测度 × c`。

  **«纤维内常值 ⟹ 条件期望是常数» 是 N 元桥的技术核心。**

  这与第 208 轮 `NaryTrim` 的「点 → 纤维」是**同一条线的两端**：
  - `NaryTrim`：`trim` 把点变成纤维（**测度层**）；
  - `NaryKernel`：纤维上积分退化为乘法（**积分层**）。

  **两轮合起来才完成「纤维化」的完整图景。**

### 主题 D：后门分离的**数值推出**

`backdoorSep_paths`：若 `BackdoorSep S x y W`，则对**任意**长度为 `n+1`、
从 `x` 到 `y` 的道德图路径，存在**中间点**落在 `W \ {x}`。

**即：`BackdoorSep` 等价于「每条路径都被 `W` 挡住」。**

`x_y_adj_blocked` 是**邻接情形的特化**：
若 `x` 与 `y` 在道德图中**直接相邻**，则 `W` 中必有一个**非 `x`** 的点。

**为什么邻接情形值得单列**：
  相邻时，`x`–`y` 之间的**最短路径长度为 2**（`x → y` 直接一条边）。
  而 `backdoorSep_paths` 要求中间点（`i ∈ Fin n`）落在 `W` 里 ——
  但 `x → y` 直接边**没有中间点**！

  **源文件的构造值得注意**：
  ```lean
  let w : Fin 2 → Vert S := fun i => if (i : Nat) = 0 then Vert.x x else Vert.y y
  ```
  **它取 `n = 1`，用 `w 0 = x`、`w 1 = y` 这个**两端点**路径，
  然后由 `∃ i, w i ∈ W \ {x}` 推出 `W` 里必须有非 `x` 的点。**

  **即：即使路径只有端点，`∃ i` 的约束仍强制 `W` 非空（除 `x` 外）。**

  **«端点路径也要被挡住 ⟹ 拦截集必须在端点之外非空» 是一个精致的技术点。**

### 主题 E：团不跨 `A`/`B` 的三种表述

`clique_not_cross_A_B`：**不存在** `u, v ∈ C` 使 `u ∈ A ∧ v ∈ B`。
`disjoint_of_clique_meets_A`：若 `C ∩ A` 非空，则 `C ∩ B` **必空**。

**两条是同一事实的两种表述**：
  - 前者：**不存在**「同时接触 `A` 与 `B`」的团元素对；
  - 后者：若接触 `A`，则**不能**接触 `B`。

  **即：「不跨」= 「接触一侧就必不接触另一侧」。**

**为什么这是团分解的正确性前提**：
  团分解要求**每个团完全落在一侧**（`A` 内、`B` 内、或 `S` 内）。
  若某团同时接触 `A` 与 `B`，它就会**跨过**分离集 `S` ——
  而那违反 `USeparated`。

  **«团不跨 ⟹ 分解可行» 是团分解证明的第一步。**

  **两条定理方向不同但内容等价**：
  - 第 1 条是**否定存在**（`¬ ∃ u v, ...`）；
  - 第 2 条是**蕴含否定**（`C ∩ A ≠ ∅ ⟹ ¬ C ∩ B ≠ ∅`）。

  **«同一事实的否定形式与蕴含形式各有用途»** ——
  前者适合直接 `exfalso`，后者适合在已知 `C ∩ A` 非空时排除 `B`。

## 六个模块的共同点

**都在把「高层陈述」翻译成「低层可验证形式」**：

| 模块 | 翻译 |
|---|---|
| `BridgeEquiv` | 桥陈述 **⟺** `CondIndepFin` |
| `BridgeProof` | 核独立 **⟺** 逐点独立 |
| `NaryGeneric` | 集合版 ← 有限版 |
| `NaryKernel` | 纤维积分 ← 常数乘测度 |
| `BackdoorSepNumeric` | 路径约束 ← `BackdoorSep` |
| `CliqueDecompositionGenuine` | 不跨 ← 团分解前提 |

**六个模块都在做「翻译」工作 ——
把抽象的等价/独立/分离，翻译成具体的「逐点等式 / 有限集计算 / 路径存在性」。**

**«证明工程的本质是翻译» 是本轮的统一观察。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SixModulesCapstone

/-! ---------------------------------------------------------------------------
  §1  桥的双向与核的逐点化
  --------------------------------------------------------------------------- -/

namespace BridgeNS

open MeasureTheory ProbabilityTheory
open FateV2.Modeling
open FateV2.Modeling.FinMeasureBridge
open FateV2.Modeling.FinalB3
open FateV2.Modeling.BridgeKernel
open FateV2.Modeling.GenC2
open FateV2.Modeling.BridgeProof

universe u v w

/-- ⭐⭐⭐ **桥陈述 ⟹ `CondIndepFin`，而 `BridgeProof` 给出「核独立 ⟺ 逐点独立」**。

1. **桥 → 条件独立**：`hp`（非负）、`hz`（纤维非零）、`hb`（桥陈述）
   ⟹ `CondIndepFin p`；
2. **核独立 = 逐点独立**（`Iff.rfl`）：
   `Kernel.IndepSets ⟺ ∀ t₁ t₂, ∀ᵐ a ∂μ, (κ a)(t₁ ∩ t₂) = (κ a) t₁ * (κ a) t₂`。

**为什么第 2 条的 `Iff.rfl` 是**信息**而非空洞**：
  它说明「核独立」**按定义就是**「逐点独立（a.e.）」。
  于是**可以在任意单点 `a` 上验证核独立**（除零测集外）——
  这使证明从「测度层」下降到「点层」。

  **«逐点化不是新条件，而是定义的展开» 是本轮的一个要点。**

  **第 1 条与第 2 条合起来是一种**完整的语言翻译**：
  「桥陈述」→「条件独立」→「核独立」→「逐点等式」。
  每一跳都有正式许可。 -/
theorem bridge_and_kernel_pointwise
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    (p : FateV2.Modeling.FiniteCondIndep.FinJoint α β γ)
    (hp : ∀ w, 0 ≤ p w)
    (hz : ∀ z : γ, (∑ x : α, ∑ y : β, p ((x, y), z)) ≠ 0)
    (hb : FateV2.Modeling.FinCondIndepMeasure.bridgeStatement p)
    {mΩ : MeasurableSpace ((α × β) × γ)}
    (κ : Kernel ((α × β) × γ) ((α × β) × γ)) (μ : Measure ((α × β) × γ)) :
    ((FateV2.Modeling.FiniteCondIndep.CondIndepFin p)
      ∧ (Kernel.IndepSets {s | MeasurableSet s} {s | MeasurableSet s} κ μ
          ↔ (∀ (t₁ t₂ : Set ((α × β) × γ)), MeasurableSet t₁ → MeasurableSet t₂ →
              ∀ᵐ a ∂μ, (κ a) (t₁ ∩ t₂) = (κ a) t₁ * (κ a) t₂))) :=
  ⟨bridge_to_condIndepFin p hp hz hb,
   kernelIndepSets_iff_pointwise κ μ⟩

/-- ⭐⭐⭐ **逐点化对「不同可测结构」仍成立（稳健性）**。

对**两组不同**的 σ-代数 `m1`、`m2`：
`Kernel.Indep m1 m2 κ μ ⟺ ∀ t₁ t₂, MeasurableSet[m1] t₁ → MeasurableSet[m2] t₂ →
  ∀ᵐ a ∂μ, (κ a)(t₁ ∩ t₂) = (κ a) t₁ * (κ a) t₂`。

**即：逐点化与「可测结构的选择」无关。**

  **这是一个**强的稳健性陈述** ——
  意味着下游可以在任意可测结构组合下使用逐点判据，
  不必担心「换 σ-代数会破坏等价」。 -/
theorem kernel_pointwise_robust {α β γ : Type*}
    [MeasurableSpace ((α × β) × γ)]
    (m1 m2 : MeasurableSpace ((α × β) × γ))
    (κ : Kernel ((α × β) × γ) ((α × β) × γ)) (μ : Measure ((α × β) × γ)) :
    (Kernel.Indep m1 m2 κ μ ↔
      ∀ (t₁ t₂ : Set ((α × β) × γ)),
        MeasurableSet[m1] t₁ → MeasurableSet[m2] t₂ →
        ∀ᵐ a ∂μ, (κ a) (t₁ ∩ t₂) = (κ a) t₁ * (κ a) t₂) :=
  kernel_indep_iff_pointwise_any m1 m2 κ μ

end BridgeNS

/-! ---------------------------------------------------------------------------
  §2  N 元：集合 ← 有限，与纤维积分
  --------------------------------------------------------------------------- -/

namespace NaryNS

open MeasureTheory
open FateV2.Modeling.GenN

/-- ⭐⭐⭐ **坐标集只依赖有限代表；纤维上的常数积分退化为乘法**。

1. **有限代表**：`coordSet i S = coordSet i (S.toFinite.toFinset ↑)`；
2. **纤维积分**：若 `g` 在 `fiberN z` 上恒为 `c`，则
   `∫_{fiberN z} g ∂μ = μ.real (fiberN z) * c`。

**为什么第 1 条是「集合 vs 有限集」的**桥接引理**：
  下游用**有限集**算，但陈述里用**集合**。
  这条说明两者给出**同一个**坐标集 —— 于是可以自由切换。

**第 2 条是 N 元桥的技术核心**：
  N 元桥需要计算「纤维上的条件期望」。
  条件期望在**纤维内**恰好是**平均值** ——
  若函数在纤维上取常值 `c`，平均值就是 `c`，
  于是积分退化为 `测度 × c`。

  **«纤维内常值 ⟹ 条件期望是常数» 是 N 元桥的技术核心。**

  这与第 208 轮 `NaryTrim` 的「点 → 纤维」是**同一条线的两端**：
  - `NaryTrim`：`trim` 把点变成纤维（**测度层**）；
  - 本轮：纤维上积分退化为乘法（**积分层**）。
  **两轮合起来才完成「纤维化」的完整图景。** -/
theorem nary_coordset_and_fiber_integral {ι : Type*} {fam : ι → Type*}
    [∀ i, Fintype (fam i)]
    {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] (i : ι) (S : Set (fam i))
    [MeasurableSpace ((∀ i, fam i) × γ)] [MeasurableSingletonClass ((∀ i, fam i) × γ)]
    (μ : Measure ((∀ i, fam i) × γ))
    (hsnd : Measurable (fun w : (∀ i, fam i) × γ => w.2))
    (g : (∀ i, fam i) × γ → ℝ) (z : γ) (c : ℝ)
    (hconst : ∀ w ∈ fiberN z, g w = c) :
    ((coordSet i S : Set ((∀ i, fam i) × γ))
        = coordSet i (((S.toFinite).toFinset : Finset (fam i)) : Set (fam i))
      ∧ (∫ w in (fiberN z), g w ∂μ = μ.real (fiberN z) * c)) :=
  ⟨coordSet_set_eq_coordSet_finite i S,
   setIntegral_fiberN_const μ hsnd g z c hconst⟩

end NaryNS

/-! ---------------------------------------------------------------------------
  §3  后门分离的数值推出
  --------------------------------------------------------------------------- -/

namespace BackdoorNS

open FateV2.Predict
open FateV2.Modeling
open FateV2.Predict.SetupXMY
open FateV2.Predict.R259
open FateV2.Predict.R277
open FateV2.Predict.BackdoorSepNumeric

/-- ⭐⭐⭐ **后门分离的两条数值推出（路径约束 + 邻接特化）**。

`BackdoorSep S x y W` 下：
1. 任意从 `x` 到 `y` 的道德图路径（端点 + 相邻步），存在**中间点**在 `W \ {x}`；
2. 若 `x` 与 `y` **直接相邻**，则 `W` 中必有**非 `x`** 的点。

**为什么邻接情形（第 2 条）是一个精致的技术点**：
  相邻时 `x`–`y` 的最短路径**只有一条直接边**，**没有中间点**。
  而第 1 条却要求中间点在 `W` 里。

  源文件的构造取 `n = 1`，用 `w 0 = x`、`w 1 = y` 这个**两端点**路径 ——
  再对 `∃ i, w i ∈ W \ {x}` 取 `i = 0` 或 `i = 1`：
  由于 `w 0 = x` 被 `\ {x}` 排除，只能 `w 1 = y ∈ W`，且 `y ≠ x`。

  **«用端点路径 + 集合差强制出非端点的拦截点» 是一个精致的构造。** -/
theorem backdoor_paths_and_adjacency (S : BackdoorSetup)
    (x : S.X) (y : S.Y) (W : Set (Vert S)) (h : BackdoorSep S x y W)
    (hadj : moralGraph S (Vert.x x) (Vert.y y)) :
    ((∀ (n : Nat) (w : Fin (n + 1) → Vert S),
        w 0 = Vert.x x → w ⟨n, Nat.lt_succ_self n⟩ = Vert.y y →
        (∀ i : Fin n, moralGraph S (w i.castSucc) (w i.succ)
          ∨ moralGraph S (w i.succ) (w i.castSucc)) →
        ∃ i, w i ∈ W \ {Vert.x x})
      ∧ (∃ w ∈ W, w ≠ Vert.x x)) :=
  ⟨backdoorSep_paths S x y W h, x_y_adj_blocked S x y W h hadj⟩
end BackdoorNS

/-! ---------------------------------------------------------------------------
  §4  团不跨：否定形式与蕴含形式
  --------------------------------------------------------------------------- -/

namespace CliqueNS

open FateV2.Modeling
open FateV2.Predict.CliqueDecompositionGenuine
open FateV2.Predict.SeparationDecomposition
open FateV2.Modeling.MoralGraphMarkov

/-- ⭐⭐⭐ **团不跨 `A`/`B`：否定形式与蕴含形式（同一事实的两种表述）**。

1. **否定存在**：`¬ ∃ u ∈ C, u ∈ A ∧ ∃ v ∈ C, v ∈ B`；
2. **蕴含否定**：`C ∩ A` 非空 ⟹ `C ∩ B` **必空**。

**为什么两条是同一事实但各有用途**：
  - **否定形式**：适合直接 `exfalso`（已知存在跨界的 `u, v`）；
  - **蕴含形式**：适合在**已知** `C ∩ A` 非空时**排除** `B`。

  **«同一事实的否定形式与蕴含形式各有用途»** ——
  下游按「已知什么」选择合适的形式。

**为什么「团不跨」是团分解的正确性前提**：
  团分解要求**每个团完全落在一侧**（`A` 内、`B` 内、或 `S` 内）。
  若某团**同时**接触 `A` 与 `B`，它就会**跨过**分离集 `S` ——
  而那违反 `USeparated`。

  **«团不跨 ⟹ 分解可行» 是团分解证明的第一步。** -/
theorem clique_does_not_cross {V : Type} [DecidableEq V] [Fintype V] (adj : V → V → Prop)
    (S A B C : Set V)
    (hAS : ∀ a ∈ A, a ∉ S) (hBS : ∀ b ∈ B, b ∉ S)
    (hUS : USeparated adj S A B) (hcl : IsClique adj C) :
    ((¬ (∃ u ∈ C, u ∈ A ∧ ∃ v ∈ C, v ∈ B))
      ∧ ((C ∩ A).Nonempty → (C ∩ B).Nonempty → False)) :=
  ⟨clique_not_cross_A_B adj S A B C hAS hBS hUS hcl,
   fun hA hB => disjoint_of_clique_meets_A adj S A B C hAS hBS hUS hcl hA hB⟩

end CliqueNS

end SixModulesCapstone

end FateV2.Integration
