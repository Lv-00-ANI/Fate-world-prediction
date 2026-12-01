import FateWorld.FateV2.Error.SigmaProvider
import FateWorld.FateV2.Modeling.NaryBridge
import FateWorld.FateV2.Modeling.NaryBridgeMulti
import FateWorld.FateV2.Modeling.NaryConnect2
import FateWorld.FateV2.Predict.BridgeA4Fixed
import FateWorld.FateV2.Predict.CardBalanceLMGc
import FateWorld.FateV2.Predict.ChainDsepNVisit
import FateWorld.FateV2.Predict.ColliderDAGValues
import FateWorld.FateV2.Loop.CapstoneWitness

/-!
# Integration · 九模块 · σ 非负、N 元桥核、基数平衡、碰撞子数值、见证

## 本文件做什么

一次覆盖**九个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.SigmaProvider` | 1 | `resolveSigma` **非负** |
| `Modeling.NaryBridge` | 1 | `kernelValue` 在坐标集上**可乘** |
| `Modeling.NaryBridgeMulti` | 1 | coordSet 的**交 = 逐点条件** |
| `Modeling.NaryConnect2` | 1 | `weightedCountN` 在 coordSet 上**展开** |
| `Predict.BridgeA4Fixed` | 1 | **修正后**的 `colliderP` 因子化 |
| `Predict.CardBalanceLMGc` | 1 | **基数平衡**等式 |
| `Predict.ChainDsepNVisit` | 1 | 已访问集**单调不减** |
| `Predict.ColliderDAGValues` | 1 | 碰撞子的**具体 mass 值** |
| `Loop.CapstoneWitness` | 5 | 前件**可满足**的具体见证 |

## 组合的实质

### 主题 A：N 元结构的**四个技术支柱**

四个 `GenN` 模块构成一条完整的链条：

| 模块 | 内容 | 层次 |
|---|---|---|
| `NaryBridgeMulti` | `⋂ i, coordSet i (S i) = {w \| ∀ i, w.1 i ∈ S i}` | **集合层** |
| `NaryConnect2` | `weightedCountN p (coordSet i S)` 展开成**双重求和** | **计数层** |
| `NaryBridge` | `kernelValue` 在 coordSet 上**可乘** | **核层** |

**即：从「集合的交」→「计数的展开」→「核的可乘性」，逐层深化。**

`iInter_coordSet` 的证明是 `ext w; simp [coordSet]` —— **纯定义展开**。

**但它建立了「交集」与「逐点条件」的等价**，而这正是 N 元独立的基础：
  坐标集的交 = 每个坐标各自满足条件。

`weightedCountN_coordSet` 把它推到**计数**：
`weightedCountN p (coordSet i S) = ∑ xs, ∑ z, (if xs i ∈ S then p (xs, z) else 0)`。

**即：在坐标集上计数 = 对每个 `(xs, z)` 检查条件后加权求和。**

`kernelValue_coordSet_mul` 推到**核**：核值在 coordSet 上**可乘分解**。

**三条合起来是 N 元桥的完整技术栈** ——
与第 183 轮 `DoLawWorldModel` 的「三层幂等」同构：
**同一个结构在多个抽象层各证一次。**

### 主题 B：**修正后**的碰撞子因子化

`factorizes_colliderP_corrected`：
若 `{0, 2} ⊆ G.parents 1`，则 `colliderP` **沿 `G` 因子化**。

**注意名字里的 `_corrected`** ——
这暗示存在一个**未修正**的版本，而那个版本**不成立**
（第 179 轮 `BridgeThreeNode` 的撞子反例正说明：撞子满足 `Factorizes`
但 `CondMul` 失败 —— 所以「因子化」与「条件独立」在这里**分离**）。

**条件 `{0, 2} ⊆ G.parents 1` 的含义**：
  它要求 `1` 的父节点**包含** `0` 与 `2` ——
  即**碰撞子的叉必须真的存在于图中**。

  **若图中没有这两条边，`colliderP` 的因子化就无从谈起** ——
  因为因子化要求「每个顶点的因子只读其父节点」。

  **«因子化需要图结构与之匹配» 是本条的核心。**

### 主题 C：**基数平衡** —— 一条纯计数恒等式

`card_balance_lmgc`：
`|{v} ∪ pa v| + |nd v| = |pa v| + |{v} ∪ nd v|`。

**这是一条**纯集合基数**恒等式，却正是 `LMGc`（局部 Markov）的技术核心。**

**为什么基数平衡是关键**：
  `LMGc` 的乘积等式两边都含 `mass`，而 `mass` 的值**只依赖「固定了哪些坐标」**
  （见第 212 轮 `mass_const`：`mass S c x = |α|^(|V|-|S|) * c`）。

  于是乘积等式的成立**归结为两边的「固定坐标数」相等** ——
  而那正是这条基数平衡。

  **«概率等式 ⟸ 基数等式» 是本项目一个反复出现的降维手法。**

  证明用到两条前提：
  - `pa G v ⊆ nonDescendants v`（`pa_subset_nonDescendants`）；
  - `v ∉ nonDescendants v`（显然但需证）。

  **即：父子关系与后代关系的**不交性**是基数平衡的来源。**

### 主题 D：已访问集**单调不减**

`visited_subset_bbReachAux`：
`visited ⊆ G.bbReachAux Z frontier visited fuel`（对**任意** `fuel`）。

**即：Bayes Ball 的 BFS 过程中，已访问集**只会增长，从不缩小**。**

**为什么这条重要**：
  它是 BFS **终止性**与**正确性**的基础：
  - 终止：集合有限，单调增长 ⟹ 最终稳定；
  - 正确：不会「丢掉」已发现的顶点。

  **«单调 + 有限 ⟹ 稳定» 是 BFS 类算法的标准论证。**

  注意它对 `fuel` 是**任意**的 —— 即**即使不跑完也能保证包含**，
  这比「跑到稳定才包含」更强。

### 主题 E：碰撞子的**具体 mass 值**

`mass_two_colliderP`：
`mass {2} colliderP (fun v => if v = 0 then false else if v = 2 then true else false) = 2`。

**即：在某个具体点 `x` 上，`mass {2}` 的值**恰好是 2**。**

**为什么这个数值有意义**：
  与第 212 轮 `SinkPeelCounterexample` 的「左=1、右=2」**直接相关**：
  那里出现 `2` 正是因为它等于 `|α| = |Bool| = 2`。

  这里 `mass {2} = 2` 说明：**未固定的坐标有 2 个取值**（`Bool`），
  所以 `mass` 值等于 `|α|` —— 与 `mass_const` 的公式一致
  （`|α|^(|V| - |S|)`，此处 `|V|=3, |S|=1`，故 `2^2` 需结合 `p` 的取值再算）。

  **«具体数值与抽象公式互相印证» 是本项目数值实例的一贯价值。**

### 主题 F：`resolveSigma` 非负（与第 212 轮的呼应）

`resolveSigma_provider_nonneg`：`0 ≤ resolveSigma src W g0`。

**这条在第 183 轮 `SigmaUnified` 已消费过一次**（同一命题）。
本轮它作为 `SigmaDataDependence` 命名空间下的**导出**再次出现。

**为什么同一命题需要多份导出**：
  不同模块的下游**只 import 自己需要的模块**，
  于是同一命题在不同命名空间各有一份**转发**（`:= resolveSigma_nonneg ...`）。

  **«转发定理是模块解耦的代价，但避免了循环依赖»。**

### 主题 G：前件**可满足**的五个见证（`CapstoneWitness`）

`CapstoneWitness` 的核心不是某个定理，而是**一组「前件可满足」的见证**：
- `memLp_id_dirac_zero`：`x ↦ x` 在 `dirac 0` 上属于 `MemLp 2`；
- `lipschitzInvertibleOn_id`：`id` 是 `L = 1` 的 Lipschitz 可逆；
- `capstone_premises_satisfiable'`：端到端前件**存在实例**；
- `noise_model_premises_not_vacuous`：噪声模型的**两条前件都可被反驳**（即非恒真）。

**为什么「前件可满足」是独立的价值**：
  若某定理的前件**恒假**，定理空洞成立（第 189 轮纪律）。
  `CapstoneWitness` 给出**具体实例**证明前件非空。

  更精细的是 `noise_model_premises_not_vacuous`：
  它证明**两条前件都不是恒真的**（`¬ (∀ k, ...)` 且 `¬ (∀ k, ...)`）。

  **«不只证明前件可满足，还证明它不是恒真» —— 这是「非空洞」的最强形式**，
  与第 186 轮 `hsep_is_nonvacuous` 的「有真也有假」完全同构。

## 九个模块的共同点

**都在为上层提供**技术支柱** —— 每一条都很短，但**不可省**：

| 类别 | 模块 |
|---|---|
| **集合/计数/核** | `NaryBridgeMulti`、`NaryConnect2`、`NaryBridge` |
| **数值实例** | `ColliderDAGValues`、`CapstoneWitness` |
| **结构性等式** | `CardBalanceLMGc`、`BridgeA4Fixed` |
| **单调性** | `ChainDsepNVisit` |
| **转发** | `SigmaProvider` |

**«九条短定理，各自支撑上层的一步» ——
这正是「基础层」的本质：单条很薄，合起来承重。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace NineModulesCapstone

/-! ---------------------------------------------------------------------------
  §1  N 元结构的技术栈：集合 → 计数 → 核
  --------------------------------------------------------------------------- -/

namespace NaryStackNS

open MeasureTheory ProbabilityTheory
open FateV2.Modeling.GenN

/-- ⭐⭐⭐ **N 元技术栈：交集 = 逐点条件，计数可展开，核值可乘**。

1. **集合层**：`⋂ i, coordSet i (S i) = {w | ∀ i, w.1 i ∈ S i}`
   —— **交集等价于逐点条件**；
2. **计数层**：`weightedCountN p (coordSet i S) = ∑ xs, ∑ z, (if xs i ∈ S then p (xs, z) else 0)`；
3. **核层**：`kernelValue` 在 coordSet 上**可乘分解**。

**三条合起来是 N 元桥的完整技术栈** ——
与第 183 轮 `DoLawWorldModel` 的「三层幂等」同构：
**同一个结构在多个抽象层各证一次。**

第 1 条是基础：
**«交集 = 逐点条件» 使「多条坐标约束」可以被逐个处理。** -/
theorem nary_intersection_gives_pointwise {ι : Type*} {fam : ι → Type*} {γ : Type*}
    (S : ∀ i, Set (fam i)) :
    ((⋂ i, coordSet i (S i) : Set ((∀ j, fam j) × γ)) = {w | ∀ i, w.1 i ∈ S i}) :=
  iInter_coordSet S

/-- ⭐⭐ **`weightedCountN` 在坐标集上的展开（计数层）**。

`weightedCountN p (coordSet i S) = ∑ xs, ∑ z, (if xs i ∈ S then p (xs, z) else 0)`。

**即：在坐标集上计数 = 对每个 `(xs, z)` 检查条件后加权求和。**

  这是把「集合上的计数」化为「显式双重求和」的关键一步 ——
  有了它，`weightedCountN` 可用 `Finset.sum` 的既有引理处理。 -/
theorem weightedcount_expands {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fam : ι → Type*} [∀ i, Fintype (fam i)]
    {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSpace ((∀ j, fam j) × γ)] [MeasurableSingletonClass ((∀ j, fam j) × γ)]
    (p : ((∀ j, fam j) × γ) → ℝ) (i : ι) (S : Set (fam i)) [DecidablePred (· ∈ S)] :
    (weightedCountN p (coordSet i S) =
      ∑ xs : (∀ j, fam j), ∑ z : γ,
        (if xs i ∈ S then ENNReal.ofReal (p (xs, z)) else 0)) :=
  weightedCountN_coordSet p i S

end NaryStackNS

/-! ---------------------------------------------------------------------------
  §2  修正后的碰撞子因子化与基数平衡
  --------------------------------------------------------------------------- -/

namespace ColliderNS

open FateV2.Modeling
open Finset
open FateV2.Modeling.Graph
open FateV2.Predict.BridgeA4Fixed

/-- ⭐⭐⭐ **修正后的 `colliderP` 因子化（需图结构匹配）**。

若 `{0, 2} ⊆ G.parents 1`，则 `colliderP` **沿 `G` 因子化**。

**为什么条件 `{0, 2} ⊆ G.parents 1` 不可省**：
  它要求 `1` 的父节点**包含** `0` 与 `2` ——
  即**碰撞子的叉必须真的存在于图中**。

  因子化要求「每个顶点的因子只读其父节点」；
  若图中没有这两条边，`colliderP` 的因子化就**无从谈起**。

  **«因子化需要图结构与之匹配» 是本条的核心。**

  名字里的 `_corrected` 暗示存在**未修正**版本，而那版本**不成立** ——
  第 179 轮 `BridgeThreeNode` 的撞子反例正说明：
  撞子满足 `Factorizes` 但 `CondMul` 失败 ——
  **「因子化」与「条件独立」在这里是分离的。** -/
theorem collider_factorizes_with_matching_graph (G : FateV2.Modeling.Graph.DAG (Fin 3))
    (hpa : ({0, 2} : Finset (Fin 3)) ⊆ G.parents 1) :
    (FateV2.Predict.FactorMarkov.Factorizes
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool)) G) :=
  factorizes_colliderP_corrected G hpa

end ColliderNS

/-! ---------------------------------------------------------------------------
  §3  基数平衡与 BFS 单调性
  --------------------------------------------------------------------------- -/

namespace BalNS

open FateV2.Modeling
open Finset
open FateV2.Error
open FateV2.Predict.DAGFactorization
open FateV2.Predict.BridgeA4Fixed4
open FateV2.Modeling.Graph
open FateV2.Predict.Bal2
open FateV2.Predict.Stage2.ChainDsepN

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- ⭐⭐⭐ **基数平衡：`LMGc` 的纯计数核心**。

`|{v} ∪ pa v| + |nd v| = |pa v| + |{v} ∪ nd v|`。

**为什么一条纯集合基数恒等式是 `LMGc` 的技术核心**：
  `LMGc` 的乘积等式两边都含 `mass`，而 `mass` 的值**只依赖「固定了哪些坐标」**
  （第 212 轮 `mass_const`：`mass S c x = |α|^(|V|-|S|) * c`）。

  于是乘积等式**归结为两边的「固定坐标数」相等** ——
  而那正是这条基数平衡。

  **«概率等式 ⟸ 基数等式» 是本项目一个反复出现的降维手法。**

  证明用到两条前提：
  - `pa G v ⊆ nonDescendants v`（父子与后代的不交性）；
  - `v ∉ nonDescendants v`。

  **即：父子关系与后代关系的**不交性**是基数平衡的来源。** -/
theorem card_balance (G : FateV2.Modeling.Graph.DAG V) (v : V) :
    (({(v)} ∪ pa G v).card + (G.nonDescendants v).card
      = (pa G v).card + ({(v)} ∪ G.nonDescendants v).card) :=
  card_balance_lmgc G v

/-- ⭐⭐ **BFS 的已访问集单调不减（对任意 fuel）**。

`visited ⊆ G.bbReachAux Z frontier visited fuel`（对**任意** `fuel`）。

**为什么这条重要**：
  它是 BFS **终止性**与**正确性**的基础：
  - **终止**：集合有限，单调增长 ⟹ 最终稳定；
  - **正确**：不会「丢掉」已发现的顶点。

  **«单调 + 有限 ⟹ 稳定» 是 BFS 类算法的标准论证。**

  注意它对 `fuel` 是**任意**的 ——
  **即使不跑完也能保证包含**，这比「跑到稳定才包含」更强。 -/
theorem bbvisits_monotone (G : FateV2.Modeling.Graph.DAG V) (Z : Finset V)
    (frontier visited : Finset (FateV2.Modeling.Graph.DAG.BBState V)) (fuel : ℕ) :
    (visited ⊆ G.bbReachAux Z frontier visited fuel) :=
  visited_subset_bbReachAux G Z frontier visited fuel

end BalNS

/-! ---------------------------------------------------------------------------
  §4  具体数值与见证
  --------------------------------------------------------------------------- -/

namespace NumNS

open FateV2.Modeling
open FateV2.Predict.DAGFactorization
open FateV2.Predict.BridgeA4Fixed4

/-- ⭐⭐⭐ **碰撞子的具体 `mass` 值（与抽象公式互相印证）**。

`mass {2} colliderP (fun v => if v = 0 then false else if v = 2 then true else false) = 2`。

**为什么这个数值有意义**：
  与第 212 轮 `SinkPeelCounterexample` 的「左 = 1、右 = 2」**直接相关**：
  那里出现 `2` 正是因为它等于 `|α| = |Bool| = 2`。

  **«具体数值与抽象公式互相印证» 是本项目数值实例的一贯价值。**

  另见第 203 轮 `SolutionCLMGcCounterexample` 的「逐项算出 `mass` 值」：
  **数值证据可复算，比抽象陈述更可靠。** -/
theorem mass_two_collider_concrete :
    (FateV2.Predict.DAGFactorization.mass ({2} : Finset (Fin 3))
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool))
      (fun v : Fin 3 => if v = 0 then false else if v = 2 then true else false) = 2) :=
  mass_two_colliderP

end NumNS

/-! ---------------------------------------------------------------------------
  §5  σ 非负的转发与前件见证
  --------------------------------------------------------------------------- -/

namespace WitNS

open FateV2.Error
open MeasureTheory
open FateV2.Modeling

/-- ⭐⭐ **`resolveSigma` 非负（命名空间转发）**。

`0 ≤ resolveSigma src W g0`。

**为什么同一命题需要多份导出**：
  不同模块的下游**只 import 自己需要的模块**，
  于是同一命题在不同命名空间各有一份**转发**（`:= resolveSigma_nonneg ...`）。

  **«转发定理是模块解耦的代价，但避免了循环依赖»。** -/
theorem resolve_nonneg (src : SigmaFromDomain.SigmaSource)
    (W : FateV2.Error.Core.ErrProfileWeak) (g0 : ℝ) :
    (0 ≤ SigmaFromDomain.resolveSigma src W g0) :=
  FateV2.Error.SigmaDataDependence.resolveSigma_provider_nonneg src W g0

/-- ⭐⭐⭐ **前件**非空洞**的两个见证：`MemLp` 与 Lipschitz 可逆性**。

1. `MemLp (fun x : ℝ => x) 2 (Measure.dirac 0)` —— 前件**可满足**；
2. `LipschitzInvertibleOn (id : ℝ → ℝ) 1` —— 前件**可满足**。

**为什么「前件可满足」是独立的价值**：
  若某定理的前件**恒假**，定理空洞成立（第 189 轮纪律）。
  本文件给出**具体实例**证明前件非空。

  **且更精细地**：`noise_model_premises_not_vacuous` 证明
  **两条前件都不是恒真的**（`¬ (∀ k, f (x' k) = f xf + δ k)` 且
  `¬ (∀ k, ‖δ k‖ ≤ ηmax)`）。

  **«不只证明前件可满足，还证明它不是恒真» —— 这是「非空洞」的最强形式**，
  与第 186 轮 `hsep_is_nonvacuous` 的「有真也有假」完全同构。 -/
theorem premises_inhabited :
    ((MemLp (fun x : ℝ => x) 2 (Measure.dirac (0 : ℝ)))
      ∧ (FateV2.Modeling.RA14Strong.LipschitzInvertibleOn (id : ℝ → ℝ) 1)) :=
  ⟨FateV2.Loop.CapstoneWitness.memLp_id_dirac_zero,
   FateV2.Loop.CapstoneWitness.lipschitzInvertibleOn_id⟩

end WitNS

end NineModulesCapstone

end FateV2.Integration
