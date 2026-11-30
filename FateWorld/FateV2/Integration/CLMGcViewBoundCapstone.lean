import FateWorld.FateV2.Predict.SolutionCLMGcCounterexample
import FateWorld.FateV2.Predict.ViewOneCounterfactual
import FateWorld.FateV2.Error.ErrorBoundChainConsumer

/-!
# Integration · Predict/Error · 一个失败的分离律、一个必然丢信息的视图、一个保决策的预算

## 本文件做什么

一次覆盖**三个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.SolutionCLMGcCounterexample` | 6 | 具体 `mass` 值 + **LGMC 分离律失败** |
| `Predict.ViewOneCounterfactual` | 6 | 视图一：**必然给出集合**（而非点值） |
| `Error.ErrorBoundChainConsumer` | 5 | 链预算**保分类** |

## 消费的定理

`Predict.SolutionCLMGcCounterexample`（namespace `FateV2.Predict.GapCE`）：
- `m0` / `m2` / `mempty` / `m02`  撞子例的**具体 `mass` 值**
- `lmgc_fails_at_0`  **LGMC 律在此失败**（数值反例）

`Predict.ViewOneCounterfactual`（namespace `FateV2.Predict.ViewOneCounterfactual`）：
- `pointValuedCF_iff_obs_const`  **点值 ⟺ 观测在纤维上恒定**
- `view1_vs_view3`  视图一与视图三的对照
- `view1_always_gives_set`  视图一**总是**给集合（**`rfl`**）

`Error.ErrorBoundChainConsumer`（namespace `FateV2.Error.ErrorBoundChainConsumer`）：
- `chain_budget_preserves_classification`  链预算**保分类**
- `chain_budget_classifier_stable`  **函数层面**稳定
- `unit_transfer_bound_sixteenth`  `K = 1/16` 的转移界

## 组合的实质

### 主题 A：一个具体的数值反例 —— 分离律失败

`lmgc_fails_at_0` 是一条**数值不等式**：
`mass {0} · mass {2} ≠ mass ∅ · mass {0,2}`（在 `colliderP` 上，`x = false`）。

**它不是「存在反例」的抽象陈述，而是**逐项算出**的具体值。**

  四个 `mass` 值（`m0`、`m2`、`mempty`、`m02`）都**单独给出**，
  然后 `rw` 四条等式即得。

**为什么「具体数值」比「存在反例」强**：
  - 抽象反例说「某处失败」，读者**不能验证**；
  - 具体数值给出**可复算**的证据 —— 下游可逐项核对。

  **这与第 179 轮 `BridgeThreeNode` 的撞子反例是同一主题的**数值版**：
  那里给「撞子满足 `Factorizes` 但 `CondMul` 失败」的结构论证；
  这里给出**同样的撞子**在**具体数值**上的失败证据。

  **两者互补：结构论证说明「为什么」，数值论证说明「多少个」*。

**`lmgc_fails_at_0` 的命名也值得注意**：
  `_at_0` 指明失败发生在**特定条件**（条件集 `{0}`）——
  不是「处处失败」，而是「此处失败」。
  **精确到位置**是这类反例的价值所在。

### 主题 B：视图一**必然**给集合，点值需要额外条件

`view1_always_gives_set`：`cfSetObs bridge Obs g = Obs '' bridge g`（**`rfl`**）。

**即：视图一的输出**按定义就是**像集**（集合），不可能是点值。**

`pointValuedCF_iff_obs_const`：
`PointValuedCF bridge Obs g ↔ ∃ c, cfSetObs bridge Obs g = {c}`
（需 `(bridge g).Nonempty`）。

**即：视图一给出点值 ⟺ 观测在纤维 `bridge g` 上恒定。**

**两条合起来是本轮一个重要的结构性结论**：

  | 事实 | 说明 |
  |---|---|
  | 视图一**总是**集合 | 定义使然（`rfl`） |
  | 点值**需要**观测恒定 | 否则集合有多个元素 |

  **即：视图一**在定义上就**丢掉了「点值性」** ——
  要拿点值必须额外证明观测恒定。

  **这与第 192 轮 `Observation` 的 `lossless_no_information` /
  第 195 轮 `equiv1_not_mono` 同族**：
  **某个表示形式的信息损失是**结构性的**，不是实现缺陷。**

`view1_vs_view3` 是两者的对照：
`fiber bridge g = bridge g`（视图一保留**全部**纤维）
`∧ ∀ c, c ∈ cfSetObs … ↔ ∃ s ∈ bridge g, Obs s = c`。

**即：视图一不压缩纤维**（`fiber = bridge`）——
这解释了为什么它给集合而非点值。

### 主题 C：链预算**保分类** —— 误差的「无害」条件

`chain_budget_preserves_classification`：
在 `0 < |s|`、`|δ| ≤ B.total`、`2·B.total < |s|` 下，`sgn (s+δ) = sgn s`。

**关键条件是第三个：`2·B.total < |s|`。**

**为什么需要「2 倍」这个因子**：
  `|δ| ≤ B.total` 保证扰动幅度**不超过** `B.total`；
  但要让**符号不变**，扰动必须**小于**到零的距离（`|s|`），
  且由于符号在 `0` 两侧对称，安全界是 `|s|/2`。

  **即：`2·B.total < |s|` 等价于 `B.total < |s|/2`** ——
  扰动小于「到零距离的一半」，符号必不变。

  **«2 倍因子来自对称性» 是一个常被忽略但精确的细节。**

`chain_budget_classifier_stable` 把它**逐点化到函数层**：
若对**每一点** `x` 都有 `0 < |f x|`、`|δ x| ≤ ε x`、`2·ε x < |f x|`，
则**整个函数** `fun x => sgn (f x + δ x) = fun x => sgn (f x)`。

**即：逐点条件 ⟹ 函数相等（`funext` 级）。**

  **这与第 185 轮 `PointwiseUnivCapstone` 的「全称 ⟹ 逐点 ⟹ 函数相等」
  是同一主题**：**函数的等式可以逐点建立，但需要每点都有条件。**

`unit_transfer_bound_sixteenth` 是**几何侧的实例**：
`K = 1/16` 时转移界 `≤ √(1/8)`。

**即：抽象常数 `K` 被**代入具体值**并算出闭式界。**

  **这与第 202 轮 `GridGeometry` 的「翻倍减半」同族**：
  **把参数代入得到可用的具体数值，是「论文里的常数」变成「可检查的定理」的关键一步。**

### 三个模块的共同点

**都在处理「某个表示/界的信息损失或保证」**：

| 模块 | 表示 | 结论 |
|---|---|---|
| `SolutionCLMGcCounterexample` | 分离律 | **失败**（具体数值） |
| `ViewOneCounterfactual` | 视图一 | **必然**给集合（丢点值） |
| `ErrorBoundChainConsumer` | 链预算 | **保证**分类（有 2 倍条件） |

**三者都有精确的「条件 / 失败位置」**：
- 数值反例指明**在哪里**失败；
- 视图指明**为什么**丢信息（定义使然）；
- 预算指明**多大**扰动是安全的（`2·B.total < |s|`）。

**«精确到位置 / 原因 / 阈值» 是本轮三模块的共同品质。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CLMGcViewBoundCapstone

/-! ---------------------------------------------------------------------------
  §1  具体数值反例：LGMC 分离律失败
  --------------------------------------------------------------------------- -/

namespace CENS

open FateV2.Modeling
open Finset FateV2.Error FateV2.Predict.DAGFactorization
open FateV2.Modeling.Graph
open FateV2.Predict.GapCE

/-- ⭐⭐⭐ **LGMC 分离律在 `x = false` 处失败（四个 `mass` 值具体给出的数值反例）**。

`mass {0} · mass {2} ≠ mass ∅ · mass {0,2}`（在 `colliderP` 上）。

**为什么「具体数值」比「存在反例」强**：
  - 抽象反例说「某处失败」，读者**不能验证**；
  - 具体数值给出**可复算**的证据 —— 下游可逐项核对四个值。

  这与第 179 轮 `BridgeThreeNode` 的撞子反例是同一主题的**数值版**：
  那里给结构论证（撞子满足因子化但 `CondMul` 失败）；
  这里给**同样的撞子**在**具体数值**上的失败证据。
  **两者互补：结构论证说明「为什么」，数值论证说明「多少个」。**

  **`_at_0` 这个命名指明失败发生在**特定条件集**（`{0}`）——
  不是「处处失败」，而是「此处失败」。精确到位置是这类反例的价值所在。** -/
theorem lmgc_fails_concretely :
    (mass ({(0 : Fin 3)} : Finset (Fin 3))
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool)) (fun _ : Fin 3 => false) *
    mass ({2} : Finset (Fin 3))
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool)) (fun _ : Fin 3 => false) ≠
    mass (∅ : Finset (Fin 3))
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool)) (fun _ : Fin 3 => false) *
    mass ({0, 2} : Finset (Fin 3))
      (FateV2.Predict.ThreeNodeFactorizes.colliderP (α := Bool)) (fun _ : Fin 3 => false)) :=
  lmgc_fails_at_0

end CENS

/-! ---------------------------------------------------------------------------
  §2  视图一：必然给集合，点值需观测恒定
  --------------------------------------------------------------------------- -/

namespace ViewOneNS

open FateV2.Predict
open FateV2.Predict.ViewOneCounterfactual

universe u v w

variable {Graph : Type u} {SCM : Type v} {CF : Type w}

/-- ⭐⭐⭐ **视图一**必然**给集合（`rfl`），点值需观测恒定**。

1. **总是集合**：`cfSetObs bridge Obs g = Obs '' bridge g`（`rfl`）；
2. **点值刻画**：`PointValuedCF bridge Obs g ↔ ∃ c, cfSetObs bridge Obs g = {c}`
   （需 `(bridge g).Nonempty`）。

**两条合起来的结构性结论**：
  | 事实 | 说明 |
  |---|---|
  | 视图一**总是**集合 | 定义使然（`rfl`） |
  | 点值**需要**观测恒定 | 否则集合有多个元素 |

  **即：视图一在**定义上**就丢掉了「点值性」** ——
  要拿点值必须额外证明观测恒定。

  这与第 192 轮 `Observation` 的信息损失、第 195 轮 `equiv1_not_mono`
  同族：**某个表示形式的信息损失是**结构性的**，不是实现缺陷。** -/
theorem view1_always_set_and_pointvalued_criterion (bridge : Bridge Graph SCM)
    (Obs : ObsFun SCM CF) (g : Graph) (hne : (bridge g).Nonempty) :
    ((cfSetObs bridge Obs g = Obs '' bridge g)
      ∧ (PointValuedCF bridge Obs g ↔ ∃ c : CF, cfSetObs bridge Obs g = {c})) :=
  ⟨view1_always_gives_set bridge Obs g, pointValuedCF_iff_obs_const bridge Obs g hne⟩

/-- ⭐⭐ **视图一不压缩纤维（与视图三的对照）**。

`fiber bridge g = bridge g` **∧**
`∀ c, c ∈ cfSetObs bridge Obs g ↔ ∃ s ∈ bridge g, Obs s = c`。

**「纤维 = 原集」解释了为什么视图一给集合而非点值**：
  它**保留全部**纤维成员，于是像集一般有多个元素。

  **与视图三的差别在于是否「压缩纤维」** ——
  视图三会按等价类归并，视图一不会。 -/
theorem view1_keeps_full_fiber (bridge : Bridge Graph SCM) (Obs : ObsFun SCM CF)
    (g : Graph) :
    ((fiber bridge g = bridge g)
      ∧ (∀ c : CF, c ∈ cfSetObs bridge Obs g ↔ ∃ s ∈ bridge g, Obs s = c)) :=
  view1_vs_view3 bridge Obs g

end ViewOneNS

/-! ---------------------------------------------------------------------------
  §3  链预算：保分类的 2 倍条件
  --------------------------------------------------------------------------- -/

namespace BoundNS

open FateV2.Error
open FateV2.Modeling
open FateV2.Predict
open FateV2.Model
open FateV2.Error.ErrorBoundChainConsumer
open FateV2.Error.R253ErrorBound
open FateV2.Error.ChainErrorBudget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ⭐⭐⭐ **预算保分类：2 倍因子来自对称性，且逐点条件推出函数相等**。

1. **单点**：`0 < |s|`、`|δ| ≤ B.total`、`2·B.total < |s|` ⟹ `sgn (s+δ) = sgn s`；
2. **函数层**：若逐点满足上述三条件，则 `fun x => sgn (f x + δ x) = fun x => sgn (f x)`。

**为什么需要「2 倍」这个因子**：
  `|δ| ≤ B.total` 保证扰动幅度不超过 `B.total`；
  但要让**符号不变**，扰动必须小于到零的距离且**两侧对称** ——
  安全界是 `|s|/2`。

  **即：`2·B.total < |s|` 等价于 `B.total < |s|/2`** ——
  扰动小于「到零距离的一半」，符号必不变。

  **«2 倍因子来自对称性» 是一个常被忽略但精确的细节。**

**第 2 条把它逐点化到函数层**：
  **与第 185 轮 `PointwiseUnivCapstone` 的「全称 ⟹ 逐点 ⟹ 函数相等」
  是同一主题** —— **函数的等式可以逐点建立，但需要每点都有条件。** -/
theorem budget_preserves_classification (B : ChainBudget) {s δ : ℝ}
    (hm : 0 < |s|) (hδ : |δ| ≤ B.total) (h2 : 2 * B.total < |s|) :
    (sgn (s + δ) = sgn s) :=
  chain_budget_preserves_classification B hm hδ h2

/-- ⭐⭐⭐ **函数层的稳定，及 `K = 1/16` 的具体转移界**。

1. **函数稳定**：逐点三条件下，`fun x => sgn (f x + δ x) = fun x => sgn (f x)`；
2. **具体界**：`K = 1/16` 时 `‖u/‖u‖ - v/‖v‖‖ ≤ √(1/8)`（需余弦 ≥ `1 - 1/16`）。

**为什么第 2 条值得单列**：
  它把**抽象常数 `K`** 代入具体值并算出**闭式界**。

  **这与第 202 轮 `GridGeometry` 的「翻倍减半」同族**：
  **把参数代入得到可用的具体数值，是「论文里的常数」变成
  「可检查的定理」的关键一步。** -/
theorem classifier_stable_and_concrete_bound {X : Type*} (f δ ε : X → ℝ)
    (hm : ∀ x, 0 < |f x|) (hδ : ∀ x, |δ x| ≤ ε x) (h2 : ∀ x, 2 * ε x < |f x|)
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcos : inner ℝ u v / (‖u‖ * ‖v‖) ≥ 1 - (1/16 : ℝ)) :
    ((fun x => sgn (f x + δ x)) = fun x => sgn (f x))
      ∧ (‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ Real.sqrt (1/8)) :=
  ⟨chain_budget_classifier_stable f δ ε hm hδ h2,
   unit_transfer_bound_sixteenth u v hu hv hcos⟩

end BoundNS

end CLMGcViewBoundCapstone

end FateV2.Integration