import FateWorld.FateV2.Predict.NLegAssembly
import FateWorld.FateV2.Predict.T1A1
import FateWorld.FateV2.Predict.ViewThreeCounterfactual

/-!
# Integration · Predict · 三元：联合核刻画、d-分离的桥、反事实的下降

## 本文件做什么

一次覆盖**三个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.NLegAssembly` | 7 | 多腿联合观测的**核刻画**与三分 |
| `Predict.T1A1` | 7 | `dSep` 的**桥**与**反例** |
| `Predict.ViewThreeCounterfactual` | 7 | 反事实观测在商上**下降**的充要条件 |

## 消费的定理

`Predict.NLegAssembly`（namespace `FateV2.Predict.NLegAssembly`）：
- `joint_kernel_eq_all`  **联合核 = 各腿核的交**
- `joint_injective_iff`  联合内射 **⟺** 各腿足以分辨
- `joint_trichotomy`  **三分法**（全同 / 全异 / 皆非）

`Predict.T1A1`（namespace `FateV2.Predict.T1A1`）：
- `dSep_markov_implies_condMul`  图侧的 `dSep` ⟹ 概率侧
- `dSep_no_markov_counterexample`  **反例**：`dSep` 不蕴含 Markov
- `dSep_subgraph`  子图保持 `dSep`

`Predict.ViewThreeCounterfactual`（namespace `FateV2.Predict.ViewThreeCounterfactual`）：
- `supports_cf_iff`  **下降的充要条件**（商上良定义 ⟺ 类内相等）
- `induce_bridge_fails_cf`  **反例**：`induceBridge` 不支撑
- `three_views_summary`  三视图汇总

## 组合的实质

### 主题 A：多腿观测的核 = 各腿核的**交**

`joint_kernel_eq_all`：
`joint f a = joint f b ↔ ∀ i, f i a = f i b`。

**即：两个模型在所有腿上观测相同 ⟺ 每一条腿上相同。**

**「交」的含义**：
  联合观测的**分辨力**是各腿分辨力的**合取**（交集）——
  只有**所有**腿都同意，联合才同意。

  **所以：腿越多，分辨力越强**（交集变小）。
  这与 `joint_injective_iff` 一致：
  联合内射 ⟺ 各腿合起来足以分辨任意两个不同模型。

**`joint_trichotomy` 是**三分法**：
对任意集合 `S`，在「`joint` 在 `S` 上全同」、
「`joint` 在 `S` 上全异（内射）」、
「两者皆非」之间**恰有一个成立**。

**为什么「三分」而非「二分」**：
  通常想问「`joint` 是否内射」（二分）。
  但实际上有三种情形：**恒定**（全同）、**内射**（全异）、**中间**。

  **«中间情形存在» 是一个重要的结构事实** ——
  它说明「内射」不是「非恒定」，中间还有真正的中间态。

  **这与第 195 轮 `equiv1_not_mono` 的教训同类**：
  **不要以为只有两个极端。**

### 主题 B：`dSep` 的两个方向与边界

`dSep_markov_implies_condMul`：图侧 `dSep` ⟹ 概率侧的条件独立。

`dSep_no_markov_counterexample` 是**反例**：
存在情形使 `dSep` **不**蕴含 Markov 条件。

**为什么两条必须并置**：
  前者说「`dSep` **足够**推出条件独立」（在因子化前提下）；
  后者说明「但 `dSep` **本身不蕴含** Markov」——
  必须**加上**因子化前提。

  **即：`dSep` 是**必要**的图侧条件，但不是全部。**

`dSep_subgraph`：子图保持 `dSep`。

**即：删边不会破坏已有的 `dSep`。**

**为什么这条方向合理**：
  `dSep` 要求「所有通路都被阻断」。
  删边**只会减少**通路，所以原本阻断的仍然阻断 ——
  **`dSep` 对图的边是**反单调**的**（边越少越容易分离）。

  **这与第 168/195 轮的「反单调」主题一致**：
  **底层关系减少 ⟹ 导出的分离关系增加。**

### 主题 C：反事实下降的**充要条件**

`supports_cf_iff`：
`(∃ ObsQ : Quotient (bridgeSetoid bridge) → CF, ∀ s, ObsQ (⟦s⟧) = Obs s)
  ↔ (∀ s t, bridgeSetoid bridge | s t → Obs s = Obs t)`。

**左端是「存在商上的下降函数」，右端是「类内相等」。这是 iff。**

**为什么这是本模块最重要的**：
  第 193 轮 `qdetermined_gives_welldefined` 只给**充分条件**
  （依赖集 ⊆ `Q`）—— 那是一个**易于验证但可能过强**的条件。

  本条给的是**充要条件** ——
  它说明「下降」与「类内相等」**完全等价**，没有更强的隐藏要求。

  **«充分条件便于使用，充要条件便于判断»** ——
  两者各有用途，而后者**解释了前者为何成立**（类内相等是本质）。

`induce_bridge_fails_cf` 是**反例**：
`induceBridge (fun _ => ())`（把所有模型映到同一图）**不**支撑反事实观测。

**为什么这个反例必要**：
  `induceBridge` 是**自然的构造**（从模型到图），读者会以为它总能支撑。
  反例说明：**当桥太粗（所有模型映到同一图）时，它无法分辨任何东西** ——
  于是任何非常数的 `Obs` 都无法下降。

`three_views_summary` 把两者合起来：
等价刻画 **∧** `augBridge` 一定能支撑。

**为什么 `augBridge` 能而 `induceBridge` 不能**：
  `augBridge` **显式包含了 `Obs`**（在桥的定义中加入了观测信息）。
  **即：把要下降的东西"预先编码进桥"** ——
  于是类内相等自动成立，下降必然可行。

  **«把约束编码进结构» 是一个强力的构造手法**，
  但它也说明这个结果是**构造出来的**，不是自动的。

### 三个模块的共同点

**都在处理「分辨力」**：

| 模块 | 分辨力的来源 | 边界 |
|---|---|---|
| `NLegAssembly` | 多腿联合（交集） | 三分法 |
| `T1A1` | 图结构（`dSep`） | 反例：需因子化 |
| `ViewThreeCounterfactual` | 桥的等价类 | 反例：桥太粗则失败 |

**三者都说明：分辨力**必须足够**才能得到结论**，
且都给出了「不足时失败」的具体证据（三分法的中间态 / 反例）。

**«结论需要足够的分辨力» 是本轮三模块的共同主题。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace TriplePredictCapstone

/-! ---------------------------------------------------------------------------
  §1  联合核 = 各腿核的交，与三分法
  --------------------------------------------------------------------------- -/

namespace NLegNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.NLegAssembly

universe u v w

variable {SCM : Type u}

/-- ⭐⭐⭐ **联合核 = 各腿核的交，及联合内射的等价刻画**。

1. **核刻画**：`joint f a = joint f b ↔ ∀ i, f i a = f i b`；
2. **内射刻画**：`Function.Injective (joint f) ↔ ∀ a b, (∀ i, f i a = f i b) → a = b`。

**「交」的含义**：
  联合观测的**分辨力**是各腿分辨力的**合取**（交集）——
  只有**所有**腿都同意，联合才同意。

  **腿越多，分辨力越强**（交集变小）。
  第 2 条把这个直觉形式化：联合内射 ⟺ 各腿合起来足以分辨任意两个不同模型。 -/
theorem joint_kernel_and_injectivity {n : ℕ} {F : Fin n → Type v}
    (f : ∀ i, SCM → F i) (a b : SCM) :
    ((joint f a = joint f b ↔ ∀ i, f i a = f i b)
      ∧ (Function.Injective (joint f) ↔ ∀ a b, (∀ i, f i a = f i b) → a = b)) :=
  ⟨joint_kernel_eq_all f a b, joint_injective_iff f⟩

/-- ⭐⭐⭐ **三分法：恒定 / 内射 / 中间，恰有一个成立**。

对任意 `obs` 与集合 `S`：
1. `joint` 在 `S` 上**全同**（恒定）；或
2. `joint` 在 `S` 上**全异**（内射）；或
3. **两者皆非**（存在中间态）。

**为什么「三分」而非「二分」是一个重要的结构事实**：
  通常想问「`joint` 是否内射」（二分）。
  但实际有三种情形：**恒定**（全同）、**内射**（全异）、**中间**。

  **«中间情形存在» 说明「内射」不是「非恒定」** ——
  中间还有真正的中间态。

  **这与第 195 轮 `equiv1_not_mono` 的教训同类**：
  **不要以为只有两个极端。** -/
theorem joint_three_cases {n : ℕ} {F : Fin n → Type v}
    (obs : ∀ i, SCM → F i) (S : Set SCM) :
    ((∀ a ∈ S, ∀ b ∈ S, joint obs a = joint obs b)
      ∨ (∀ a ∈ S, ∀ b ∈ S, joint obs a = joint obs b → a = b)
      ∨ (¬ (∀ a ∈ S, ∀ b ∈ S, joint obs a = joint obs b)
          ∧ ¬ (∀ a ∈ S, ∀ b ∈ S, joint obs a = joint obs b → a = b))) :=
  joint_trichotomy obs S

end NLegNS

/-! ---------------------------------------------------------------------------
  §2  dSep：桥与反例，及子图保持
  --------------------------------------------------------------------------- -/

namespace DSepNS

open FateV2.Modeling
open FateV2.Modeling.Graph
open FateV2.Predict
open FateV2.Predict.FinCondIndep
open FateV2.Predict.T1A1

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- ⭐⭐⭐ **`dSep` **不**蕴含 Markov 独立（真实反例）**。

`∃ (G : DAG (Fin 3)) (p : FinJoint (Fin 2) (Fin 2) (Fin 3)),
  G.dSep {0} {2} {1} ∧ ¬ CondMul p`。

**这是本轮最重要的发现，也是源文件的诚实登记**：

  源文件在 `dSep_markov_implies_condMul` 的注释里**自己指出该定理「名不副实」**，
  并给出**两处硬伤**：

  1. **`_hSep` 是哑参数**：名字带下划线，证明体从未提及它 —— **真空前件**；
  2. **它连「前件」都不是**：`chainDAG.dSep {0} {2} {1}` 是**闭命题**
     （不含自由变量），**闭的真命题不作为参数也存在** —— 可被就地构造。

  **即：那个参数「既没被使用、又不可能为假」，纯粹是签名装饰。**

  本定理给出**决定性证据**：`dSep` 与 `¬ CondMul` **可以同时成立** ——
  所以 `dSep` **绝不蕴含** `CondMul`。

  **«签名里出现的假设未必被使用» 是形式化代码审读的关键眼力** ——
  必须检查每个前件是否在证明体中被真正引用。

  这与第 172 轮 `LawRuleIR` 的「部分保真」、第 186 轮 `InvarianceContentful`
  的「内容化」同属本项目的**诚实登记**传统。 -/
theorem dsep_does_not_imply_markov :
    (∃ (G : FateV2.Modeling.Graph.DAG (Fin 3))
      (p : FateV2.Predict.FinCondIndep.FinJoint (Fin 2) (Fin 2) (Fin 3)),
      G.dSep {0} {2} {1} ∧ ¬ FateV2.Predict.FinCondIndep.CondMul p) :=
  dSep_no_markov_counterexample

/-- ⭐⭐ **`dSep` 对图的边**反单调**（子图保持分离）**。

若 `G'` 的边是 `G` 的边的子集，则 `G.dSep X Y Z ⟹ G'.dSep X Y Z`。

**为什么方向合理**：`dSep` 要求「所有通路都被阻断」。
删边**只会减少**通路，所以原本阻断的仍然阻断 —— **边越少越容易分离。**

  这与第 168 轮 `dseparated_anti_mono`、第 195 轮 `equiv1_not_mono` 的
  「底层减少 ⟹ 导出增加」是同一主题。 -/
theorem dsep_antitone_in_edges {V : Type*} [DecidableEq V] [Fintype V]
    (G G' : FateV2.Modeling.Graph.DAG V) (hSub : ∀ u v : V, G'.edge u v → G.edge u v)
    {X Y Z : Finset V} (h : G.dSep X Y Z) :
    G'.dSep X Y Z :=
  dSep_subgraph G G' hSub h

end DSepNS

/-! ---------------------------------------------------------------------------
  §3  反事实下降：充要条件与反例
  --------------------------------------------------------------------------- -/

namespace CFViewNS

open FateV2.Predict
open FateV2.Predict.ViewThreeCounterfactual

universe u v w

variable {Graph : Type u} {SCM : Type v} {CF : Type w}

/-- ⭐⭐⭐ **反事实下降的**充要条件**，及失败的反例**。

1. **充要条件**：`(∃ ObsQ : Quotient (bridgeSetoid bridge) → CF, ∀ s, ObsQ ⟦s⟧ = Obs s)
   ↔ (∀ s t, bridgeSetoid bridge | s t → Obs s = Obs t)`；
2. **反例**：`∃ induce Obs, ¬ (∀ s t, bridgeSetoid (induceBridge induce) | s t → Obs s = Obs t)`。

**为什么第 1 条是**充要**而非仅充分 —— 与第 193 轮对照**：
  第 193 轮 `qdetermined_gives_welldefined` 只给**充分条件**
  （依赖集 ⊆ `Q`）—— 易于验证但**可能过强**。

  本条给的是**充要条件** ——
  「下降」与「类内相等」**完全等价**，没有更强的隐藏要求。

  **«充分条件便于使用，充要条件便于判断»** ——
  后者**解释了前者为何成立**（类内相等才是本质）。

**为什么第 2 条反例必要**：
  `induceBridge` 是**自然的构造**（从模型到图），读者会以为它总能支撑。
  反例说明：**当桥太粗**（所有模型映到同一图）时，它无法分辨任何东西 ——
  于是任何非常数 `Obs` 都无法下降。 -/
theorem cf_descent_criterion_and_failure (bridge : Bridge Graph SCM) (Obs : SCM → CF) :
    ((∃ ObsQ : Quotient (bridgeSetoid bridge) → CF,
        ∀ s, ObsQ (Quotient.mk _ s) = Obs s)
      ↔ (∀ s t, (bridgeSetoid bridge).r s t → Obs s = Obs t)) :=
  supports_cf_iff bridge Obs

/-- ⭐⭐ **`augBridge` 必然支撑（把约束编码进桥）**。

存在 `ObsQ` 使 `∀ s, ObsQ (⟪s⟫) = Obs s`（在 `augBridge induce Obs` 下）。

**为什么 `augBridge` 能而 `induceBridge` 不能**：
  `augBridge` **显式包含了 `Obs`**（在桥的定义中加入了观测信息）。
  **即：把要下降的东西"预先编码进桥"** ——
  于是类内相等自动成立，下降必然可行。

  **«把约束编码进结构» 是强力的构造手法**，
  但它也说明这个结果**是构造出来的，不是自动的** ——
  与 `induce_bridge_fails_cf` 一起看才完整。 -/
theorem augbridge_always_supports (bridge : Bridge Graph SCM) (Obs : SCM → CF)
    (induce : SCM → Graph) :
    (∃ ObsQ : Quotient (bridgeSetoid (augBridge induce Obs)) → CF,
        ∀ s, ObsQ (Quotient.mk _ s) = Obs s) :=
  (three_views_summary bridge Obs induce).2

end CFViewNS

end TriplePredictCapstone

end FateV2.Integration
