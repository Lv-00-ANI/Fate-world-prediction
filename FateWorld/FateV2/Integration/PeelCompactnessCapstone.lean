import FateWorld.FateV2.Predict.BridgeView2Elimination
import FateWorld.FateV2.Rules.Compactness

/-!
# Integration · Predict/Rules · 汇点消元（peeling），有限背景下的紧致性

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.BridgeView2Elimination` | 11 | 汇点（sink）的**消元**与边缘常数 |
| `Rules.Compactness` | 11 | 有限对象背景下的**紧致性**及其反例 |

## 消费的定理

`Predict.BridgeView2Elimination`（namespace `FateV2.Predict.BridgeView2`）：
- `peel`  **剥皮**：把 `mass (univ \ {v}) ∏ φ` 拆成一个求和 × 其余乘积
- `sink_elim_law`  汇点消元：存在 `φ` 使上述分解成立
- `demo_factorizes`  具体 demo **满足** `FactorizesC`

`Rules.Compactness`（namespace `FateV2.Rules.FormalCtx`）：
- `exists_finite_subset_same_polarDown`  任意 `A` 有**有限子集**使 `polarDown` 相同
- `compact_models`  **紧致性**：`Models A B` ⟹ 存在有限 `A₀ ⊆ A` 也 `Models`
- `compact_models_fails_without_finite_G`  **反例**：对象背景非有限时**失败**

## 组合的实质

### 主题 A：剥皮（peeling）—— 把一个因子从乘积里拆出来

`peel` 是一条**显式的分解等式**：
`mass (univ \ {v}) (∏ u, φ u y) x
  = (∑ a, φ v (unpin v x a)) * ∏ u ∈ (univ \ {v}), φ u x`。

**即：把 `v` 那一项从乘积中「剥」出来，并对它求和。**

**为什么这个形式重要**：
  它把「对 `v` 求和的边缘化」与「其余因子的乘积」**分离**。
  这是因子图上的**消元（variable elimination）** 的标准一步。

  **它是「和乘积混在一起」的式子第一次被拆开** ——
  右端是「一个求和」× 「一个乘积」，不再嵌套。

`sink_elim_law` 把它**升级为存在性定理**：
若 `v` 是**汇点**（无出边）且 `p` 沿 `G` 因子化，
则存在 `φ` 使上述分解成立。

**「汇点」这个条件的作用**：
  汇点无出边 ⟹ 其他因子**不依赖** `v` 的取值 ⟹ 可以把 `v` 的求和独立出来。

  **若 `v` 不是汇点**（有出边，即它是某处的父节点），
  则其他因子**依赖** `v`，求和无法独立 —— 分解失效。

`demo_factorizes` 提供**具体实例**：
`demoP` 沿 `chainDAG` **确实**满足 `FactorizesC`（用三个 `demoφ_read*` 逐点验证）。

**为什么具体实例必需**：
  `sink_elim_law` 是**条件性**的（需要 `FactorizesC`）。
  若库里没有**任何**满足 `FactorizesC` 的实例，那条定理就是**空洞**的。

  `demo_factorizes` 给出可运行的见证 ——
  与前几轮的「定理 + 具体正例」模式一致。

### 主题 B：紧致性 —— 有限背景下可降到有限子集

`exists_finite_subset_same_polarDown`：
任意 `A` 有**有限**子集 `A₀` 使 `K.polarDown A₀ = K.polarDown A`。

**证明思路**（源文件）：
  坏对象集（不在 `polarDown A` 中者）**有限**（因为对象背景 `GFCA` 有限）；
  给每个坏对象配一个「反例属性」；
  收集这些反例属性即可。

**即：只需有限多条属性就能「挡住」所有不在 `polarDown A` 里的对象。**

`compact_models` 是**推论**：
`Models A B` ⟹ 存在有限 `A₀ ⊆ A` 使 `Models A₀ B`。

**这是「紧致性」在 FCA 里的形式**：
  「若全部属性都蕴含 `B`，则只需有限多条就蕴含 `B`」。

**反例 `compact_models_fails_without_finite_G` 是本轮最重要的**：
  当对象背景 `Kce` **非有限**时，存在 `A, B` 使 `Models A B` 成立
  但**没有**有限子集 `A₀` 满足 `Models A₀ B`。

**为什么反例必需**：
  `compact_models` 带前件 `[Finite K.GFCA]`。
  若去掉它，命题**为假** —— 反例证明这一点。

  **且反例的构造是「具体见证」**：
  它给出具体的 `Kce, Ace, Bce` 并逐项验证
  （`models_Ace_Bce` 为真、`not_models_finite` 对所有有限子集为假）。

  **这与第 179 轮 `BridgeThreeNode` 的撞子反例是同一模式**：
  不只说「存在反例」，而是**验证反例满足其余前提**。
  这排除了「反例其实不满足别的前提」的质疑。

### 两个模块的共同点

**都在做「把全局问题降到局部/有限」**：

| 模块 | 手段 | 效果 |
|---|---|---|
| `BridgeView2Elimination` | **剥皮**（把一个因子拆出） | 乘积→求和×乘积 |
| `Compactness` | **有限子集**（取反例属性） | 无限→有限 |

**两者都是「局部化」**：
- 前者把**一个变量**从全局乘积中独立出来；
- 后者把**无限属性集**缩到一个有限子集。

**且两者都需要精确的条件**：
- 剥皮需要「汇点」；
- 紧致性需要「对象背景有限」。

**两条定理各带一个反例/边界**：
- 汇点条件不可省（否则求和无法独立）；
- `[Finite]` 不可省（`compact_models_fails_without_finite_G`）。

**「局部化 + 条件精确 + 反例验证」是本项目证明工程的标准三段。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PeelCompactnessCapstone

/-! ---------------------------------------------------------------------------
  §1  剥皮：把一个因子从乘积里拆出来
  --------------------------------------------------------------------------- -/

namespace PeelNS

open FateV2.Modeling
open Finset
open FateV2.Predict.DAGFactorization
open FateV2.Modeling.Graph
open FateV2.Predict
open FateV2.Predict.BridgeView2
open FateV2.Predict.AncestralInheritanceRouteB
open FateV2.Predict.BridgeView2.Demo

variable {V : Type} [DecidableEq V] [Fintype V]
variable {α : Type} [Fintype α] [DecidableEq α]

/-- ⭐⭐⭐ **剥皮：把 `v` 的求和从乘积里独立出来**。

对 `φ`（其余因子**不依赖** `v` 的取值）与点 `x`：
`mass (univ \ {v}) (fun y => ∏ u, φ u y) x
  = (∑ a, φ v (unpin v x a)) * ∏ u ∈ (univ \ {v}), φ u x`。

**为什么这个等式是「消元」的标准一步**：
  它把「对 `v` 求和的边缘化」与「其余因子的乘积」**分离**。
  右端是「一个求和」×「一个乘积」—— **不再嵌套**。

  **这是因子图上 variable elimination 的核心操作**：
  一旦拆开，`v` 就可以被「消掉」（其影响被吸收进那个求和）。

  ⚠ 前提 `hread` 不可省：
  它要求其余因子 `φ w`（`w ≠ v`）**不依赖** `v` 的取值。
  若无此前提，`v` 的求和无法独立出来。 -/
theorem peel_one_factor (v : V) (φ : V → (V → α) → ℝ) (x : V → α)
    (hread : ∀ w, w ≠ v → ∀ a b : V → α,
      (∀ u ∈ (Finset.univ \ {v} : Finset V), a u = b u) → φ w a = φ w b) :
    mass (Finset.univ \ {v}) (fun y => ∏ u, φ u y) x
      = (∑ a : α, φ v (unpin v x a)) * ∏ u ∈ (Finset.univ \ {v} : Finset V), φ u x :=
  peel v φ x hread

/-- ⭐⭐⭐ **汇点消元：存在 `φ` 使分解成立，且有具体实例**。

1. **汇点消元**：若 `v` 是汇点（`∀ u, ¬ G.edge v u`）且 `p` 沿 `G` 因子化，
   则存在 `φ` 使分解等式成立；
2. **具体实例**：`demoP` 沿 `chainDAG` **确实**满足 `FactorizesC`。

**为什么「汇点」这个条件不可省**：
  汇点无出边 ⟹ 其他因子**不依赖** `v` 的取值 ⟹ `v` 的求和可独立。
  若 `v` 不是汇点（是某处的父节点），其他因子**依赖** `v`，求和无法独立。

  **即：图结构（汇点）正是分解可行性的来源。**

**第 2 项为什么必需**：
  第 1 项是**条件性**的（需要 `FactorizesC`）。
  若库里没有**任何**满足它的实例，那条定理就是**空洞**的。
  `demo_factorizes` 给出可运行的见证 ——
  与第 162 轮 `fork_package` 的「定理 + 正例」一致。 -/
theorem sink_elimination_with_witness {p : (V → α) → ℝ}
    (h : FactorizesC p G) {v : V} (hsink : ∀ u, ¬ G.edge v u) (x : V → α) :
    (∃ φ : V → (V → α) → ℝ,
        (∀ w x y, (∀ u ∈ insert w (pa G w), x u = y u) → φ w x = φ w y)
          ∧ mass (Finset.univ \ {v}) p x
              = (∑ a : α, φ v (unpin v x a))
                  * ∏ u ∈ (Finset.univ \ {v} : Finset V), φ u x)
      ∧ (FactorizesC demoP chainDAG) :=
  ⟨sink_elim_law h hsink x, demo_factorizes⟩

end PeelNS

/-! ---------------------------------------------------------------------------
  §2  紧致性：无限降到有限，及其反例
  --------------------------------------------------------------------------- -/

namespace CompactNS

open Set
open FateV2.Rules
open FateV2.Rules.FormalCtx

universe u v

/-- ⭐⭐⭐ **有限背景下任意属性集可降到有限子集（`polarDown` 不变）**。

对 `[Finite K.GFCA]` 与任意 `A : Set K.MFCA`：
存在有限 `A₀ ⊆ A` 使 `K.polarDown A₀ = K.polarDown A`。

**证明思路（源文件）**：
  坏对象集（不在 `polarDown A` 中者）**有限**（因对象背景有限）；
  给每个坏对象配一个「反例属性」；收集这些反例属性即可。

  **即：只需有限多条属性就能「挡住」所有不在 `polarDown A` 里的对象。** -/
theorem finite_reduction (K : FormalCtx.{u, v}) [Finite K.GFCA] (A : Set K.MFCA) :
    ∃ A₀ : Set K.MFCA, A₀ ⊆ A ∧ A₀.Finite ∧ K.polarDown A₀ = K.polarDown A :=
  K.exists_finite_subset_same_polarDown A

/-- ⭐⭐⭐ **紧致性，及「去掉有限性前提即失效」的反例**。

1. **紧致性**：`[Finite K.GFCA]` 下，`K.Models A B` ⟹
   存在有限 `A₀ ⊆ A` 使 `K.Models A₀ B`；
2. **反例**：存在 `A, B` 使 `Kce.Models A B` 成立，
   但**没有**有限 `A₀ ⊆ A` 满足 `Kce.Models A₀ B`。

**为什么反例必需 —— 且它的构造方式特别**：
  `compact_models` 带前件 `[Finite K.GFCA]`。
  若去掉它，命题**为假** —— 反例证明这一点。

  **且反例是「具体见证式」的**：
  它给出具体的 `Kce, Ace, Bce`，并**分别验证**：
  - `Kce.Models Ace Bce` 为真（`models_Ace_Bce`）；
  - 对**任意**有限子集，`Models` 为假（`not_models_finite`）。

  **这与第 179 轮 `BridgeThreeNode` 的撞子反例是同一模式**：
  不只说「存在反例」，而是**验证反例满足其余前提**。
  这排除了「反例其实不满足别的前提」的质疑 ——
  使「必要性」的论证**无懈可击**。 -/
theorem compactness_and_its_failure (K : FormalCtx.{u, v}) [Finite K.GFCA]
    {A B : Set K.MFCA} (h : K.Models A B) :
    (∃ A₀ : Set K.MFCA, A₀ ⊆ A ∧ A₀.Finite ∧ K.Models A₀ B)
      ∧ (¬ (∀ (A' B' : Set Kce.MFCA), Kce.Models A' B' →
          ∃ A₀ : Set Kce.MFCA, A₀ ⊆ A' ∧ A₀.Finite ∧ Kce.Models A₀ B')) :=
  ⟨K.compact_models h, compact_models_fails_without_finite_G⟩

end CompactNS

end PeelCompactnessCapstone

end FateV2.Integration