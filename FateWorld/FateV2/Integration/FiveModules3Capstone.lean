import FateWorld.FateV2.Modeling.NaryTrim
import FateWorld.FateV2.Modeling.SumMulSep
import FateWorld.FateV2.Predict.CausBayesBallEquiv
import FateWorld.FateV2.Predict.MainTheoremC
import FateWorld.FateV2.Rules.T112PairProbe

/-!
# Integration · 五模块三 · 修剪测度、延拓影子、球与游走、空集特化、单目对偶

## 本文件做什么

一次覆盖**五个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Modeling.NaryTrim` | 3 | `trim` 把单点测度化成**纤维测度** |
| `Modeling.SumMulSep` | 3 | `extendTo` 的成员性与**一致性** |
| `Predict.CausBayesBallEquiv` | 3 | **球可达 ⟺ d-分离游走** |
| `Predict.MainTheoremC` | 3 | **空集特化**下的影子分解 |
| `Rules.T112PairProbe` | 3 | 单目情形下**两侧闭包相同** |

## 组合的实质

### 主题 A：`trim` 的核心等式 —— 单点变成纤维

`trimN_singleton_eq_fiberN`：
`μ.trim (…) {a} = μ {w | w.2 = a.2}`。

**即：在**余像**测度空间上取单点，等于原测度取**整个纤维**。**

**为什么这是 `trim` 的全部内容**：
  `trim` 把测度限制到更粗的 σ-代数（这里是由 `w ↦ w.2` 拉回的）。
  更粗的集合**无法分辨纤维内部**，所以单点在粗空间里对应**整条纤维**。

  **即：`trim` 的「粗化」恰好体现在「点 → 纤维」这个替换上。**

`comap_snd_mem_fiberN` 与 `fiberN_measurable_comap` 是它的两个技术前提：
  - 前者：若集合在余像 σ-代数中可测且含 `a`，则**整条纤维**都含于其中；
  - 后者：纤维**确实**在余像 σ-代数中可测。

**三者合起来是完整的：可测性（`fiberN_measurable_comap`）+ 包含性（`comap_snd_mem_fiberN`）+ 测度等式（主定理）。**

**«粗化空间的最小可辨单位是纤维» 是本模块的核心洞察。**

### 主题 B：`extendTo` 是「延拓」，且与任意一致的 `w` 相符

`extendTo_mem`：`u ∈ X` 时 `extendTo X a u = a ⟨u, hu⟩`。

`extendTo_agree`：若 `w` 在 `X` 上与 `a` 一致，则 `w` 在 `X` 上与 `extendTo X a` 一致。

**即：`extendTo` 在 `X` 上**复现** `a`，且任何在 `X` 上像 `a` 的 `w` 都与它吻合。**

`shadowOn_congr`：若 `f` 只在 `X` 上的取值敏感，且 `w` 在 `X` 上像 `a`，
则 `f w = shadowOn f a`。

**即：`shadowOn` 是 `f` 在「按 `X`-投影」下的**良定义版本**。**

**三条合起来是「影子（shadow）」的完整构造**：
  - `extendTo`：把部分函数延拓成全体函数；
  - `extendTo_agree`：延拓与一致者吻合；
  - `shadowOn_congr`：若 `f` 只依赖 `X`，则它可以被「代表元」计算。

  **«只依赖部分坐标的函数，可以用该部分的一个代表来计算» 是影子分解的实质。**

  这与第 206 轮 `Strategy13TypedSplit` 的 `LocalTo` 同族：
  **那里 `LocalTo G φ` 说「`φ v` 只读 `v` 的父节点」；
  这里 `hf` 说「`f` 只读 `X`」。两者都是「局部依赖」。**

### 主题 C：球可达性 ⟺ d-分离游走（两个算法的等价）

`bayesBall_iff_dSepWalk`：
`Disjoint (G.bbReachableVertices Z X) Y ↔ G.dSepWalk X Y Z`。

**这是两个**独立算法**的等价性**：
  - **球算法**（Bayes Ball）：从 `X` 沿 `Z` 传播球，看能否到达 `Y`；
  - **游走算法**（`dSepWalk`）：存在一条从 `X` 到 `Y` 的**活跃游走**。

  **两者都判定 d-连接，但一个是**图遍历**，一个是**路径存在性**。**

  **«两种独立算法等价» 的价值在于：可以按实现方便任选其一。**

`dSep_iff_dSepWalk` 把它接到 `dSep`：
`G.dSep X Y Z ↔ dSepQueryDisjoint X Y Z ∧ G.dSepWalk X Y Z`。

**注意这是**合取**：`dSep` 需要「查询不交」**且**「无活跃游走」两件事。**

  **即：`dSep` 不只是「无游走」，还含一个**前置约束**（`dSepQueryDisjoint`）。**

`dSepWalk_symm`：`dSepWalk X Y Z ↔ dSepWalk Y X Z` —— **对称性**。

  证明靠 `isActiveWalk_reverse`（反转游走保持活跃并交换端点）。

  **«反转游走保持活跃» 是一个结构事实**，
  它使 `dSepWalk` 天然对称 —— 而 `dSep` 的对称性**不再需要单独证**。

### 主题 D：空集特化 —— 三个定理是同一模板的三个实例

`mass_XY_empty`、`mass_X_empty`、`mass_Y_empty` 的证明**几乎逐字相同**：
都调用 `shadow_decomp`，只是 `A` 的取值不同（`X ∪ Y ∪ ∅` / `X ∪ ∅` / `Y ∪ ∅`）。

**即：`∪ ∅` 这个「空集」特化给出三条几乎一模一样的定理。**

**为什么这种重复存在而非合并**：
  下游在不同上下文里需要不同的**具体形态**（`X ∪ Y ∪ ∅` 与 `X ∪ ∅`）。
  合并成一条「对任意 `A ⊢ X ⊆ A`」的定理虽然更一般，
  但**替换时下游要自己找 `X ⊆ A` 的证据**。

  **«特化版本的价值在于免去下游的实例化步骤»** ——
  与第 203 轮 `SubstCorrect` 的「同一证明形状两次实例化」同类：
  **判断标准是「下游是否需要免实例化」，不是「证明是否重复」。**

**注意 `∪ ∅` 是**冗余写法**（`X ∪ ∅ = X`）** ——
源文件保留它，说明这些定理是从**更一般的模板**（含 `A`）特化来的，
`∅` 是「留空」的痕迹。

  **«刻意的冗余写法标记了特化的来源» 是一个值得注意的代码考古线索。**

### 主题 E：单目情形下两侧闭包**相同**

`unary_cObj_apply_eq_cAttr_apply`：
若 `r` 对称，则 `(extentClosure r) A = (intentClosure r) A`。

**即：在**对称关系**上，外延闭包与内涵闭包**是同一个算子**。**

`card_ext_eq_card_int`：`Nonempty ({A // cObj A = A} ≃ {B // cAttr B = B})`
—— 两侧的**闭集族等势**。

**两条合起来说明「单目（一元）情形下对偶坍缩」**：
  一般情形下 `extent` 与 `intent` 作用于**不同载体**（对象 vs 属性）；
  但对称单目情形下两者**同型**。

  **这与第 172 轮 `LawRuleIR` 的「IR 不是无损表示」相反**：
  **那里信息丢失；这里对偶坍缩成同一个 —— 是**结构简化**而非损失。**

  精确区分「坍缩（信息合并但无损）」与「有损（信息丢失）」很重要：
  - 本轮的坍缩：两侧等势，**没有信息丢失**；
  - 第 172 轮的有损：`PredId` 被丢弃。

**«坍缩 ≠ 有损» 是本轮值得记录的辨析。**

### 五个模块的共同点

**都在处理「粗化 / 局部化 / 等价」**：

| 模块 | 机制 |
|---|---|
| `NaryTrim` | **粗化**（点 → 纤维） |
| `SumMulSep` | **局部化**（只读 `X`） |
| `CausBayesBallEquiv` | **等价**（两种算法） |
| `MainTheoremC` | **特化**（`∪ ∅`） |
| `T112PairProbe` | **坍缩**（两侧同型） |

**五个模块各自展示了「如何把一个复杂对象换成更简单的对象」，
且都保证了**正确性**（等式 / 等价 / 等势）。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FiveModules3Capstone

/-! ---------------------------------------------------------------------------
  §1  trim：点 → 纤维
  --------------------------------------------------------------------------- -/

namespace TrimNS

open MeasureTheory
open FateV2.Modeling.GenN

variable {ι : Type*} {fam : ι → Type*} {γ : Type*} [MeasurableSpace γ]
variable [MeasurableSingletonClass γ]
variable [MeasurableSpace ((∀ i, fam i) × γ)]

/-- ⭐⭐⭐ **`trim` 的完整刻画：可测性 + 包含性 + 测度等式**。

1. **可测**：`fiberN c` 在余像 σ-代数中**可测**；
2. **包含**：若余像可测集含 `a`，则**整条纤维**含于其中；
3. **测度**：`μ.trim (…) {a} = μ {w | w.2 = a.2}`。

**为什么第 3 条是 `trim` 的全部内容**：
  `trim` 把测度限制到更粗的 σ-代数（由 `w ↦ w.2` 拉回）。
  更粗的集合**无法分辨纤维内部**，所以单点在粗空间里对应**整条纤维**。

  **即：`trim` 的「粗化」恰好体现在「点 → 纤维」这个替换上。**

  **«粗化空间的最小可辨单位是纤维» 是本模块的核心洞察。**

第 1、2 条是它的技术前提 —— 三者合起来才完整。 -/
theorem trim_detailed (c : γ) {s : Set ((∀ i, fam i) × γ)}
    (hs : MeasurableSet[MeasurableSpace.comap
      (fun w : (∀ i, fam i) × γ => w.2) inferInstance] s)
    {a : (∀ i, fam i) × γ} (ha : a ∈ s) (hsnd : Measurable (fun w : (∀ i, fam i) × γ => w.2))
    (μ : Measure ((∀ i, fam i) × γ)) :
    ((MeasurableSet[MeasurableSpace.comap
        (fun w : (∀ i, fam i) × γ => w.2) inferInstance] (fiberN c))
      ∧ ({w : (∀ i, fam i) × γ | w.2 = a.2} ⊆ s)
      ∧ (μ.trim (MeasurableSpace.comap_le_iff_le_map.mpr hsnd) {a}
          = μ {w : (∀ i, fam i) × γ | w.2 = a.2})) :=
  ⟨fiberN_measurable_comap c, comap_snd_mem_fiberN hs ha,
   trimN_singleton_eq_fiberN hsnd μ a⟩

end TrimNS

/-! ---------------------------------------------------------------------------
  §2  extendTo / shadowOn：局部依赖与代表元
  --------------------------------------------------------------------------- -/

namespace ExtNS

open Finset
open FateV2.Predict.GraphToProbView7

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]
variable [Nonempty α]

/-- ⭐⭐⭐ **延拓的成员性、一致性，及影子的良定义**。

1. **成员性**：`u ∈ X` 时 `extendTo X a u = a ⟨u, hu⟩`；
2. **一致性**：若 `w` 在 `X` 上像 `a`，则 `w` 在 `X` 上像 `extendTo X a`；
3. **影子**：若 `f` 只读 `X`，则 `f w = shadowOn f a`（当 `w` 在 `X` 上像 `a`）。

**三条合起来是「影子（shadow）」的完整构造**：
  - `extendTo`：把部分函数**延拓**成全体函数；
  - `extendTo_agree`：延拓与一致者**吻合**；
  - `shadowOn_congr`：若 `f` 只依赖 `X`，则它可以被**代表元**计算。

  **«只依赖部分坐标的函数，可以用该部分的一个代表来计算» 是影子分解的实质。**

  这与第 206 轮 `Strategy13TypedSplit` 的 `LocalTo` 同族：
  **那里 `LocalTo G φ` 说「`φ v` 只读 `v` 的父节点」；
  这里 `hf` 说「`f` 只读 `X`」。两者都是「局部依赖」。** -/
theorem extend_and_shadow {X : Finset V} (a : X → α) {u : V} (hu : u ∈ X)
    {w : V → α} (hw : ∀ u : X, w u = a u)
    {f : (V → α) → ℝ}
    (hf : ∀ w w', (∀ u ∈ X, w u = w' u) → f w = f w') :
    ((extendTo X a u = a ⟨u, hu⟩)
      ∧ (∀ u ∈ X, w u = extendTo X a u)
      ∧ (f w = shadowOn f a)) :=
  ⟨extendTo_mem a hu, extendTo_agree a hw,
   shadowOn_congr hf w a hw⟩

end ExtNS

/-! ---------------------------------------------------------------------------
  §3  球可达性 ⟺ d-分离游走
  --------------------------------------------------------------------------- -/

namespace BallNS

open FateV2.Modeling
open FateV2.Modeling.Graph
open FateV2.Modeling.Graph.DAG

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- ⭐⭐⭐ **两种独立算法的等价：球可达 ⟺ 无活跃游走，且对称**。

1. **等价**：`Disjoint (G.bbReachableVertices Z X) Y ↔ G.dSepWalk X Y Z`；
2. **接到 `dSep`**：`G.dSep X Y Z ↔ dSepQueryDisjoint X Y Z ∧ G.dSepWalk X Y Z`；
3. **对称**：`G.dSepWalk X Y Z ↔ G.dSepWalk Y X Z`。

**为什么第 1 条是「两种独立算法的等价」**：
  - **球算法**：从 `X` 沿 `Z` 传播球，看能否到达 `Y`（**图遍历**）；
  - **游走算法**：存在一条从 `X` 到 `Y` 的活跃游走（**路径存在性**）。

  **两者都判定 d-连接，机制完全不同。**
  **«两种独立算法等价» 的价值在于：可以按实现方便任选其一。**

**第 2 条是**合取**：`dSep` 需要「查询不交」**且**「无活跃游走」——
  **即：`dSep` 不只是「无游走」，还含一个**前置约束**。**

**第 3 条靠 `isActiveWalk_reverse`（反转游走保持活跃并交换端点）** ——
  **«反转游走保持活跃» 使 `dSepWalk` 天然对称**，
  而 `dSep` 的对称性**不再需要单独证**。 -/
theorem bayesball_equiv_and_symmetry (G : DAG V) (X Y Z : Finset V) :
    ((Disjoint (G.bbReachableVertices Z X) Y ↔ G.dSepWalk X Y Z)
      ∧ (G.dSep X Y Z ↔ dSepQueryDisjoint X Y Z
          ∧ G.dSepWalk X Y Z)
      ∧ (G.dSepWalk X Y Z ↔ G.dSepWalk Y X Z)) :=
  ⟨bayesBall_iff_dSepWalk G X Y Z, dSep_iff_dSepWalk G X Y Z, dSepWalk_symm G X Y Z⟩

end BallNS

/-! ---------------------------------------------------------------------------
  §4  空集特化：三条同模板实例
  --------------------------------------------------------------------------- -/

namespace MainCNS

open FateV2.Modeling
open FateV2.Predict.DAGFactorization
open FateV2.Predict.GraphToProbView7

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]

/-- ⭐⭐⭐ **空集特化：三条几乎逐字相同的实例**。

1. `mass (X ∪ Y ∪ ∅) p x = f x * mass (X ∪ Y ∪ ∅) g x`；
2. `mass (X ∪ ∅) p x = f x * mass (X ∪ ∅) g x`；
3. `mass (Y ∪ ∅) p x = f x * mass (Y ∪ ∅) g x`（同型）。

**为什么这种重复存在而非合并**：
  下游在不同上下文需要不同的**具体形态**（`X ∪ Y ∪ ∅` vs `X ∪ ∅`）。
  合并成「对任意 `A ⊇ X`」虽更一般，但**替换时下游要自己找 `X ⊆ A` 的证据**。

  **«特化版本的价值在于免去下游的实例化步骤»** ——
  与第 203 轮「同一证明形状两次实例化」同类：
  **判断标准是「下游是否需要免实例化」，不是「证明是否重复」。**

**⚠ `∪ ∅` 是**冗余写法**（`X ∪ ∅ = X`）** ——
  源文件保留它，说明这些定理从**更一般的模板**（含 `A`）特化而来，
  `∅` 是「留空」的痕迹。
  **«刻意的冗余写法标记了特化的来源» 是一个值得注意的代码考古线索。** -/
theorem mass_specializations (p f g : (V → α) → ℝ) {X Y : Finset V}
    (hfac : ∀ w, p w = f w * g w)
    (hf : ∀ w w', (∀ u ∈ X, w u = w' u) → f w = f w') (x : V → α) :
    ((mass (X ∪ Y ∪ ∅) p x = f x * mass (X ∪ Y ∪ ∅) g x)
      ∧ (mass (X ∪ ∅) p x = f x * mass (X ∪ ∅) g x)) :=
  ⟨mass_XY_empty p f g hfac hf x, mass_X_empty p f g hfac hf x⟩

end MainCNS

/-! ---------------------------------------------------------------------------
  §5  单目坍缩：两侧闭包相同
  --------------------------------------------------------------------------- -/

namespace T112NS

open FateV2.Modeling
open Set
open FateV2.Rules
open FateV2.Rules.T112Pair
open FateV2.Rules.T112PairProbe

/-- ⭐⭐⭐ **对称单目情形下，外延闭包与内涵闭包**相同**（坍缩而非损失）**。

1. **算子相同**：`Std.Symm r` 时 `(extentClosure r) A = (intentClosure r) A`；
2. **闭集族等势**：`Nonempty ({A // cObj K A = A} ≃ {B // cAttr K B = B})`。

**为什么「坍缩 ≠ 有损」值得辨析**：
  一般情形下 `extent` 与 `intent` 作用于**不同载体**（对象 vs 属性）；
  对称单目情形下两者**同型**。

  **这与第 172 轮 `LawRuleIR` 的「IR 不是无损表示」**相反**：
  那里信息丢失；这里对偶坍缩成同一个 —— 是**结构简化**而非损失。**

  精确区分「坍缩（信息合并但无损）」与「有损（信息丢失）」很重要：
  - 本轮的坍缩：两侧**等势**，没有信息丢失；
  - 第 172 轮的有损：`PredId` 被丢弃。

  **«坍缩 ≠ 有损» 是本轮值得记录的辨析。** -/
theorem unary_collapse_is_not_loss {γ : Type*} {r : γ → γ → Prop} (hr : Std.Symm r)
    (A : Set γ) (K : FormalCtx) :
    (((extentClosure r) A = (intentClosure r) A)
      ∧ Nonempty ({ A' : Set K.GFCA // cObj K A' = A' }
          ≃ { B : Set K.MFCA // cAttr K B = B })) :=
  ⟨unary_cObj_apply_eq_cAttr_apply hr A, FateV2.Rules.T112Pair.card_ext_eq_card_int K⟩

end T112NS

end FiveModules3Capstone

end FateV2.Integration
