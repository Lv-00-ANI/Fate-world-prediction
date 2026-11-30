import FateWorld.FateV2.Modeling.SumMulSepFull
import FateWorld.FateV2.Predict.BridgeStrategy5FiberBijection

/-!
# Integration · Modeling/Predict · 分裂双射的两个方向，`mass` 的纤维化与局部性

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Modeling.SumMulSepFull` | 7 | `X`/`Y` 分裂的**双射**与求和分离 |
| `Predict.BridgeStrategy5FiberBijection` | 7 | `mass` 的**纤维求和**与**局部性** |

## 消费的定理

`Modeling.SumMulSepFull`（namespace `FateV2.Predict.GraphToProbView7`）：
- `fromV_toV`  **左逆**：`fromV (toV a b) = (a, b)`
- `toV_fromV`  **右逆**：`toV (fromV w) = w`
- `sum_mul_sep_final`  求和**分离**成两个乘积

`Predict.BridgeStrategy5FiberBijection`（namespace `FateV2.Predict.BridgeStrategy5`）：
- `gluez_agree_left`  粘合函数在左侧与 `a` **一致**
- `mass_eq_fiber_sum`  `mass` **=** 纤维上的求和
- `mass_local_of_reads`  **局部性**：`Reads f A` 时 `mass` 只看 `S ∩ A`

## 组合的实质

### 主题 A：双射的**两个方向**都必须证

`fromV_toV`：`fromV X Y (toV X Y hY a b) = (a, b)` —— **左逆**。
`toV_fromV`：`toV X Y hY (fromV X Y w).1 (fromV X Y w).2 = w` —— **右逆**。

**为什么两个方向都要 —— 它们证的是不同的事**：
  - 左逆（`fromV_toV`）：`fromV` 是**满射**到 `X → α` × `Y → α`；
  - 右逆（`toV_fromV`）：`fromV` 是**单射**（信息不丢）。

  **只有左逆 ⟹ 不知道是否有信息丢失；
  只有右逆 ⟹ 不知道是否覆盖全部对。**

  两条合起来才是**双射**（`vEquiv`）。

**且它们的前提**也略有不同：
  - `fromV_toV` 需要 `hdisj`（`X, Y` 不交）+ `hY`（覆盖）；
  - `toV_fromV` **只**需要 `hY`（覆盖），**不需要** `hdisj`。

  **为什么右逆不需要不交性**：
    `toV` 在 `v ∈ X` 时取 `a v`、否则取 `b v`；
    `fromV` 分别取 `X` 与 `Y` 部分。
    **只要能覆盖（`hY`），往返就成立** ——
    而左逆需要 `(a, b)` 的**分量类型正确**，故需 `X ∩ Y = ∅`。

  **«两个方向的前提可以不同» 是一个容易忽略的细节。**

**这与第 193 轮 `qdetermined_gives_welldefined`（只给充分条件）
形成对照**：那里只给一个方向；这里**两个方向都证**，
所以是**完整**的双射陈述。

### 主题 B：`mass` 的纤维化与局部性

`mass_eq_fiber_sum`：
`mass S f x = ∑ w ∈ univ.filter (agreeOn S w x), f w`。

**即：`mass` 就是「与 `x` 在 `S` 上一致的那些 `w`」上的求和。**

**为什么这个「展开」有价值**：
  它把 `mass`（用 `if agreeOn ... then f w else 0` 定义）化成**纤维上的求和** ——
  于是可以用 `Finset.sum_bij` 等**双射求和**引理处理。

  **«把加权求和化成纤维求和» 是让 `mass` 可操作的关键一步。**

`mass_local_of_reads` 是**局部性**：
若 `Reads f A`（`f` 只读 `A`）且 `x y` 在 `S ∩ A` 上一致，
则 `mass S f x = mass S f y`。

**为什么「只在 `S ∩ A` 上一致」就够**：
  `mass S f x` 对所有与 `x` 在 **`S`** 上一致的 `w` 求和。
  但这些 `w` 上 `f w` 只依赖 `w` 在 **`A`** 上的值。
  所以只需 `x y` 在 **`S ∩ A`** 上一致 —— 交集覆盖了两个约束。

  **«约束的交集» 是这类局部性定理的标准形式** ——
  与第 178 轮 `DSeparation` 的「以 `1` 为条件」结构相似：
  **两个限制（`S` 与 `A`）叠加成交集。**

**`gluez_agree_left`**：
`agreeOn A (gluez A a y) a` —— 粘合函数在 `A` 上与 `a` 一致。

**即：`gluez` 保证「在 `A` 上取 `a` 的值，在 `A` 外取 `y` 的值」。**

**这条与 `mass_local_of_reads` 配合**：
  要比较两条纤维，需要一个「在一半上一致、在另一半上任意」的桥接 ——
  `gluez` 正是这个桥。

### 两个模块的共同点

**都在处理「分解」**：

| 模块 | 分解什么 | 保证 |
|---|---|---|
| `SumMulSepFull` | 空间 `V` 分成 `X ∪ Y` | **双射**（两个方向） |
| `BridgeStrategy5FiberBijection` | `mass` 按纤维分解 | **局部性**（只看交集） |

**前者是**结构分解**（`V = X ⊔ Y`）；
后者是**计算分解**（求和 = 纤维求和）。**

**且两者的正确性都依赖「覆盖 / 局部」这两个条件**：
- `SumMulSepFull` 需要 `hY`（覆盖）—— 否则有 `v` 不属于任何一侧；
- `BridgeStrategy5` 需要 `Reads f A` —— 否则 `f` 的依赖超出 `A`，局部性失效。

**«分解总是需要覆盖条件» 是本项目的反复主题**
（第 187 轮 `Compactness` 的覆盖、第 189 轮 `TopoFinal` 的覆盖）。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SumMulFiberCapstone

/-! ---------------------------------------------------------------------------
  §1  分裂的双射：两个方向，前提不同
  --------------------------------------------------------------------------- -/

namespace SumNS

open Finset
open FateV2.Predict.GraphToProbView7

universe u

variable {V : Type u} {α : Type u} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]
variable [Nonempty α]

/-- ⭐⭐⭐ **`X`/`Y` 分裂的双射：左逆与右逆，且**前提不同**。

1. **左逆**：`fromV X Y (toV X Y hY a b) = (a, b)`
   —— 需要 `hdisj`（不交）+ `hY`（覆盖）；
2. **右逆**：`toV X Y hY (fromV X Y w).1 (fromV X Y w).2 = w`
   —— **只**需要 `hY`，**不需要** `hdisj`。

**为什么两个方向都必须证 —— 它们证的是不同的事**：
  - **左逆**：`fromV` **满射**到 `X → α` × `Y → α`（覆盖全部对）；
  - **右逆**：`fromV` **单射**（信息不丢）。

  **只有左逆 ⟹ 不知是否有信息丢失；
  只有右逆 ⟹ 不知是否覆盖全部对。**
  两条合起来才是**双射**（`vEquiv`）。

**为什么右逆不需要不交性 —— 一个容易忽略的细节**：
  `toV` 在 `v ∈ X` 时取 `a v`、否则取 `b v`；
  `fromV` 分别取 `X` 与 `Y` 部分。

  **只要能覆盖（`hY`），往返就成立**；
  而左逆需要 `(a, b)` 的分量类型正确，故需 `X ∩ Y = ∅`。

  **«两个方向的前提可以不同» 是本轮值得记录的细节。**

  这与第 193 轮 `qdetermined_gives_welldefined`（只给一个方向）对照：
  **这里两个方向都证，所以是完整的双射陈述。** -/
theorem splitting_bijection_both_directions {X Y : Finset V} (hdisj : Disjoint X Y)
    (hY : ∀ v, v ∈ X ∨ v ∈ Y) (a : X → α) (b : Y → α) (w : V → α) :
    ((fromV X Y (toV X Y hY a b) = (a, b))
      ∧ (toV X Y hY (fromV X Y w).1 (fromV X Y w).2 = w)) :=
  ⟨fromV_toV hdisj hY a b, toV_fromV hY w⟩

/-- ⭐⭐⭐ **求和分离：`∑ f·g` 化成两个乘积（依赖各自的读集）**。

在 `hdisj`、`hY`、`hf`（`f` 只读 `X`）、`hg`（`g` 只读 `Y`）下：
`∑ w, f w * g w
  = (∑ a, f (toV X Y hY a arb)) * (∑ b, g (toV X Y hY arb b))`。

**为什么这条需要两个「只读」前提**：
  `f` 只读 `X` ⟹ 在 `X` 上取值相同的 `w` 给出相同的 `f w`；
  `g` 只读 `Y` ⟹ 同理。

  于是**每个因子只依赖一个分量**，乘积就**分离**了。

  **«各自的读集互不相交 ⟹ 乘积分离» 是这条定理的实质。**

  ⚠ 右侧用了 `Classical.arbitrary`（另一分量取任意值）——
  因为 `f` **不读** `Y`，取什么值都不影响 `f`。
  **这正是「只读」前提的用途。** -/
theorem sum_factorizes_over_splitting {X Y : Finset V} (hdisj : Disjoint X Y)
    (hY : ∀ v, v ∈ X ∨ v ∈ Y) (f g : (V → α) → ℝ)
    (hf : ∀ w w', (∀ u ∈ X, w u = w' u) → f w = f w')
    (hg : ∀ w w', (∀ u ∈ Y, w u = w' u) → g w = g w') :
    (∑ w : V → α, f w * g w)
      = (∑ a : X → α, f (toV X Y hY a (Classical.arbitrary _)))
        * (∑ b : Y → α, g (toV X Y hY (Classical.arbitrary _) b)) :=
  sum_mul_sep_final hdisj hY f g hf hg

end SumNS

/-! ---------------------------------------------------------------------------
  §2  `mass`：纤维求和与局部性
  --------------------------------------------------------------------------- -/

namespace FiberNS

open Finset
open FateV2.Predict
open FateV2.Predict.DAGFactorization
open FateV2.Predict.BridgeStrategy5

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- ⭐⭐⭐ **`mass` 的纤维展开，与 `gluez` 的左侧一致性**。

1. **纤维展开**：`mass S f x = ∑ w ∈ univ.filter (agreeOn S w x), f w`；
2. **粘合一致**：`agreeOn A (gluez A a y) a`
   —— `gluez` 在 `A` 上取 `a` 的值。

**为什么「纤维展开」让 `mass` 可操作**：
  `mass` 原本定义成 `∑ w, (if agreeOn S w x then f w else 0)`。
  展开成**纤维上的求和**后，可用 `Finset.sum_bij` 等**双射求和**引理处理。

  **«把加权求和化成纤维求和» 是让 `mass` 可计算的关键一步。**

**第 2 条是第 1 条的工具**：
  要比较两条纤维（`agreeOn S w x` 与 `agreeOn S w y`），
  需要一个「在一侧一致、另一侧任意」的桥接 ——
  `gluez` 正是这个桥（在 `A` 上取 `a`，其余取 `y`）。 -/
theorem mass_fiber_expansion_and_gluez (S A : Finset V) (f : (V → α) → ℝ)
    (x a y : V → α) :
    ((mass S f x = ∑ w ∈ (Finset.univ.filter (fun w : V → α => agreeOn S w x)), f w)
      ∧ (agreeOn A (gluez A a y) a)) :=
  ⟨mass_eq_fiber_sum S f x, gluez_agree_left (A := A) a y⟩

/-- ⭐⭐⭐ **`mass` 的局部性：只需在 `S ∩ A` 上一致**。

若 `Reads f A`（`f` 只读 `A`）且 `x y` 在 **`S ∩ A`** 上一致，
则 `mass S f x = mass S f y`。

**为什么「只在 `S ∩ A` 上一致」就够 —— 交集覆盖两个约束**：
  `mass S f x` 对所有与 `x` 在 **`S`** 上一致的 `w` 求和；
  但这些 `w` 上 `f w` 只依赖 `w` 在 **`A`** 上的值。

  所以只需 `x y` 在 **`S ∩ A`** 上一致 ——
  **交集同时满足「纤维条件（`S`）」与「读集条件（`A`）」。**

  **«约束的交集» 是这类局部性定理的标准形式** ——
  与第 178 轮 `DSeparation` 的「两集合共享 `1`」结构相似：
  **两个限制叠加成交集，而不是并集。**

  ⚠ `Reads f A` 不可省：
  若 `f` 的依赖超出 `A`，则「只在 `A` 上一致」不足以保证 `f w` 相同，
  局部性失效。 -/
theorem mass_is_local {f : (V → α) → ℝ} {A : Finset V} (hf : Reads f A)
    (S : Finset V) {x y : V → α} (hxy : agreeOn (S ∩ A) x y) :
    (mass S f x = mass S f y) :=
  mass_local_of_reads hf S hxy

end FiberNS

end SumMulFiberCapstone

end FateV2.Integration