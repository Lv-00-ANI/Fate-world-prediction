import FateWorld.FateV2.Model.TrajGenScan
import FateWorld.FateV2.Rules.T112FCATheorems

/-!
# Integration · Model/Rules · 扫描轨迹的规范性质，单对象 FCA 的退化结论

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Model.TrajGenScan` | 12 | `trajScan` 与 `trajGen` 的对齐 |
| `Rules.T112FCATheorems` | 12 | 单对象/单属性 FCA 的退化与反例 |

## 消费的定理

`Model.TrajGenScan`（namespace `FateV2.Model.TrajGenScan`）：
- `trajFold_spec`  折叠的**双重规范**（末值 + 反转列表）
- `trajScan_eq_map`  **扫描 = 映射**（`trajScan = range.map trajGen`）
- `trajScan_last`  扫描的末元素 = 第 `T` 步

`Rules.T112FCATheorems`（namespace `FateV2.Rules.ThmA` 等）：
- `upperPolar_antitone`  上极**反单调**
- `single_object_at_most_two`  单对象 ⟹ 概念格**至多 2 元**
- `fca_object_not_determined_by_attrs`  **对象不**由属性决定（反例）

## 组合的实质

### 主题 A：扫描的「双向规范」—— 末值与全体列表

`trajFold_spec` 是一条**合取**：
1. **末值**：`(trajFold ... n).1 = trajGen ... n`（折叠的第一分量是第 `n` 步）；
2. **全体**：`(trajFold ... n).2.reverse = range (n+1) |>.map trajGen`
   （第二分量反转后是全部轨迹）。

**为什么两个分量都要规范**：
  折叠（`trajFold`）同时携带「当前值」与「历史列表」。
  若只规范末值 ⟹ 不知道历史是否完整；
  若只规范历史 ⟹ 不知道当前值是否正确。

  **两条合起来才是「折叠 = 扫描」的完整证明** ——
  历史完整 且 末值正确。

`trajScan_eq_map` 是这个规范的**直接产物**：
`trajScan ... T = (range (T+1)).map trajGen`
—— **扫描就是映射**。

**为什么这条最有用**：
  它把 `trajScan`（一个递归定义的函数）化成**列表映射** ——
  于是关于 `trajScan` 的所有问题都可以用 `List` 的既有引理处理。

**「递归 → 映射」是函数式编程中最重要的等式之一**。

`trajScan_last` 补充**端点**：
`(trajScan ... T).getLast? = some (trajGen ... T)`
—— 列表的末元素恰是第 `T` 步。

**这是「映射保持长度与次序」的具体化** ——
列表末元素对应最后一个映射值。

### 主题 B：单对象 FCA 的**退化**与反例

`upperPolar_antitone`：上极**反单调**
（`A₁ ⊆ A₂ ⟹ upperPolar A₂ ⊆ upperPolar A₁`）。

**「上极反单调」与下极单调是一对** ——
这与第 168 轮 `DSeparation` 的「阻断单调 + 分离反单调」是**同一模式**：
一对互补的单调性方向。

`single_object_at_most_two`：若对象集是**单点**，则概念格**至多 2 元**。

**证明思路值得注意**：
  单点对象集 ⟹ 每个概念的 `extent` 只能是 `∅` 或 `univ`（`eq_empty_or_univ_of_singlePoint`）。
  两个取值 ⟹ 三个概念中至少两个 `extent` 相同 ⟹ 概念相等（`extent_injective`）。

**即：退化的小宇宙只能产生退化的概念格。**

`fca_object_not_determined_by_attrs` 是**反例**：
存在两个**不同**对象 `g ≠ g'` 使
`polarUp {g} = polarUp {g'}`。

**为什么这个反例重要**：
  它说明 **FCA 的「对象 → 属性」映射不是单射** ——
  不同的对象可以有**相同的属性集**。

  **即：从属性无法反推对象。**

  **这与第 183 轮 `SigmaUnified` 的「四来源不可统一」、
  第 65 轮 `FitBoundaryLowerBoundConsumer` 的「成败对照」是同一模式**：
  正面的结构定理 + 一个**否定**可逆性的反例。

  **且方向恰好互补**：
  - 第 171 轮 `Quote`：编码**不**保 `Support`（部分保真）；
  - 第 183 轮 `Sigma`：来源**不**可统一（四类量）；
  - **本轮**：对象**不**由属性决定（映射非单射）。

  **三者都是「某方向的不可逆」**。

### 两个模块的共同点

**都在处理「什么被保持、什么不被保持」**：

| 模块 | 保持 | 不保持（反例/退化） |
|---|---|---|
| `TrajGenScan` | 递归与映射的等价、末值 | —— |
| `T112FCATheorems` | 反单调性、概念格大小上界 | **对象不可由属性反推** |

**前者是「构造性等价」的完整规范，后者是「不可逆性」的精确边界。**

**这个对比是本项目的一贯主题**：
证明「能做什么」与「不能做什么」同等重要。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace TrajScanFCACapstone

/-! ---------------------------------------------------------------------------
  §1  扫描：双重规范与递归→映射
  --------------------------------------------------------------------------- -/

namespace ScanNS

open FateV2.Model
open FateV2.Model.TrajGenDeterministic
open FateV2.Model.TrajGenScan

/-- ⭐⭐⭐ **折叠的双重规范：末值正确 + 历史完整**。

对 `Frame F`、`Step f`、初值 `x₀`、`n`：
1. **末值**：`(trajFold F f θ x₀ u ε a n).1 = trajGen F f θ x₀ u ε a n`；
2. **历史**：`(trajFold F f θ x₀ u ε a n).2.reverse
   = (List.range (n+1)).map (fun k => trajGen ... k)`。

**为什么两个分量都要规范 —— 缺一都不完整**：
  折叠同时携带「当前值」与「历史列表」。
  - 只规范末值 ⟹ 不知道历史是否完整；
  - 只规范历史 ⟹ 不知道当前值是否正确。

  **两条合起来才是「折叠 = 扫描」的完整证明**：
  历史完整（第 2 项）**且**末值正确（第 1 项）。

  注意第 2 项是 `reverse` 后的等式 ——
  因为折叠是**向后累积**（新值加在头部），所以要反转才对上正序。 -/
theorem fold_double_spec (F : Frame) (f : Step F) (θ : F.Θ.Carrier) (x₀ : F.X.Carrier)
    (u : ℕ → F.U.Carrier) (ε : ℕ → F.Ν.Carrier) (a : ℕ → F.Act.Carrier) (n : ℕ) :
    ((trajFold F f θ x₀ u ε a n).1 = trajGen F f θ x₀ u ε a n)
      ∧ ((trajFold F f θ x₀ u ε a n).2.reverse
          = (List.range (n + 1)).map (fun k => trajGen F f θ x₀ u ε a k)) :=
  trajFold_spec F f θ x₀ u ε a n

/-- ⭐⭐⭐ **递归 → 映射：扫描就是映射，且末元素对得上**。

1. **扫描 = 映射**：`trajScan ... T = (range (T+1)).map (fun k => trajGen ... k)`；
2. **末元素**：`(trajScan ... T).getLast? = some (trajGen ... T)`。

**为什么第 1 条最有用**：
  它把 `trajScan`（**递归定义**）化成**列表映射** ——
  于是关于 `trajScan` 的所有问题都可以用 `List` 的既有引理处理。

  **«递归 → 映射» 是函数式编程中最重要的等式之一**：
  递归适合证明，映射适合复用既有引理。两者等价才有两种证明途径。

  第 2 条补充**端点**：列表的末元素恰是第 `T` 步 ——
  这是「映射保持次序」的具体化。 -/
theorem scan_is_map (F : Frame) (f : Step F) (θ : F.Θ.Carrier) (x₀ : F.X.Carrier)
    (u : ℕ → F.U.Carrier) (ε : ℕ → F.Ν.Carrier) (a : ℕ → F.Act.Carrier) (T : ℕ) :
    ((trajScan F f θ x₀ u ε a T
        = (List.range (T + 1)).map (fun k => trajGen F f θ x₀ u ε a k))
      ∧ ((trajScan F f θ x₀ u ε a T).getLast?
          = some (trajGen F f θ x₀ u ε a T))) :=
  ⟨trajScan_eq_map F f θ x₀ u ε a T, trajScan_last F f θ x₀ u ε a T⟩

end ScanNS

/-! ---------------------------------------------------------------------------
  §2  单对象 FCA：退化上界与不可逆反例
  --------------------------------------------------------------------------- -/

namespace FCANS

open Set Order
open FateV2.Rules
open FateV2.Rules.ThmA
open FateV2.Rules.ThmD

universe u v

/-- ⭐⭐ **上极反单调（与下极单调成对）**。

对关系 `r : α → β → Prop`，`upperPolar r` 是**反单调**的：
`A₁ ⊆ A₂ ⟹ upperPolar A₂ ⊆ upperPolar A₁`。

**为什么这条与第 168 轮的发现是同一模式**：
  那里是「阻断**单调** + 分离**反单调**」；
  这里是「下极**单调** + 上极**反单调**」。

  **即：Galois 连接的两侧天然反向。**
  这是 `polar` 运算的本质，而非偶然。
  下游若误以为上极也单调，会得出相反的结论。 -/
theorem upperpolar_antitone {α β : Type*} (r : α → β → Prop) :
    Antitone (upperPolar r) :=
  upperPolar_antitone r

/-- ⭐⭐⭐ **单对象 ⟹ 概念格至多 2 元；且对象不由属性决定（反例）**。

1. **退化上界**：若对象集是单点（`SinglePoint K.GFCA`），
   则**不存在**三个互不相同的 `ConceptLattice K` 元素
   （概念格**至多 2 元**）；
2. **不可逆反例**：存在 `g ≠ g' : KNoAttr.GFCA` 使
   `KNoAttr.polarUp {g} = KNoAttr.polarUp {g'}`。

**为什么这两条必须并置**：
  第 1 条是**退化宇宙的上界**：对象只剩一个，概念格只能至多 2 元。
  第 2 条是**不可逆性**：不同的对象可以有**相同的属性集**。

  **即：从属性无法反推对象。**

  第 1 条说「小宇宙只能产生小的概念格」（**量的退化**）；
  第 2 条说「属性→对象**不可逆**」（**信息的有损**）。

  **两者层次不同**：
  - 前者关于**规模**（至多 2 元）；
  - 后者关于**可逆性**（非单射）。

  **这与第 171 轮 `Quote`（部分保真）、第 183 轮 `Sigma`（不可统一）
  是同一族的「不可逆性」结论** ——
  三者方向互补，共同刻画「哪些方向真的可逆」。 -/
theorem single_object_degenerates_and_attrs_not_invertible {K : FormalCtx.{u, v}}
    (hG : SinglePoint K.GFCA) :
    (¬ ∃ c₁ c₂ c₃ : ConceptLattice K, c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃)
      ∧ (∃ (g g' : KNoAttr.GFCA), g ≠ g'
          ∧ KNoAttr.polarUp ({g} : Set KNoAttr.GFCA)
              = KNoAttr.polarUp ({g'} : Set KNoAttr.GFCA)) :=
  ⟨single_object_at_most_two hG, fca_object_not_determined_by_attrs⟩

end FCANS

end TrajScanFCACapstone

end FateV2.Integration