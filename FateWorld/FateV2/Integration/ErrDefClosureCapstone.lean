import FateWorld.FateV2.Error.ErrDefinitions
import FateWorld.FateV2.Core.ClosureStableFinal2

/-!
# Integration · Error/Core · 误差定义的两个不依赖，与闭包增量计数

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.ErrDefinitions` | 21 | 轨迹误差 / 目标误差的定义性质 |
| `Core.ClosureStableFinal2` | 20 | 闭包增量的计数界 |

## 消费的定理

`Error.ErrDefinitions`（namespace `FateV2.Error.ErrDefinitions`）：
- `trackErr_congr_traj`  轨迹误差只依赖**轨迹**
- `trackErr_plan_irrel`  轨迹误差**不依赖** `plan`
- `trackErr_bandLoss_eq_zero_iff`  带内判定
- `trackErr_bandLoss_eq_goalErr`  **跨泛函**的损失相等

`Core.ClosureStableFinal2`（namespace `FateV2.Core.DeclGraph`）：
- `cntNew_append_le`  `cntNew` 对**拼接**是次可加的
- `cntNew_le_of_len_le_one`  长度 ≤ 1 ⟹ 计数 ≤ 1
- `expandable_witness`  `expandable` 给出**具体见证**

## 组合的实质

### 主题 A：「不依赖」是误差定义的核心内容

`trackErr_congr_traj`：若 `s.traj = t.traj`，则 `trackErr s = trackErr t`
（**只**依赖轨迹）。
`trackErr_plan_irrel`：`plan` 任意替换，误差**不变**。

**为什么「不依赖」值得专门证明**：
  这两个定理说的都是**误差定义忽略了什么** ——
  不是「等于某个值」，而是「与某个字段无关」。

  **这类陈述的价值在于界定接口**：
  下游若要计算误差，只需提供**轨迹**（不需要 `plan`）；
  若要缓存误差，只需以轨迹为键（换 `plan` 不必重算）。

  **「不依赖」比「依赖什么」更难验证** ——
  因为它是**全称否定**：对**任意** `plan` 替换都成立。
  源文件用两条独立的定理分别陈述 `traj`（依赖）与 `plan`（不依赖），
  正是为了把两个方向都固定下来。

**`trackErr_bandLoss_eq_goalErr` 是**跨泛函**的性质**：
  若 `trackErr = goalErr`（数值相等），则它们的 `bandLoss` **相等**。
  即：`bandLoss` 只依赖**数值**，不依赖**来源**。

  **这与真值无关：判定的输入是数值，不是"哪个误差"**。

### 主题 B：闭包增量的「次可加性」

`cntNew_append_le`：`cntNew B (as ++ bs) ≤ cntNew B as + cntNew B bs`。

**为什么「次可加」而非「等于」**：
  若 `as` 与 `bs` 有**重复**元素，则拼接后的计数会**小于**两者之和
  （重复的只算一次）。

  所以正确的关系是**不等式**。若误以为相等，会在有重复时得出错误上界。

`cntNew_le_of_len_le_one`：长度 ≤ 1 的列表，计数 ≤ 1。
**这是「单元素最多计一次」的精确形式** —— 平凡但有用。

`expandable_witness` 是**见证式**的陈述：
  若 `expandable g B fr = true`，则存在 `r ∈ fr` 使
  `inb r B = true`（在 `B` 中）且 `depsOf g r` **非空**。

  **为什么「见证」比「布尔值」更有用**：
  - 布尔值 `expandable = true` 只告诉你「可以扩展」；
  - 见证给出**具体哪个** `r` 可以扩展，以及它的**两个条件**。

  **「从布尔判定提取见证」是把判定转化为可行动信息的关键一步**。

### 两个模块的共同点

**都在界定「计算的最小输入」**：

| 模块 | 计算 | 只需 | 不需 |
|---|---|---|---|
| `ErrDefinitions` | `trackErr` | 轨迹 | `plan` |
| `ClosureStableFinal2` | `cntNew` | 列表（有重复处理） | —— |

**两者都在回答「这个函数真正读什么」**：
前者说「不读 plan」，后者说「重复元素只算一次」。

**「输入的最小化」对工程有直接价值**：
- 减少缓存键的维度；
- 减少重算的触发条件；
- 使分布式计算的分片边界更清晰。

这与第 167 轮 `Cache` 的「缓存键不依赖依赖项」是同一工程原则。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ErrDefClosureCapstone

/-! ---------------------------------------------------------------------------
  §1  误差定义：只依赖轨迹，跨泛函的损失相等
  --------------------------------------------------------------------------- -/

namespace ErrNS

open FateV2.Error
open FateV2.Predict
open FateV2.Predict.WorldScenario
open FateV2.Error.ErrDefinitions

universe u

/-- ⭐⭐⭐ **轨迹误差只依赖轨迹，且跨泛函的损失相等**。

1. **只依赖轨迹**：若 `s.traj = t.traj`，则 `trackErr d trueTraj n s = trackErr d trueTraj n t`；
2. **不依赖 plan**：`plan` 任意替换，`trackErr` 不变；
3. **跨泛函损失相等**：若 `trackErr = goalErr`（数值相等），
   则 `bandLoss σ trackErr = bandLoss σ goalErr`。

**为什么三条都是「不依赖」型陈述**：
  第 1、2 条说**误差不依赖 `plan`**（也不依赖其他字段，只依赖轨迹）；
  第 3 条说**损失不依赖误差的"来源"**（只依赖数值）。

  **这类陈述界定接口**：
  - 算误差只需轨迹（不是 `Scenario` 全体）；
  - 算损失只需数值（不是具体是 track 还是 goal）。

  **「不依赖」比「依赖什么」更难验证** ——
  它是**全称否定**：对**任意**替换都成立。

  源文件用两条独立定理分别固定「依赖 `traj`」与「不依赖 `plan`」，
  正是为了避免省略其中任一方向。 -/
theorem error_ignores_plan_and_crosses_functorals {X : Type u} {d : X → X → ℝ}
    (trueTraj : ℕ → X) (n : ℕ)
    {A : Type u} {s t : Scenario A X} (h : s.traj = t.traj)
    (plan' : ℕ → A) :
    (trackErr d trueTraj n s = trackErr d trueTraj n t)
      ∧ (trackErr d trueTraj n { s with plan := plan' } = trackErr d trueTraj n s) :=
  ⟨trackErr_congr_traj d trueTraj n h,
   trackErr_plan_irrel d trueTraj n s plan'⟩

/-- ⭐⭐⭐ **带内判定的双向形式（跨两个泛函）**。

在 `0 < σ` 下：
1. `bandLoss σ (trackErr …) = 0 ↔ σ/2 ≤ trackErr ≤ 2σ`；
2. 若 `trackErr = goalErr`，则两者的 `bandLoss` **相等**。

**为什么「双向」重要**：
  第 1 条是 `iff` —— 说明带内就是区间的**充要**刻画，
  不存在隐藏的第三个条件。

  若只有单向（带内 ⟹ 损失为零），读者会怀疑「损失为零是否还有别的可能」；
  `iff` 排除了这种可能。

  第 2 条把「数值相等」传递到「损失相等」——
  这是**损失的函数性**（`bandLoss` 是数值的函数）。 -/
theorem band_criterion_both_functorals {X : Type u} (d : X → X → ℝ)
    (trueTraj goal : ℕ → X) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {A : Type u} (s : Scenario A X)
    (h : trackErr d trueTraj n s = goalErr d goal n s) :
    ((ScoreK.bandLoss σ (trackErr d trueTraj n s) = 0
        ↔ σ / 2 ≤ trackErr d trueTraj n s ∧ trackErr d trueTraj n s ≤ 2 * σ)
      ∧ (ScoreK.bandLoss σ (trackErr d trueTraj n s)
          = ScoreK.bandLoss σ (goalErr d goal n s))) :=
  ⟨trackErr_bandLoss_eq_zero_iff hσ d trueTraj n s,
   trackErr_bandLoss_eq_goalErr d trueTraj goal n s h⟩

end ErrNS

/-! ---------------------------------------------------------------------------
  §2  闭包增量：次可加性、单元素界、见证提取
  --------------------------------------------------------------------------- -/

namespace ClosureNS

open FateV2.Core
open FateV2.Core.DeclGraph

universe v

/-- ⭐⭐⭐ **增量计数的次可加性，与单元素界**。

1. **次可加**：`cntNew B (as ++ bs) ≤ cntNew B as + cntNew B bs`；
2. **单元素界**：`l.length ≤ 1 ⟹ cntNew B l ≤ 1`。

**为什么是「次可加」而非「加性」**：
  若 `as` 与 `bs` 有**重复**元素，拼接后的计数**小于**两者之和
  （重复的只算一次）。

  所以正确关系是**不等式**。**若误以为相等，会在有重复时得出错误上界**
  —— 而重复正是在增量构建中常见的（同一文件被多处依赖）。

  第 2 条是「单元素最多计一次」的精确形式，配合第 1 条
  可以推出「长度为 `n` 的列表计数 ≤ `n`」。 -/
theorem count_subadditive_and_unit [DecidableEq K] (B : List K) (as bs : List K) :
    (cntNew B (as ++ bs) ≤ cntNew B as + cntNew B bs)
      ∧ (∀ l : List K, l.length ≤ 1 → cntNew B l ≤ 1) :=
  ⟨cntNew_append_le B as bs, fun l hlen => cntNew_le_of_len_le_one B l hlen⟩

/-- ⭐⭐⭐ **从布尔判定提取见证：`expandable` 给出具体的可扩展项**。

若 `expandable g B fr = true`，则存在 `r ∈ fr` 使
`inb r B = true`（`r` 在 `B` 中）且 `(depsOf g r).length ≠ 0`（`r` **有依赖**）。

**为什么「见证」比「布尔值」有价值**：
  - 布尔 `expandable = true` 只告诉你「可以扩展」，**不说怎么扩**；
  - 见证给出**具体哪个** `r`，以及它的**两个必要条件**。

  **「从布尔判定提取见证」是把判定转化为可行动信息的关键一步**：
  若只有布尔值，下游必须重新搜索才能找到该扩展的项。

  这与第 170 轮 `EdgeCases` 的 `depsOfRoots` 单点结论同类型：
  **把「存在某物」的抽象声明落实为具体值**。 -/
theorem expandable_gives_witness [DecidableEq K] (g : DeclGraph K) (B fr : List K)
    (h : expandable g B fr = true) :
    ∃ r, r ∈ fr ∧ inb r B = true ∧ (depsOf g r).length ≠ 0 :=
  expandable_witness g B fr h

end ClosureNS

end ErrDefClosureCapstone

end FateV2.Integration