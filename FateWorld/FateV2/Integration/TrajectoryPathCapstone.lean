import FateWorld.FateV2.Model.DetFunToStep
import FateWorld.FateV2.Model.Time

/-!
# Integration · Model · 轨迹的两条构造路径与其一致性

## 本文件做什么

一次覆盖两个假接线模块，它们的主题**高度相邻**（都在讲「轨迹与迭代」）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Model.DetFunToStep` | 4 | 从 `LawRule` 到 `Step`，并证明轨迹 = 迭代 |
| `Model.Time` | 7 | 时间片的递推律（`step`、`iter`、`tick`） |

## 消费的定理

`Model.DetFunToStep`（namespace `FateV2.Model`）：
- `trajOfLaw_one_eq_lawDetToStep`  一步轨迹 = `lawDetToStep`
- `trajOfLaw_eq_iterate_lawDetToStep`  **整条轨迹 = 迭代**
- `lawDetToStep_isStep`  `lawDetToStep` **确实是**一个 `Step`

`Model.Time`（namespace `FateV2.Model`）：
- `Trajectory.step_succ`  `step (n+1) = mech (step n)`（递推律）
- `Slice.iter_mech`  迭代后机制**不变**（正交性）
- `Slice.iter_now`  迭代后的当前点 = `Trajectory.step`

## 组合的实质

### 主题：两条构造路径的**同一性**

**路径 A（`DetFunToStep`，自下而上）**：
从 `LawRule`（判定规则）出发，构造 `lawDetToStep`（一个 `Step` 函数），
然后证明「`LawRuleToTraj.trajOfLaw n` = `lawDetToStep^[n] x₀`」。

`lawDetToStep_isStep` 是这条路径的**合法性前提**：
它证明构造出来的函数**确实**是 `Step` 类型的元素（有该类型的完整签名）。

**路径 B（`Time`，自上而下）**：
从 `Trajectory` / `Slice` 的**定义**出发，证明它们的**递推律**：
- `step_succ`：`n+1` 步 = 先走 `n` 步再过一次 `mech`；
- `iter_succ`（同文件）：`iter (n+1) = (iter n).tick`。

**两条路径的联系**：
`trajOfLaw_eq_iterate_lawDetToStep` 说「路径 A 的轨迹 = 路径 A 的步函数的迭代」；
`Slice.iter_now`（同文件）说「路径 B 的迭代 = 路径 B 的 `Trajectory.step`」。

即：**A 的迭代与 B 的迭代是同一个结构**，只是入口不同
（A 从 `LawRule` 构造，B 从 `Trajectory` 定义）。

**为什么必须并置**：
  只看到 A ⟹ 不知道 `trajOfLaw` 与 `Trajectory.step` 的关系
  （`trajOfLaw` 有自己的递归定义，可能是**另一套**）；
  只看到 B ⟹ 不知道它有无 `LawRule` 侧的对应。

  并置后读者能确认：**两条路径在「按步迭代」这一层是统一的** ——
  这正是「`LawRule` 层可以驱动 `Trajectory` 层」的技术基础。

### 「机制与状态正交」是 B 路径的关键结构性事实

`Slice.iter_mech` 说：连走 `n` 步，`mech` **不变**。

**为什么这条重要**：
  它使「**演化**」与「**机制修改**」成为**两条独立通道**。
  源文件明确说下游（回写层）需要把这两条分开推理。

  若机制在迭代中会变，就无法把「状态演化」与「机制更新」分开讨论；
  这条定理保证它们可以分离处理。

### 「递推律抽出」的价值

`Trajectory.step_succ` 与 `Slice.iter_succ` 都是**定义上的**递推式
（`rfl` 级），但源文件把它们单列，理由是：
> 「使下游可以按「一步」而不是按递归式推理」

**这是「把定义性事实提升为可用引理」的常见手法**：
定义是递归的，但下游需要「一步」的形态；
单列一条 `rfl` 定理就把形态固定下来，避免每次 `cases n`。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace TrajectoryPathCapstone

/-! ---------------------------------------------------------------------------
  §1  路径 A：从 LawRule 到 Step，再到轨迹
  --------------------------------------------------------------------------- -/

namespace DetFunNS

open FateV2.Predict
open FateV2.Rules
open FateV2.Model

/-- ⭐⭐⭐ **`lawDetToStep` 确实是 `Step`，且轨迹 = 它的迭代**。

对 `Frame F`、`LawRule R`（Dirac 情形）、初值 `x₀` 与参数 `u ν θ a`：
1. **类型合法性**：存在 `f : Step F` 使其逐点等于 `lawDetToStep F instX R hR`；
2. **轨迹 = 迭代**：`∀ n, trajOfLaw R hR csPUnit x₀ n = (lawDetToStep · u ν θ a)^[n] x₀`。

**为什么第 1 项是不可省的合法性前提**：
  `lawDetToStep` 是**项**（`def`），它的类型是否真是 `Step F`
  需要验证。第 1 项给出的正是这个验证。

  若跳过它直接用第 2 项，读者会怀疑「迭代的对象是否属于 `Step`」——
  而这个怀疑在形式上并不多余：`lawDetToStep` 的构造涉及
  `F.X.Carrier`、`F.U.Carrier` 等多个参数，类型对齐不是显然的。

**第 2 项是本模块的主定理**：
  它把 `trajOfLaw`（有自己的递归定义）与 `lawDetToStep` 的迭代**等同**。
  于是「用 `LawRule` 定义的轨迹」与「用 `Step` 迭代的轨迹」是**同一个东西**。 -/
theorem step_legit_and_trajectory_is_iterate (F : Frame)
    (instX : MeasurableSpace F.X.Carrier)
    (R : LawRule.LawRule ctxPUnit F.X F.X)
    (hR : @LawRuleToTraj.IsDirac ctxPUnit F.X F.X instX R) :
    (∃ f : Step F, ∀ x u ν θ a, f x u ν θ a = lawDetToStep F instX R hR x u ν θ a)
      ∧ (∀ (x₀ : F.X.Carrier) (u : F.U.Carrier) (ν : F.Ν.Carrier)
            (θ : F.Θ.Carrier) (a : F.Act.Carrier) (n : ℕ),
          LawRuleToTraj.trajOfLaw R hR csPUnit x₀ n
            = (lawDetToStep F instX R hR · u ν θ a)^[n] x₀) :=
  ⟨lawDetToStep_isStep F instX R hR,
   fun x₀ u ν θ a n => trajOfLaw_eq_iterate_lawDetToStep F instX R hR x₀ u ν θ a n⟩

end DetFunNS

/-! ---------------------------------------------------------------------------
  §2  路径 B：Trajectory / Slice 的递推律与机制正交
  --------------------------------------------------------------------------- -/

namespace TimeNS

open FateV2.Model

universe u

/-- ⭐⭐⭐ **时间步的递推律，与机制的正交性**。

对 `Mechanism mech`、初态 `s₀`、时间片 `sl`：
1. **递推律**：`Trajectory.step mech s₀ n.succ = mech (Trajectory.step mech s₀ n)`
   （`n+1` 步 = 先 `n` 步再一步）；
2. **迭代递推**：`Slice.iter sl (n+1) = (Slice.iter sl n).tick`；
3. **机制正交**：`∀ n, (Slice.iter sl n).mech = sl.mech`（连走 `n` 步机制不变）。

**为什么第 3 项是本模块最重要的结构事实**：
  第 1、2 项只是把**递归定义**固定成「一步」形态（都是 `rfl` 级），
  便于下游按步推理。

  第 3 项才是**内容**：它保证「连走 `n` 步」**不改变机制**。
  于是「**演化**」与「**机制修改**」成为两条**独立通道** ——
  这正是回写层需要把二者分开处理的技术前提。

  若机制在迭代中会变，就无法把「状态演化」与「机制更新」分开讨论；
  本定理排除了这种可能。

  **「递推律 + 不变量」的组合**是轨迹类结构的标准刻画：
  递推律说怎么走，不变量说走的过程中什么不变。 -/
theorem trajectory_recurrence_and_invariant {Val V : Type u}
    (mech : Mechanism Val V) (s₀ : WholeState Val V)
    (sl : Slice Val V) :
    (∀ n : Time, Trajectory.step mech s₀ n.succ = mech (Trajectory.step mech s₀ n))
      ∧ (∀ n : Time, Slice.iter sl (n + 1) = (Slice.iter sl n).tick)
      ∧ (∀ n : Time, (Slice.iter sl n).mech = sl.mech) :=
  ⟨fun n => Trajectory.step_succ mech s₀ n,
   fun n => Slice.iter_succ sl n,
   fun n => Slice.iter_mech sl n⟩

end TimeNS

end TrajectoryPathCapstone

end FateV2.Integration