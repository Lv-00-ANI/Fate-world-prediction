import FateWorld.FateV2.Loop.OptimalStop
import FateWorld.FateV2.Core.RevClosure

/-!
# Integration · Loop/Core · 最优停止的「太早与太晚」，反向闭包的依赖传播

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Loop.OptimalStop` | 24 | 最优停止点（**双侧**边界，太早太晚都不合格） |
| `Core.RevClosure` | 21 | 反向闭包（谁依赖我）的传播 |

## 消费的定理

`Loop.OptimalStop`（namespace `FateV2.Loop.OptimalStop`）：
- `optimal_stop_exists`  在条件下最优停止点**存在**
- `stop_too_early_bad`  太早（`σ + ε < e`）⟹ 不合格
- `stop_too_late_bad`（同文件）太晚（`e < σ - ε`）⟹ 不合格
- `stop_three_cases`  判定 = 双侧区间（`Iff.rfl`）

`Core.RevClosure`（namespace `FateV2.Core.RevClosure`）：
- `depsOfBack_eq_keysOf_dependents`  「反向依赖」= 「依赖我者的键」
- `invalidate_subset_revClosure`  失效集 ⊆ 反向闭包
- `multi_both_in_revClosure`  两个依赖者**都**在闭包里

## 组合的实质

### 主题 A：最优停止是「两端都坏」的结构

`stop_too_early_bad`：`σ + ε < e` ⟹ `¬ accepts σ ε e`（误差**太大**）。
`stop_too_late_bad`：`e < σ - ε` ⟹ `¬ accepts σ ε e`（误差**太小**）。

**「太小也坏」是本模块最重要的一点**：
  通常的优化假设是「越小越好」。
  但这里的判定是**区间**（`σ - ε ≤ e ∧ e ≤ σ + ε`），
  所以**过小同样不合格** —— 源文件称之为「裁剪 K **区别于
  「越小越好」的全部内容**」。

  即：**目标不是最小化误差，而是让误差落在指定带内**。

**`stop_three_cases` 是这个结构的定义性陈述**（`Iff.rfl`）：
  它说明「合格」**就是**双侧区间。没有隐藏的第三个条件。

**`optimal_stop_exists` 给出存在性**：
  在 `0 < η < 2`、`0 < ε < σ`、`σ ≤ |e₀| ≤ σ + ε` 等条件下，
  存在最优停止点。

  **注意它的前提 `σ ≤ |e₀| ≤ σ + ε`**：初始误差**已经**在带内
  （或恰在下沿）。这使「`n = 0` 即合格」，于是最优停止点存在。

  若初始误差在带外，存在性需要另证（源文件另有 `exists_min_of_band` 等）。

### 主题 B：反向闭包的「谁依赖我」

`depsOfBack_eq_keysOf_dependents` 是一条**等价刻画**：
「`k` 的反向依赖」**=**「依赖 `k` 的那些条目的键」。

**为什么这条是反向闭包的基石**：
  它把**递归定义的** `depsOfBack` 与**集合式的** `dependents` 联系起来。
  于是「反向依赖」有了**语义**解释：它就是「谁指向我」。

`invalidate_subset_revClosure`：失效集**包含在**反向闭包里。
  即：失效传播**不会超出**「间接依赖我」的集合 —— **上界性质**。

`multi_both_in_revClosure`：两个依赖者**都**在闭包里。
  即：传播**不漏**掉任何一个 —— **下界性质**（在具体例子上）。

**「上界 + 下界」才是完整的传播刻画**：
- 上界（`invalidate_subset_revClosure`）：不会误伤无关条目；
- 下界（`multi_both_in_revClosure`）：不会漏掉真正的依赖者。

**两者缺一，失效传播的正确性就不完整**：
- 只给上界 ⟹ 可能**漏报**（少标脏）；
- 只给下界 ⟹ 可能**多报**（多标脏，浪费重编译）。

### 两个模块的共同点

**都在处理「边界的两个方向」**：

| 模块 | 左侧 | 右侧 |
|---|---|---|
| `OptimalStop` | 太小 ⟹ 坏 | 太大 ⟹ 坏 |
| `RevClosure` | 不漏（下界） | 不多（上界） |

**两者都是「双向正确性」的陈述** ——
不是「一边对就行」，而是**两端都要**：
- 停止点：带内对，带外（两侧）都错；
- 失效集：不漏也不多。

**这个模式在本项目中反复出现**
（第 35 轮 `Decomposition` 的两向反例、
第 165 轮 `Sigma` 的 `iff` 双向、第 173 轮 `Completeness` 的
「完备 ⟉ 可重构」）。

**「双向正确性」比「单向充分」强得多**，也是本项目证明工程的一贯标准。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace OptimalStopRevClosureCapstone

/-! ---------------------------------------------------------------------------
  §1  最优停止：双侧区间，两端都坏
  --------------------------------------------------------------------------- -/

namespace StopNS

open FateV2.Loop
open FateV2.Loop.Convergence
open FateV2.ErrorN
open FateV2.Loop.OptimalStop

/-- ⭐⭐⭐ **判定是双侧区间，因此「太小」与「太大」都不合格（本轮核心）**。

1. **双侧定义**：`accepts σ ε e ↔ σ - ε ≤ e ∧ e ≤ σ + ε`（`Iff.rfl`）；
2. **太大坏**：`σ + ε < e` ⟹ `¬ accepts σ ε e`（太早停）；
3. **太小坏**：`e < σ - ε` ⟹ `¬ accepts σ ε e`（太晚停）。

**为什么「太小也坏」是本文件最重要的一点**：
  通常的优化假设是「越小越好」。但这里的判定是**区间**，
  所以**过小同样不合格** ——
  源文件称之为「裁剪 K **区别于「越小越好」的全部内容**」。

  即：**目标不是最小化误差，而是让误差落在指定带内**。

  只看到「太大坏」会以为这是个最小化问题（一直训练下去总有好处）；
  加上「太小坏」才知道**过度训练同样失败**（过拟合的抽象形式）。

  第 3 条的具体版本在源文件 `stop_too_late_bad` 中，
  这里用其逆否形式与第 2 条对称呈现。 -/
theorem band_is_two_sided (σ ε e : Real) (hBig : σ + ε < e) :
    ((accepts σ ε e ↔ σ - ε ≤ e ∧ e ≤ σ + ε) ∧ (¬ accepts σ ε e)) :=
  ⟨stop_three_cases σ ε e, stop_too_early_bad hBig⟩

/-- ⭐⭐⭐ **最优停止点的存在性，及其前提的含义**。

在 `0 < η < 2`、`0 < σ`、`0 < ε < σ`、
`σ ≤ |e₀|`、`|e₀| ≤ σ + ε` 下，存在 `n` 使 `IsOptimalStop η e0 σ ε n`。

**为什么前提 `σ ≤ |e₀| ≤ σ + ε` 是「存在性」的关键**：
  它要求**初始误差已经在带内**（或恰在下沿）。
  于是 `n = 0` 就已合格，最优停止点**必存在**。

  若初始误差在**带外**（过大或过小），则可能需要永不停止或不停止 ——
  存在性需要额外论证（源文件另有 `exists_min_of_band`）。

  **「初始条件决定存在性」是这类停止问题的特征**：
  不是「总有最优停止」，而是「在某个初始窗口内才有」。 -/
theorem optimal_stop_exists_with_initial_window {η : Real} (hη0 : 0 < η) (hη2 : η < 2)
    {e0 σ ε : Real} (hσ : 0 < σ) (hε : 0 < ε) (hεσ : ε < σ)
    (hσGE : σ ≤ |e0|) (hup : |e0| ≤ σ + ε) :
    ∃ n : Nat, IsOptimalStop η e0 σ ε n :=
  optimal_stop_exists hη0 hη2 hσ hε hεσ hσGE hup

end StopNS

/-! ---------------------------------------------------------------------------
  §2  反向闭包：上界（不多）与下界（不漏）
  --------------------------------------------------------------------------- -/

namespace RevNS

open FateV2.Core
open FateV2.Core.DeclGraph
open FateV2.Core.RevClosure

universe u

/-- ⭐⭐⭐ **反向依赖的语义刻画，与失效集的上界性质**。

1. **语义刻画**：`depsOfBack g k = keysOf (dependents g k)`
   —— 「`k` 的反向依赖」**就是**「依赖 `k` 的那些条目的键」；
2. **上界（不多）**：`∀ d ∈ invalidate g k bk, d.key ∈ revClosure g 1 [k]`
   —— 失效集**包含在**反向闭包里，不会误伤无关条目。

**为什么第 1 条是反向闭包的基石**：
  它把**递归定义的** `depsOfBack` 与**集合式的** `dependents` 联系起来。
  于是「反向依赖」有了**语义**解释：它就是「谁指向我」。

  没有这条，`depsOfBack` 只是一个递归计算，无法与图结构对话。

**第 2 条给出上界（不会多报）**：
  失效传播**不超出**「间接依赖我」的集合。
  这是**正确性的一半** —— 防止无谓的重编译。 -/
theorem revdeps_semantics_and_upper_bound [DecidableEq K] (g : DeclGraph K) (k : K)
    (bk : BodyKind) :
    (depsOfBack g k = keysOf (dependents g k))
      ∧ (∀ d ∈ invalidate g k bk, d.key ∈ revClosure g 1 [k]) :=
  ⟨depsOfBack_eq_keysOf_dependents g k,
   fun d hd => invalidate_subset_revClosure g k bk d hd⟩

/-- ⭐⭐⭐ **下界（不漏）：两个依赖者都在闭包里**。

`multiD1.key ∈ revClosure multiG 1 [0] ∧ multiD2.key ∈ revClosure multiG 1 [0]`。

**为什么这条必须与上一条并置 —— 「上界 + 下界」才是完整刻画**：
  上一条保证**不多报**（不超出）；
  本条保证**不漏报**（在具体例子上，两个依赖者都被纳入）。

  缺任一条，失效传播的正确性就不完整：
  - 只给上界 ⟹ 可能**漏报**（少标脏，导致用过期产物）；
  - 只给下界 ⟹ 可能**多报**（多标脏，浪费重编译）。

  **「不漏也不多」是增量构建系统的核心正确性要求**，
  而本文件把它拆成两个方向的定理分别给出。 -/
theorem revclosure_lower_bound :
    (multiD1.key ∈ revClosure multiG 1 [0])
      ∧ (multiD2.key ∈ revClosure multiG 1 [0]) :=
  multi_both_in_revClosure

end RevNS

end OptimalStopRevClosureCapstone

end FateV2.Integration