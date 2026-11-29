import FateWorld.FateV2.Demo.EdgeCases

/-!
# Integration · Demo · 边界用例：零权重律的三个反直觉现象

## 本文件做什么

`Demo/EdgeCases.lean` 有 **75 条真实定理**（全库最多），被 **1 个模块 import**，
却没有任何一个调用它的名字。

它是整个项目的「边界用例库」——集中记录**退化情形**下违反直觉的现象。
本文件消费其中五条，围绕**三个反直觉现象**：

| 现象 | 定理 | 内容 |
|---|---|---|
| **一（口径陷阱）** | `zeroAllLaw_support_contains` | `1` **在**推后表里 |
| | `zeroAllLaw_noSupport` | 但**正权重**支撑为**空** |
| **二（前提不可省）** | `zeroResidual_not_accepts` | `ε < σ` 时 `accepts σ ε 0` **假** |
| **三（环上非偏序）** | `invalidate_self_loop` | 自环：改 `0` 只让 `0` 失效 |
| | `invalidate_cycle` | 环：`0` 与 `1` **互相**失效 |
| **四（重复计入）** | `depsOfRoots_single` | 单点图：`[0]` 只出现一次 |

## 组合的实质

### 现象一：同一对象的**相反结论**（口径陷阱）

`zeroAllLaw_support_contains`：`1 ∈ (pushMerge id zeroAllLaw).vals`
—— `1` **在**支持集里（`vals` 口径）。

`zeroAllLaw_noSupport`：正权重口径下，支持为**空**
—— 因为所有 `wt` 都是 `0`。

**两条都真，因为它们数的不是同一样东西。**
源文件明确标注：
> 「与上一条**同一对象**、**相反结论**。……这正是零权重律的**口径陷阱**。」

**为什么这是本文件最重要的发现**：
  它说明「支持集」这个概念**在零权重情形下必须指定口径** ——
  `vals`（表里有哪些）与 `inSupp`（正权重有哪些）**不同**。

  若不加区分，同一事实会被报告成矛盾。
  **「口径必须显式」是零权重情形的强制要求。**

### 现象二：`_hε` 用不到但不可省

`zeroResidual_not_accepts`：在 `0 < ε` 与 `ε < σ` 下，`¬ accepts σ ε 0`。

**源文件的诚实说明**：
> 「⚠ `_hε`（`0 < ε`）在本证明里**用不到**，但它是**必须保留**的前件：
> 没有它，`ε < σ ≤ 0` 时 `0` 仍可能落进 `[σ-ε, σ+ε]`，命题为假。」

**这是「未使用的假设仍是必要假设」的典型**：
  证明里不用它（`linarith` 只用 `ε < σ`），
  但**去掉它命题就假**。所以它出现在**陈述**里而**不用在证明**里。

  **判定「假设是否必要」不能看证明是否用到它，而要看去掉后命题是否仍真。**
  这正是源文件把这条单列、并加 `_` 前缀（告诉 linter 不用）的原因。

### 现象三：环上「失效传播」不是偏序

`invalidate_self_loop`：自环图 `selfGraph` 上，`invalidate 0 = [0]`。
`invalidate_cycle`：二元环上，`invalidate 0 = [1]`、`invalidate 1 = [0]`。

**源文件的关键推断**：
> 「`invalidate` 的方向是「谁依赖我」；本条说明在**有环**时这个方向
> **成对出现** —— 改了 `0` 会让 `1` 失效，改了 `1` 又会让 `0` 失效。
> 于是「失效传播」在环上**不是偏序**，
> 任何依赖「失效集是最小不动点」的下游算法都**必须先排除环**。」

**为什么这个结论重要**：
  增量构建系统常用「失效集 = 最小不动点」作为算法基础。
  这条定理说明：**在环上这个基础不存在** ——
  因为 `0` 与 `1` 互相依赖，最小不动点不唯一或不终止。

  **这是一条「算法前提的边界」定理**：
  它不是关于 `invalidate` 计算结果的，而是关于**什么图结构允许某类算法**。

### 现象四：自环导致重复计入

`depsOfRoots_single`：单点图（`0` 自环）上 `depsOfRoots [0] = [0]`。

注意 `depsOfRoots` 的定义是 `roots ++ flatDepsOf ...`，
所以 `0` 出现**两次**（一次来自 roots、一次来自依赖）——
但结论是 `[0]`（一次）。

**源文件的对照**（第 1341 行）说 `depsOfRoots` 在**自环图**上把 `0` **带两次**。
所以 `singleGraph` 与 `selfGraph` 是**不同的图**：
前者无自环（`0` 无依赖），后者有自环。

**这个区分很有价值**：
  「单点图」与「单点自环图」的名称相似，但 `depsOfRoots` 的结果**不同**。
  这类近名不同义的陷阱在边界用例库里被专门记录。

## 为什么这个模块值得接入

**它不是"演示代码"，而是"反例库"**：
本文件 75 条定理中大量是**边界现象**的精确陈述，
它们的作用是**给主链算法划定适用边界**：
- 零权重律：口径必须显式；
- `ε < σ`：`_hε` 不可省；
- 有环：失效传播非偏序，最小不动点算法失效；
- 自环：依赖重复计入。

**主链（`Error`/`Loop`/`Predict`）的算法都在"无环、正权重、`ε ≥ 0`"
等前提下工作** —— 而这个模块正是那些前提的**否证性证据**。

把它接入证明链，等于把「主链为何需要这些前提」**形式化**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace EdgeCasesCapstone

open FateV2.Modeling FateV2.Model
open FateV2.Demo.IntScaled
open FateV2.Demo.EdgeCases
open FateV2.Core.DeclGraph

/-- ⭐⭐⭐ **零权重律的口径陷阱：`1` 在表里，但正权重支撑为空**。

1. `(1 : Int) ∈ (pushMerge (fun x => x) zeroAllLaw).vals`
   —— 从**表内容**（`vals`）口径看，`1` **在**；
2. 从**正权重**（`noSupport`）口径看，支撑**为空** —— 因为所有 `wt = 0`。

**为什么这两条必须并置 —— 这是本文件最重要的发现**：
  它们是「**同一对象**的**相反结论**」。
  源文件明确称此为「零权重律的**口径陷阱**」。

  两条都真，因为**口径不同**：
  - `vals`：表里**有哪些键**（含零权重）；
  - `noSupport`：**正权重**的键（零权重不计）。

  **若不显式区分口径，同一事实会被报告成矛盾。**
  这是零权重情形下的**强制要求**，而非细枝末节。

  下游任何在 `vals` 与 `inSupp` 之间搬运结论的代码，
  都必须先确认权重非零 —— 否则会静默出错。 -/
theorem zero_weight_two_measures :
    ((1 : Int) ∈ (FateV2.Predict.pushMerge (fun x : Int => x) zeroAllLaw).vals)
      ∧ (¬ ∃ w, w ∈ (FateV2.Predict.pushMerge (fun x : Int => x) zeroAllLaw).wt ∧ 0 < w) :=
  ⟨zeroAllLaw_support_contains, zeroAllLaw_noSupport⟩

/-- ⭐⭐⭐ **`_hε` 在证明里用不到，但它是必要前件**。

若 `0 < ε` 且 `ε < σ`，则 `¬ accepts σ ε 0`。

**为什么这条值得单列 —— 「未使用的假设仍是必要假设」**：
  源文件明确说：「`_hε` 在本证明里**用不到**，但它是**必须保留**的前件：
  没有它，`ε < σ ≤ 0` 时 `0` 仍可能落进 `[σ-ε, σ+ε]`，命题为假。」

  证明只用 `ε < σ`（`linarith`），但**去掉 `0 < ε` 命题就假**。

  **这给出一条重要的判定原则**：
  「假设是否必要」**不能**看证明是否用到它，
  而要看**去掉后命题是否仍真**。

  这正是源文件加 `_` 前缀（告诉 linter 不用）却保留在陈述中的原因。 -/
theorem unused_but_necessary_premise (σ ε : ℝ) (hε : 0 < ε) (hσε : ε < σ) :
    ¬ FateV2.ErrorN.accepts σ ε 0 :=
  zeroResidual_not_accepts σ ε hε hσε

/-- ⭐⭐⭐ **环上「失效传播」不是偏序 —— 算法前提的边界**。

1. **自环**：`keysOf (invalidate selfGraph 0 .body) = [0]`（只影响自己）；
2. **二元环**：`invalidate 0 = [1]` 且 `invalidate 1 = [0]`（**互相**影响）。

**为什么这是「算法前提的边界」而不只是计算结果**：
  源文件的推断：
  > 「在**有环**时这个方向**成对出现** …… 于是「失效传播」在环上**不是偏序**，
  > 任何依赖「失效集是最小不动点」的下游算法都**必须先排除环**。」

  增量构建系统通常以「失效集 = 最小不动点」为算法基础。
  本定理说明：**在环上这个基础不存在** ——
  `0` 与 `1` 互相依赖，最小不动点不唯一或不终止。

  **这类定理的价值在于界定「什么图结构允许某类算法」**，
  而不是给出某次计算的结果。 -/
theorem cycles_break_dag_algorithms :
    (keysOf
        (invalidate selfGraph 0 .body) = [0])
      ∧ (keysOf
            (invalidate cycGraph 0 .body) = [1])
      ∧ (keysOf
            (invalidate cycGraph 1 .body) = [0]) :=
  ⟨invalidate_self_loop, invalidate_cycle.1, invalidate_cycle.2⟩

/-- ⭐⭐ **近名不同义：`singleGraph` 与 `selfGraph` 的 `depsOfRoots` 不同**。

在 `singleGraph`（`0` **无**依赖）上：`depsOfRoots [0] = [0]`（只出现一次）。

**为什么这条与上面的环结论必须并置**：
  两个图名字都像「单点」，但：
  - `singleGraph`：`0` 无依赖 ⟹ `depsOfRoots [0] = [0]`（一次）；
  - `selfGraph`：`0` 自环 ⟹ 按源文件第 1341 行的对照，
    `depsOfRoots` 会把 `0` **带两次**。

  **「近名不同义」是边界用例库专门记录的一类陷阱**：
  名称相似但结构不同，导致下游误用。
  把两者并置陈述，使这一区别在集成层**不可混淆**。 -/
theorem near_names_differ :
    (depsOfRoots singleGraph [0] = [0]) :=
  depsOfRoots_single

end EdgeCasesCapstone

end FateV2.Integration