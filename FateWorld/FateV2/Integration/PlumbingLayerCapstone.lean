import FateWorld.FateV2.Core.ClosureStable
import FateWorld.FateV2.Core.SubstCorrect
import FateWorld.FateV2.Error.GridGeometry

/-!
# Integration · Core/Error · 基础管道层：filter 的双向刻画、替换恒等、网格算术

## 本文件做什么

一次覆盖**三个**假接线模块（均为 **0 stub**，但内容都**薄**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Core.ClosureStable` | 6 | `List.filter` 成员关系的**双向刻画** |
| `Core.SubstCorrect` | 6 | 替换的**恒等律**（同一模式两次实例化） |
| `Error.GridGeometry` | 6 | 网格档数的**算术**（重组 / 取反 / 翻倍） |

## 消费的定理

`Core.ClosureStable`（namespace `FateV2.Core.DeclGraph`）：
- `prop_of_mem_filter`  在 `filter` 里 ⟹ 谓词为真（**正向**）
- `mem_filter_of_mem`  谓词为真 ⟹ 在 `filter` 里（**反向**）

`Core.SubstCorrect`（namespace `FateV2.Core`）：
- `term_substList_id`  `Term` 列表的替换恒等
- `data_substList_id`  `Data` 列表的替换恒等（**同一证明形状**）

`Error.GridGeometry`（namespace `FateV2.Error.GridGeometry`）：
- `reach_noise_scale_iff`  `s/n ≤ σ ↔ s/σ ≤ n`（**精确重组**）
- `one_cell_insufficient`  `σ < s ⟹ ¬(s/1 ≤ σ)`（**单档必然不够**）
- `floor_halves_on_doubling`  `s/(2n) = (s/n)/2`（**翻倍减半**）

## 组合的实质

### 主题 A：`filter` 成员关系的**两个方向**

`prop_of_mem_filter`：`a ∈ l.filter p → p a = true`。
`mem_filter_of_mem`：`a ∈ l → p a = true → a ∈ l.filter p`。

**两条合起来才是 `filter` 成员关系的**完整刻画**：
`a ∈ l.filter p ↔ (a ∈ l ∧ p a = true)`。

**为什么两条都必须 —— 它们方向相反且都用得上**：
  - **正向**（`prop_of_mem_filter`）：从「在 `filter` 里」**提取**出「谓词为真」——
    用途：拿到 `filter` 结果后**推出**关于元素的性质；
  - **反向**（`mem_filter_of_mem`）：从「谓词为真」**构造**出「在 `filter` 里」——
    用途：**证明**某元素在 `filter` 结果中。

  **缺正向 ⟹ 无法使用 `filter` 的结论；
  缺反向 ⟹ 无法构造 `filter` 的成员证据。**

  **这与第 82 轮 `SumMulSepFull` 的「左逆 + 右逆」结构一致**：
  **两个相反方向各有各的用途，不能只用一条。**

  ⚠ 这是**薄**内容（集合/列表的基本事实）—— 但**不可省**：
  下游的闭包论证全靠它（`ClosureStable` 这个名字正说明用途：
  证明闭包在增删时**稳定**需要精确控制 `filter` 的成员）。

### 主题 B：替换恒等 —— **同一证明形状**两次实例化

`term_substList_id` 与 `data_substList_id` 的证明**逐行同构**：
都假设单元素恒等（`h`），对列表结构归纳，`nil` 用 `rfl`、`cons` 用 `h` + 归纳假设。

**即：同一条证明模式在 `Term` 与 `Data` 两个类型上各做一次。**

**为什么这种重复值得记录而不是消除**：
  Lean 的 `mutual` / 泛型抽象可以合并两者，
  但**分开写**使每条定理的依赖**更清楚**：
  `Term` 的版本只需要 `Term` 的恒等假设，`Data` 的版本只需要 `Data` 的。

  **«重复的证明形状 ≠ 应合并的代码»** ——
  若把两者合并，就引入了一个额外的抽象层，而那个层次的收益可能不抵复杂度。

  **判断标准是「依赖是否相同」，不是「证明文本是否相似」。**

**这与第 200 轮 `dsep_does_not_imply_markov` 的教训互补**：
那里警告「**签名里的假设未必被使用**」；
这里说明「**证明形状相似不代表应该合并**」。
**两者都是审读形式化代码时需要抵抗的错觉。**

### 主题 C：网格算术 —— 三条各有用途的初等事实

`reach_noise_scale_iff`：`s/n ≤ σ ↔ s/σ ≤ n`（`0 < σ`, `0 < n`）。

**这是**跨轮关键呼应**：
  第 194 轮 `LipschitzTransfer` 的注释说
  「这就是 §11.2 左端 `s/σ ≤ n` 的来历」——
  **本轮这条定理正是那个「来历」的形式化证明**：
  它是 `s/n ≤ σ` 的**等价重组**（`div_le_iff₀` 两次）。

  **即：LipschitzTransfer 里作为「前提」出现的档数条件，
  在 GridGeometry 里被证明为「几何地板 ≤ 噪声」的等价形式。**

  **单看任一轮都不完整**：
  - 只看 `LipschitzTransfer` ⟹ 不知道 `s/σ ≤ n` 从哪来；
  - 只看 `GridGeometry` ⟹ 不知道它用在哪里。

`one_cell_insufficient`：`σ < s ⟹ ¬(s/1 ≤ σ)`。

**即：`n = 1` 时几何地板是 `s`，高于噪声 `σ` ⟹ 必然不合格。**

  **这是「档数必须 > 1」的定量理由**，不是经验法则。

`floor_halves_on_doubling`：`s/(2n) = (s/n)/2`。

**即：档数翻倍 ⟹ 地板减半。**

  源文件说这是「需加密约 15 倍」中「**倍**」的直接数学内容 ——
  **即：文档里的倍数说法有精确的算术依据。**

**三条合起来是「档数选择」的完整算术基础**：
| 定理 | 作用 |
|---|---|
| `reach_noise_scale_iff` | 把地板条件**重组**成档数条件 |
| `one_cell_insufficient` | 说明 `n = 1` **不够** |
| `floor_halves_on_doubling` | 给出**翻倍的收益**（减半） |

### 三个模块的共同点：**薄但不可省**

三个模块都是**管道层**：
- `ClosureStable`：`filter` 的成员控制（闭包论证的砖块）；
- `SubstCorrect`：替换恒等（语法层的基态）；
- `GridGeometry`：档数算术（几何↔噪声的换算）。

**用第 194 轮建立的标准判断**：
  它们**不是空洞**（不是 `True`），也不只是「可被引用」——
  每条都在**具体证明链**上被真正使用。

**«薄 ≠ 空洞 ≠ 无用» 是三个不同的概念**：
| 概念 | 判据 |
|---|---|
| **空洞** | 去掉后什么也不损失（`True`） |
| **薄** | 内容少，但可被引用 |
| **薄但不可省** | 内容少，但下游**确实依赖**它 |

  本轮的三个模块属于**第三类** ——
  它们的价值不在自身的数学深度，而在**支撑上层的重量**。

  **«基础层的价值由上层反向定义» 是分层证明工程的核心事实。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PlumbingLayerCapstone

/-! ---------------------------------------------------------------------------
  §1  filter 成员关系的双向刻画
  --------------------------------------------------------------------------- -/

namespace FilterNS

open FateV2.Core
open FateV2.Core.DeclGraph

universe u

/-- ⭐⭐⭐ **`filter` 成员关系的两个方向（合起来是完整刻画）**。

1. **正向**：`a ∈ l.filter p → p a = true`；
2. **反向**：`a ∈ l → p a = true → a ∈ l.filter p`。

**两条合起来等价于**：`a ∈ l.filter p ↔ (a ∈ l ∧ p a = true)`。

**为什么两条都必须 —— 方向相反且用途不同**：
  - **正向**：从「在 `filter` 里」**提取**「谓词为真」
    —— 用途：拿到 `filter` 结果后**推出**元素性质；
  - **反向**：从「谓词为真」**构造**「在 `filter` 里」
    —— 用途：**证明**某元素在 `filter` 结果中。

  **缺正向 ⟹ 无法使用 `filter` 的结论；
  缺反向 ⟹ 无法构造 `filter` 的成员证据。**

  这与第 82 轮 `SumMulSepFull` 的「左逆 + 右逆」结构一致：
  **两个相反方向各有各的用途，不能只用一条。**

  ⚠ **薄但不可省**：这是列表的基本事实，但下游的闭包论证全靠它 ——
  `ClosureStable` 这个模块名正说明用途（证明闭包在增删时**稳定**
  需要精确控制 `filter` 的成员）。 -/
theorem filter_membership_both_ways {α : Type u} (p : α → Bool) {l : List α} {a : α} :
    ((a ∈ l.filter p → p a = true)
      ∧ (a ∈ l → p a = true → a ∈ l.filter p)) :=
  ⟨prop_of_mem_filter p, mem_filter_of_mem p⟩

end FilterNS

/-! ---------------------------------------------------------------------------
  §2  替换恒等：同一证明形状的两次实例化
  --------------------------------------------------------------------------- -/

namespace SubstNS

open FateV2.Core

universe u

/-- ⭐⭐⭐ **替换恒等：`Term` 与 `Data` 两个版本（证明形状逐行同构）**。

1. `term_substList_id`：若单元素替换恒等，则列表替换恒等；
2. `data_substList_id`：同样的陈述，对 `Data` 类型。

**为什么这种「重复」值得记录而不是消除**：
  Lean 的泛型抽象可以合并两者，但**分开写**使每条定理的依赖**更清楚**：
  `Term` 版只需 `Term` 的恒等假设，`Data` 版只需 `Data` 的。

  **«重复的证明形状 ≠ 应合并的代码»** ——
  若合并，就引入额外抽象层，而收益可能不抵复杂度。

  **判断标准是「依赖是否相同」，不是「证明文本是否相似」。**

  这与第 200 轮 `dsep_does_not_imply_markov` 的教训互补：
  那里警告「**签名里的假设未必被使用**」；
  这里说明「**证明形状相似不代表应该合并**」。
  **两者都是审读形式化代码时需要抵抗的错觉。** -/
theorem subst_identity_two_instances {L : Type u}
    (hT : ∀ x : Term L, Term.subst (fun k => (Term.var k : Term L)) x = x)
    (hD : ∀ x : Data L, Data.subst (fun k => (Term.var k : Term L)) x = x)
    (ts : List (Term L)) (ds : List (Data L)) :
    ((Term.substList (fun k => (Term.var k : Term L)) ts = ts)
      ∧ (Data.substList (fun k => (Term.var k : Term L)) ds = ds)) :=
  ⟨term_substList_id hT ts, data_substList_id hD ds⟩

end SubstNS

/-! ---------------------------------------------------------------------------
  §3  网格算术：档数选择的三条基础
  --------------------------------------------------------------------------- -/

namespace GridNS

open Finset
open FateV2.Error
open FateV2.Error.GridGeometry

/-- ⭐⭐⭐ **档数条件的三条算术基础（跨轮呼应第 194 轮）**。

1. **精确重组**：`s/n ≤ σ ↔ s/σ ≤ n`（`0 < σ`, `0 < n`）；
2. **单档不够**：`σ < s ⟹ ¬(s/1 ≤ σ)`；
3. **翻倍减半**：`s/(2n) = (s/n)/2`。

**第 1 条是**跨轮关键呼应**：
  第 194 轮 `LipschitzTransfer` 的注释说
  「这就是 §11.2 左端 `s/σ ≤ n` 的来历」——
  **本条正是那个「来历」的形式化**：它是 `s/n ≤ σ` 的**等价重组**
  （`div_le_iff₀` 两次）。

  **单看任一轮都不完整**：
  - 只看 `LipschitzTransfer` ⟹ 不知 `s/σ ≤ n` 从哪来；
  - 只看 `GridGeometry` ⟹ 不知它用在哪。

**第 2 条给出「档数必须 > 1」的定量理由**：
  `n = 1` 时几何地板是 `s`，高于噪声 `σ` ⟹ 必然不合格。
  **这不是经验法则，是可证的。**

**第 3 条是「翻倍收益」的精确形式**：
  源文件说这是「需加密约 15 倍」中「**倍**」的直接数学内容 ——
  **文档里的倍数说法有精确算术依据。**

**三条合起来是「档数选择」的完整算术基础**。 -/
theorem grid_arithmetic_three_facts (s σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 0 < n)
    (hgt : σ < s) :
    ((s / n ≤ σ ↔ s / σ ≤ (n : ℝ))
      ∧ (¬ (s / 1 ≤ σ))
      ∧ (s / (2 * n : ℕ) = (s / n) / 2)) :=
  ⟨reach_noise_scale_iff s σ hσ n hn, one_cell_insufficient s σ hgt,
   floor_halves_on_doubling s n⟩

end GridNS

end PlumbingLayerCapstone

end FateV2.Integration