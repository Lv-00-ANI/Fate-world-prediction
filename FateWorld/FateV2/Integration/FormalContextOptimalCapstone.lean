import FateWorld.FateV2.Rules.FormalContext
import FateWorld.FateV2.Error.OptimalFit

/-!
# Integration · Rules/Error · FCA 的双重锁定，最优拟合与下确界的等价

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Rules.FormalContext` | 11 | FCA 的**双重锁定**与 Galois 连接 |
| `Error.OptimalFit` | 10 | 最优拟合 = 边界 = 下确界 |

## 消费的定理

`Rules.FormalContext`（namespace `FateV2.Rules.FormalContext`）：
- `double_lock`  胞腔数 **≤** `2^(d·n)`（组合界）
- `double_lock_directions`  `n` 增大时两个界**方向相反**
- `galois`  **Galois 连接**：`A ⊆ lower B ↔ B ⊆ upper A`

`Error.OptimalFit`（namespace `FateV2.Error.Core`）：
- `sInf_range_err_eq_of_isFitBoundary`  边界值 **=** `sInf (range err)`
- `isOptimalFit_iff_isFitBoundary`  最优拟合 **⟺** 边界（取 `σ = sInf`）
- `hasFitBoundary_iff_exists_isOptimalFit`  存在性等价

## 组合的实质

### 主题 A：「双重锁定」—— 两侧方向相反

`double_lock`：胞腔数 **≤** `2^(d·n)`（组合上界）。

`double_lock_directions` 是**合取**：
1. **组合侧单增**：`2^(d·n) ≤ 2^(d·(n+1))` —— `n` 增大，上界**变大**；
2. **几何侧反单调**：`s / (n+1) ≤ s / n` —— `n` 增大，精度界**变小**。

**为什么「两个方向相反」是「锁定」的含义**：
  `n`（离散化粒度）越大：
  - **组合侧**：可能的胞腔数**指数增长**（更难搜索）；
  - **几何侧**：数值精度**线性提升**（更接近连续）。

  **两个界一个变大一个变小 ⟹ `n` 的最优值被「锁」在中间**：
  太小则精度不够，太大则组合爆炸。

  **这正是「双重锁定」这个命名的来源** ——
  不是因为有两个界，而是因为**两个界方向相反**。

**这个结构在本项目里反复出现**（第 178 轮 `AICDataPath` 的
偏差-方差权衡也是「两个方向的边际」）。

### 主题 B：Galois 连接是 FCA 的骨架

`galois`：`A ⊆ lower B ↔ B ⊆ upper A`。

**这是标准 Galois 连接的定义式**（两个方向的伴随）。
它一条式子就给出了 `lower` 与 `upper` 的**全部关系**。

**为什么 `iff` 而非单向**：
  单向（`A ⊆ lower B ⟹ B ⊆ upper A`）只是伴随性的一半；
  `iff` 说明两方向**同时**成立 —— 这才是「连接」。

**「一条 `iff` 抵多条单向定理」是本项目的一个常见收益**：
  有了 `galois`，`lower`/`upper` 的许多性质都可直接推出
  （如同文件的 `upper_lower_upper` 闭包性）。

### 主题 C：最优拟合与下确界的**三重等价**

`isOptimalFit_iff_isFitBoundary`：
`IsOptimalFit W γ ↔ IsFitBoundary W (sInf (range W.err)) γ`。

**注意右端的 `σ` 被固定为 `sInf (range W.err)`** ——
不是任意的 `σ`，而是**误差剖面的下确界**。

**这揭示了一个关键事实**：
  「最优」在本框架里**不是**由外部给定的，而是
  **误差剖面自身的下确界**。

  `sInf_range_err_eq_of_isFitBoundary` 证实这一点：
  任何边界值 `σ` **都等于** `sInf (range err)`。

**即：`σ` 不是参数，而是被剖面**决定**的量。**

`hasFitBoundary_iff_exists_isOptimalFit` 把它包成存在性形式：
`HasFitBoundary W σ ↔ (∃ γ, IsOptimalFit W γ) ∧ σ = sInf (range W.err)`。

**这两个合取项缺一不可**：
- 存在最优 `γ`（**优化问题有解**）；
- `σ` 恰等于下确界（**边界值对齐**）。

**这与第 165 轮 `Sigma` 的 `sigma_locked`（边界值唯一）
是同一主题的强化版**：
那里说「两个边界的 `σ` 相等」，这里说「`σ` = 剖面下确界」。
**后者更强：不仅唯一，而且等于一个可计算的量。**

**且与第 175 轮 `OptimalStop` 的「初始窗口」形成对照**：
那里最优停止**需要初始条件**才存在；
这里最优拟合的**存在性由边界的存在性等价刻画**。

### 两个模块的共同点

**都在处理「什么被锁定/决定」**：

| 模块 | 被锁定/决定的东西 |
|---|---|
| `FormalContext` | `n` 的最优值（被两个相反的界夹住） |
| `OptimalFit` | `σ`（被剖面的下确界决定） |

**两者都说明：某些"自由参数"其实不是自由的。**

- `n` 不能任取（两个界夹住了它）；
- `σ` 不能任取（必须等于下确界）。

**«参数不是自由变量» 是本项目反复出现的洞察**
（第 165 轮 `σ` 唯一性、第 183 轮「四来源不可统一」）。

**即：把「看起来可调的东西」证明为「被结构决定的东西」，
是数学建模的一项核心工作。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace FormalContextOptimalCapstone

/-! ---------------------------------------------------------------------------
  §1  FCA：双重锁定与 Galois 连接
  --------------------------------------------------------------------------- -/

namespace FCNS

open FateV2.Rules
open FateV2.Rules.FormalContext

/-- ⭐⭐⭐ **双重锁定：组合界单增，几何界反单调（方向相反才是「锁」）**。

1. **组合侧上界**：胞腔数 ≤ `2^(d·n)`；
2. **方向相反**：`2^(d·n) ≤ 2^(d·(n+1))`（单增）
   而 `s/(n+1) ≤ s/n`（反单调）。

**为什么「两个方向相反」才是「锁定」的含义**：
  `n`（离散化粒度）越大：
  - **组合侧**：可能胞腔数**指数增长**（更难搜索）；
  - **几何侧**：数值精度**线性提升**（更接近连续）。

  两个界一个变大一个变小 ⟹ `n` 的最优值被**锁在中间**：
  太小则精度不够，太大则组合爆炸。

  **「双重锁定」的命名不是因为有俩界，而是因为方向相反。**

  这个结构在第 178 轮 `AICDataPath`（偏差-方差权衡）也出现过：
  **«两个方向相反的边际» 是"权衡"类问题的标准形态。** -/
theorem double_lock_with_opposite_directions (d n : ℕ) (s : ℝ) (hs : 0 < s) (hn : 0 < n)
    [DecidableEq (Attr d n)]
    (thresholds : Fin d → Fin n → ℝ) (S : Finset (Fin d → ℝ)) :
    ((S.image (fun x => intent d n thresholds x)).card ≤ 2 ^ (d * n))
      ∧ (2 ^ (d * n) ≤ 2 ^ (d * (n + 1)))
      ∧ (s / ((n : ℝ) + 1) ≤ s / (n : ℝ)) :=
  ⟨double_lock d n thresholds S,
   (double_lock_directions d n s hs hn).1,
   (double_lock_directions d n s hs hn).2⟩

/-- ⭐⭐⭐ **Galois 连接（一条 `iff` 抵多条单向定理）**。

`A ⊆ lower d n thresholds B ↔ B ⊆ upper d n thresholds A`。

**为什么 `iff` 而非单向**：
  单向（`A ⊆ lower B ⟹ B ⊆ upper A`）只是伴随性的一半；
  `iff` 说明两方向**同时**成立 —— 这才是「连接」。

  **「一条 `iff` 抵多条单向定理」是本项目的一个常见收益**：
  有了它，`lower`/`upper` 的许多性质都可直接推出
  （如同文件的 `upper_lower_upper` 闭包性）。 -/
theorem galois_connection (d n : ℕ) (thresholds : Fin d → Fin n → ℝ)
    (A : Set (Fin d → ℝ)) (B : Set (Attr d n)) :
    (A ⊆ lower d n thresholds B ↔ B ⊆ upper d n thresholds A) :=
  galois d n thresholds A B

end FCNS

/-! ---------------------------------------------------------------------------
  §2  最优拟合：σ 被下确界决定
  --------------------------------------------------------------------------- -/

namespace OptNS

open FateV2.Error
open FateV2.Modeling
open Set
open FateV2.Error.Core

/-- ⭐⭐⭐ **边界值恰是剖面的下确界（`σ` 不是参数，是被决定的量）**。

若 `IsFitBoundary W σ γ`，则 `sInf (range W.err) = σ`。

**为什么这条是本轮最重要的**：
  它说明 **`σ` 不是外部给定的参数**，而是
  **误差剖面自身的下确界**。

  即：任何边界值都**必然等于** `sInf (range err)` ——
  「边界」这个概念的**唯一自由度是 `γ`，`σ` 被锁定。**

  **这与第 165 轮 `Sigma` 的 `sigma_locked`（两边界 `σ` 相等）
  是同一主题的**强化**：
  那里说「唯一」，这里说「唯一**且等于一个可计算的量**」。

  **«参数不是自由变量» 是本项目的核心洞察之一**：
  把「看起来可调的东西」证明为「被结构决定的东西」，
  是数学建模的一项核心工作。 -/
theorem boundary_sigma_is_infimum {W : ErrProfileWeak} {σ γ : ℝ}
    (h : IsFitBoundary W σ γ) :
    sInf (range W.err) = σ :=
  sInf_range_err_eq_of_isFitBoundary h

/-- ⭐⭐⭐ **最优拟合 ⟺ 边界（`σ` 取为下确界），及存在性等价**。

1. **等价刻画**：`IsOptimalFit W γ ↔ IsFitBoundary W (sInf (range W.err)) γ`；
2. **存在性等价**：`HasFitBoundary W σ ↔ (∃ γ, IsOptimalFit W γ) ∧ σ = sInf (range W.err)`。

**为什么两个合取项缺一不可**：
  第 2 条的右端有两项：
  - 存在最优 `γ`（**优化问题有解**）；
  - `σ` 恰等于下确界（**边界值对齐**）。

  只给第一项 ⟹ 不知 `σ` 是否对齐；
  只给第二项 ⟹ 不知优化问题是否有解。

  **两者合起来才是「边界存在」的完整刻画。**

  **与第 175 轮 `OptimalStop` 的对照值得注意**：
  那里最优停止**需要初始条件**才存在（`σ ≤ |e₀| ≤ σ + ε`）；
  这里最优拟合的**存在性**由边界的存在性**等价刻画**，
  不需要额外的初始条件。

  **即：两个"最优"问题的存在性来源完全不同** ——
  一个是「初始窗口」，一个是「边界存在」。 -/
theorem optimal_iff_boundary_and_existence (W : ErrProfileWeak) (γ : ℝ) (σ : ℝ) :
    ((IsOptimalFit W γ ↔ IsFitBoundary W (sInf (range W.err)) γ)
      ∧ (HasFitBoundary W σ ↔ (∃ γ', IsOptimalFit W γ')
          ∧ σ = sInf (range W.err))) :=
  ⟨isOptimalFit_iff_isFitBoundary W γ,
   hasFitBoundary_iff_exists_isOptimalFit W σ⟩

end OptNS

end FormalContextOptimalCapstone

end FateV2.Integration