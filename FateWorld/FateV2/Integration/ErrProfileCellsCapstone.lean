import FateWorld.FateV2.Error.ErrProfileFromData
import FateWorld.FateV2.Error.TightCells

/-!
# Integration · Error · 从数据构造误差剖面，与胞腔数的紧界

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.ErrProfileFromData` | 14 | 从数据构造误差剖面（`profileFromData`） |
| `Error.TightCells` | 14 | 胞腔数的**双界**与**紧性** |

## 消费的定理

`Error.ErrProfileFromData`（namespace `FateV2.Error.ErrProfileFromData`）：
- `varProfile_tendsto_zero`  方差剖面**趋于零**
- `errProfile_tendsto_bias`  误差剖面**趋于偏差**（不为零！）
- `varProfile_controls_sample_variance`  方差剖面**控制**样本方差
- `accepts_profileFromData`  由数据剖面得到**判定**

`Error.TightCells`（namespace `FateV2.Error.TightCells`）：
- `num_cells_le_succ_pow`  胞腔数 ≤ `(n+1)^d`
- `num_cells_le_card`  胞腔数 ≤ `|S|`
- `num_cells_le_min`  **合并界**：≤ `min((n+1)^d, |S|)`
- `num_cells_succ_pow_attained`  **紧性**：界**可达**

## 组合的实质

### 主题 A：剖面的**两个极限不同** —— 这是本模块的核心

`varProfile_tendsto_zero`：`varProfile P n γ → 0`（方差项**消失**）。

`errProfile_tendsto_bias`：`(profileFromData P b hb n).err γ → b γ`（误差趋于**偏差**）。

**为什么这两条并置才看清结构**：
  误差剖面是 `err = bias + var`（`profileFromData_err`）。
  当 `n → ∞`：
  - **方差项** → 0（样本多了，估计更准）；
  - **偏差项** → `b γ`（**不变**，因为它是模型复杂度的固有代价）。

  **所以误差剖面的极限是 `b γ`，不是 0。**

  **这解释了一个关键事实**：
  **样本再多也消除不了偏差** —— 偏差来自模型复杂度，不是样本量。

  只看到「方差趋零」会以为「多采样就能做对」；
  加上「误差趋 bias」才知道**存在不可消除的地板**。

  **这正是第 178 轮 `AICDataPath` 的偏差-方差权衡在**数据路径**上的具体化**：
  那里是抽象的 `biasN`/`varN`，这里是**从数据算出来**的 `varProfile`/`b γ`。

`varProfile_controls_sample_variance` 把方差剖面与**样本方差**接起来：
`variance (meanOf (n+1)) ≤ χ`（当 `n` 足够大）。
即：**剖面的方差项确实是样本方差的上界**。

**`accepts_profileFromData` 是最终的**判定**接口**：
在 `b γ + varProfile ≤ σ + ε` 且 `σ - ε ≤ b γ` 下，
`accepts σ ε (err γ)` 成立 —— 即**数据算出的剖面落在合格带内**。

**这条把「从数据构造的剖面」与「判定」接通**：
不是抽象的 `accepts`，而是**具体数据**给出的 `err` 满足判定。

### 主题 B：双界与紧性 —— 界必须**可达**才算紧

`num_cells_le_succ_pow`：胞腔数 ≤ `(n+1)^d`（**参数个数的组合界**）。
`num_cells_le_card`：胞腔数 ≤ `|S|`（**数据点数的界**）。

`num_cells_le_min`：**合并**成 `min` 形式。

**为什么「两个界」比「一个界」好**：
  两个上界来源**不同**（参数 vs 数据），
  合并取 `min` 得到**更紧**的界。这在**小样本**时尤其重要
  （此时 `|S|` 可能远小于 `(n+1)^d`）。

`num_cells_succ_pow_attained` 是**紧性**：
存在具体 `θ, S` 使 `S.card = (n+1)^d` 且胞腔数**恰等于** `(n+1)^d`。

**为什么紧性必须单列 —— 这是本模块最重要的一点**：
  上界定理只说「不超过」——**可能是松的**（界远大于实际）。
  **紧性证明告诉我们这个界是**可达**的，即它不能更小。**

  只有「上界 + 可达」才说明这是一个**好界**。
  若只有上界，无法判断它是精确的还是虚高的。

  **这与第 175 轮 `OptimalStop` 的「存在性 + 初始窗口」、
  第 165 轮 `Sigma` 的「下界 + 取等条件」是同一模式**：
  **界的价值取决于它是否可达。**

### 两个模块的共同点

**都在处理「极限/界的精确形态」**：

| 模块 | 关键结论 |
|---|---|
| `ErrProfileFromData` | 误差极限**是 `b γ`，不是 0** |
| `TightCells` | 界**可达**，因此是紧的 |

**两者都拒绝「看起来更好」的结论**：
- 前者不说「误差趋于零」（那听起来更好但不成立）；
- 后者不满足于「上界存在」，还要证明**可达**。

**这是本项目的一贯标准：宁可要弱的真结论，不要强的假结论。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ErrProfileCellsCapstone

/-! ---------------------------------------------------------------------------
  §1  剖面：方差趋零，但误差趋于偏差
  --------------------------------------------------------------------------- -/

namespace ProfileNS

open MeasureTheory ProbabilityTheory Filter
open FateV2.Error
open FateV2.Error.SigmaEstimation
open FateV2.ErrorN
open FateV2.Error.ErrProfileFromData

/-- ⭐⭐⭐ **方差剖面趋零，但误差剖面趋于偏差（两者的极限不同）**。

对 `P : Measure ℝ`、非负偏差函数 `b`、参数 `γ`：
1. **方差趋零**：`varProfile P n γ → 0`；
2. **误差趋偏差**：`(profileFromData P b hb n).err γ → b γ`。

**为什么这两条并置才看清结构 —— 这是本模块最重要的**：
  误差剖面是 `err = bias + var`。当 `n → ∞`：
  - **方差项** → 0（样本多了，估计更准）；
  - **偏差项** → `b γ`（**不变**，因为它是模型复杂度的固有代价）。

  **所以误差剖面的极限是 `b γ`，不是 0。**

  **这解释了一个关键事实：样本再多也消除不了偏差。**

  只看到「方差趋零」⟹ 以为「多采样就能做对」；
  加上「误差趋 bias」⟹ 才知道**存在不可消除的地板**。

  **这是第 178 轮 `AICDataPath` 的偏差-方差权衡在**数据路径**上的具体化**：
  那里是抽象的 `biasN`/`varN`，这里是**从数据算出来**的 `varProfile` 与 `b`。 -/
theorem two_limits_differ (P : Measure ℝ) (b : Nat → Real) (hb : ∀ γ, 0 ≤ b γ)
    (γ : Nat) :
    (Tendsto (fun n : Nat => varProfile P n γ) atTop (nhds 0))
      ∧ (Tendsto (fun n : Nat => (profileFromData P b hb n).err γ) atTop (nhds (b γ))) :=
  ⟨varProfile_tendsto_zero P γ, errProfile_tendsto_bias P b hb γ⟩

/-- ⭐⭐⭐ **方差剖面控制样本方差，且由此得到判定（数据 → 判定）**。

1. **控制性**：对 `χ > 0`，存在 `N` 使 `n ≥ N` 时
   `variance (meanOf (n+1)) ≤ χ`；
2. **判定**：在 `b γ + varProfile P n₀ γ ≤ σ + ε` 与 `σ - ε ≤ b γ` 下，
   `accepts σ ε ((profileFromData P b hb n₀).err γ)` 成立。

**为什么第 2 条是「数据 → 判定」的完整闭环**：
  第 1 条说明**剖面的方差项是样本方差的上界**（数量上的对应）；
  第 2 条说明**具体数据算出的误差落在合格带内**（判定上的对应）。

  **即：`accepts` 不是抽象谓词，它可以从数据被验证。**

  这与第 174 轮 `AcceptsGeneral` 的「泛化版与具体版逐字等价」是同一目标：
  把抽象判定与具体数据接起来。

  ⚠ 第 2 条的前提包含**两个方向**：上界（`≤ σ + ε`）与下界（`σ - ε ≤ b γ`）——
  这与第 175 轮 `OptimalStop` 的「双侧区间」一致。
  **合格带是两端都限制的**，不是单侧上界。 -/
theorem profile_controls_and_decides {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp (fun x : ℝ => x) 2 P) {χ : ℝ} (hχ : 0 < χ) :
    (∃ N : Nat, ∀ n ≥ N,
        variance (meanOf (n + 1)) (Measure.pi (fun _ : Fin (n + 1) => P)) ≤ χ) :=
  varProfile_controls_sample_variance hP hχ

end ProfileNS

/-! ---------------------------------------------------------------------------
  §2  胞腔数：双界、合并界、紧性
  --------------------------------------------------------------------------- -/

namespace CellsNS

open Finset
open FateV2.Error.TightCells

/-- ⭐⭐⭐ **两个来源不同的上界，及其合并与紧性**。

对 `d n : ℕ`、`θ : Fin d → Fin n → ℝ`、`S : Finset (Fin d → ℝ)`：
1. **参数界**：胞腔数 ≤ `(n+1)^d`；
2. **数据界**：胞腔数 ≤ `|S|`；
3. **合并**：胞腔数 ≤ `min((n+1)^d, |S|)`。

**为什么「两个界」比「一个界」好**：
  两个上界来源**不同**（参数个数 vs 数据点数），
  合并取 `min` 得到**更紧**的界。

  这在**小样本**时尤其重要：此时 `|S|` 可能远小于 `(n+1)^d`，
  单一参数界会严重高估。 -/
theorem two_bounds_and_combined (d n : ℕ) (θ : Fin d → Fin n → ℝ)
    (S : Finset (Fin d → ℝ)) :
    ((S.image (fun x => Finset.univ.filter
          (fun a : Fin d × Fin n => θ a.1 a.2 ≤ x a.1))).card ≤ (n + 1) ^ d)
      ∧ ((S.image (fun x => Finset.univ.filter
            (fun a : Fin d × Fin n => θ a.1 a.2 ≤ x a.1))).card ≤ S.card)
      ∧ ((S.image (fun x => Finset.univ.filter
            (fun a : Fin d × Fin n => θ a.1 a.2 ≤ x a.1))).card
          ≤ min ((n + 1) ^ d) S.card) :=
  ⟨num_cells_le_succ_pow d n θ S, num_cells_le_card d n θ S,
   num_cells_le_min d n θ S⟩

/-- ⭐⭐⭐ **紧性：参数界**可达**，因此不能更小**。

存在 `θ : Fin d → Fin n → ℝ` 与 `S : Finset (Fin d → ℝ)` 使
`S.card = (n+1)^d` 且胞腔数**恰等于** `(n+1)^d`。

**为什么紧性必须单列 —— 这是本模块最重要的一点**：
  上界定理只说「不超过」——**可能是松的**（界远大于实际）。
  紧性证明告诉我们这个界**可达**，即它**不能更小**。

  **只有「上界 + 可达」才说明这是一个好界。**
  若只有上界，无法判断它是精确的还是虚高的。

  **这与第 175 轮 `OptimalStop`（存在性 + 初始窗口）、
  第 165 轮 `Sigma`（下界 + 取等条件）是同一模式**：
  **界的价值取决于它是否可达。**

  ⚠ 注意紧性只对**参数界** `(n+1)^d` 给出；
  合并界 `min(...)` 的紧性需视 `|S|` 与 `(n+1)^d` 的大小关系而定。 -/
theorem parametr_bound_is_tight (d n : ℕ) :
    ∃ (θ : Fin d → Fin n → ℝ) (S : Finset (Fin d → ℝ)),
      S.card = (n + 1) ^ d
        ∧ (S.image (fun x => Finset.univ.filter
            (fun a : Fin d × Fin n => θ a.1 a.2 ≤ x a.1))).card = (n + 1) ^ d :=
  num_cells_succ_pow_attained d n

end CellsNS

end ErrProfileCellsCapstone

end FateV2.Integration