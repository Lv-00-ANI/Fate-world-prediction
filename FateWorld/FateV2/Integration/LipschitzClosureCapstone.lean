import FateWorld.FateV2.Error.LipschitzTransfer
import FateWorld.FateV2.Core.InvalidateClosureAll

/-!
# Integration · Error/Core · 两种「传递」：误差界与闭包成员

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Error.LipschitzTransfer` | 8 | Lipschitz 传递误差界，阶跃函数**阻断**传递 |
| `Core.InvalidateClosureAll` | 8 | 失效键**传到**闭包，成员的可替换性 |

## 消费的定理

`Error.LipschitzTransfer`（namespace `FateV2.Error.LipschitzTransfer`）：
- `cell_error_le_of_lipschitz`  **充分条件**：`L·(s/n) ≤ σ` ⟹ 误差 ≤ σ
- `no_uniform_decay`  阶跃函数**无一致衰减**（不可能性）
- `step_not_lipschitz`  阶跃函数**不** Lipschitz（不可能性）

`Core.InvalidateClosureAll`（namespace `FateV2.Core.DeclGraphT14All`）：
- `invalidate_keys_in_closureAll`  失效键**可达**原键（深度 2）
- `mem_closureAll_transfer`  成员关系**沿等式替换**（薄）

## 组合的实质

### 主题 A：传递需要**假设**，而阶跃函数被明确排除

`cell_error_le_of_lipschitz` 是**充分条件**：
在 `0 ≤ L`、`|f x - f y| ≤ L|x-y|`、胞腔宽度 `w ≤ s/n` 与
**`L·(s/n) ≤ σ`** 下，同胞腔内任取代表点误差 **≤ σ**。

**关键在最后那个前提 `L·(s/n) ≤ σ`** ——
即：**档数 `n` 必须足够大**（`s/σ ≤ n`）。

**源文件明确说这个条件的来历**：
> 「这就是 §11.2 左端 `s/σ ≤ n` 的来历，
> 也说明它**只在 Lipschitz 假设下**有意义。」

**为什么「只在 Lipschitz 下有意义」必须被验证 —— 而不只是声称**：

`step_not_lipschitz`：**对任意 `L`**，存在 `x y` 使
`L·|x-y| < |stepAt c x - stepAt c y|`。

**即：阶跃函数不是 Lipschitz 的**（无论 `L` 多大）。

`no_uniform_decay`：**对任意 `v`**，存在 `x ∈ [0,1]` 使
`|stepAt c x - v| ≥ 1/2`。

**即：阶跃函数不存在一致衰减** ——
无论怎么细化（`n` 多大），总有某点误差 ≥ 1/2。

**这两条合起来才是完整的否定**：
- **局部**：不存在 Lipschitz 常数（`step_not_lipschitz`）；
- **全局**：细化无助于减小误差（`no_uniform_decay`）。

**«正定理（带假设）+ 两条不可能性» 是本项目最强的论证形态**：
  不只说「有假设就够用」，
  还**证明**「没有该假设时，连近似都不行」。

  **这与第 65 轮 `FitBoundaryLowerBoundConsumer`、第 179 轮
  `BridgeThreeNode` 的「前件必要性」同族，但更强**：
  那里的反例只破坏**一条**结论，
  这里的阶跃函数破坏**两条**（Lipschitz 性 + 一致衰减）。

`WidthCell` 的结构也值得注意：源文件说明
「几何模块给出的是胞腔宽度 **≥** `s/n` 的下界；
要把宽度变成误差界，需要的恰恰是**上界**，故此处单列。」

**即：`WidthCell` 不是从几何模块导出的，而是**假设**的。**
这提醒读者：`w ≤ s/n` 是**建模假设**，不是定理。

### 主题 B：失效键传到闭包，与「成员替换」的薄定理

`invalidate_keys_in_closureAll`：
`∀ d ∈ invalidate g k bk, k ∈ closureAll g 2 [d.key]`。

**即：每个被失效的声明 `d`，其键能在**深度 2** 内到达原键 `k`。**

**为什么「深度 2」有意义**：
  `invalidate` 只传播**一层**（直接依赖者），
  而 `closureAll g 2` 覆盖**两层**。
  所以这条说明「原键仍在被失效者的可达范围内」 ——
  这是失效传播**方向正确**的证据。

**为什么它与前几轮的「反向闭包」互补**：
  第 167 轮 `RevClosure` 问「谁依赖我」（`depsOfBack`）；
  本轮问「失效后原键是否仍可达」。
  **一个关于依赖图的方向，一个关于传播后的可达性。**

`mem_closureAll_transfer` 是一条**薄定理**：
`aL = bL ⟹ (x ∈ closureAll g n aL → x ∈ closureAll g n bL)`。

**源文件的证明是 `Eq.rec`（即 `hL ▸`）。**

**⚠ 诚实登记**：这条**几乎没有数学内容** ——
它只是「沿等式替换」的形式化，任何 `P aL` 与 `aL = bL` 都能做。

**但它不是**语义空洞（不是 `True`）** ——
它是一个**正确的替换引理**，只是内容薄。

  **区分「薄」与「空洞」很重要**：
  - **空洞**（`True`）：去掉后什么也不损失；
  - **薄**（本定理）：内容少，但**不可省略**（下游要用它做 `rw`）。

  **第 192/193 轮的判定标准在此需要细化**：
  「去掉证明后是否还有信息」判空洞；
  而「薄」定理的信息就是**它本身可被引用**。

### 两个模块的共同点

**都是「传递」定理，但方向不同**：

| 模块 | 传递什么 | 靠什么传递 |
|---|---|---|
| `LipschitzTransfer` | **误差界** | Lipschitz 常数 + 足够档数 |
| `InvalidateClosureAll` | **闭包成员** | 依赖边 |

**两者都需要「桥梁」**：
- 前者的桥梁是 `L`（`|f x - f y| ≤ L|x-y|`）；
- 后者的桥梁是 `deps`（依赖边）。

**且前者明确证明「桥可以断」（阶跃函数）** ——
后者则给出桥一定通的证明（`invalidate_keys_in_closureAll`）。

**«传递通常需要桥，而桥不一定存在» 是本项目反复出现的洞察。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace LipschitzClosureCapstone

/-! ---------------------------------------------------------------------------
  §1  Lipschitz 传递：充分条件 + 两条不可能性
  --------------------------------------------------------------------------- -/

namespace LipschitzNS

open FateV2.Error
open FateV2.Error.LipschitzTransfer

/-- ⭐⭐⭐ **Lipschitz 传递的充分条件（档数必须足够）**。

在 `0 ≤ L`、`|f x - f y| ≤ L|x-y|`、胞腔宽度 `w ≤ s/n`
与 **`L·(s/n) ≤ σ`** 下：同胞腔内任取代表点误差 **≤ σ**。

**为什么最后那个前提是「档数条件」**：
  `L·(s/n) ≤ σ` 等价于 **`s/σ ≤ n`**（`L, s, σ > 0` 时）——
  即**档数 `n` 必须足够大**。

  源文件明确说这是「§11.2 左端 `s/σ ≤ n` 的来历，
  也说明它**只在 Lipschitz 假设下**有意义」。

  **而「只在 Lipschitz 下有意义」不是声称，是被证明的** ——
  见下一条。 -/
theorem lipschitz_transfer_sufficient {f : ℝ → ℝ} {L s σ w : ℝ} (n : ℕ)
    (hL : 0 ≤ L) (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (P : WidthCell w) (hw : w ≤ s / (n : ℝ))
    {x y : ℝ} (hy : y ∈ P.cell x) (hσ : L * (s / (n : ℝ)) ≤ σ) :
    |f x - f y| ≤ σ :=
  cell_error_le_of_lipschitz hL hf P hw hy hσ

/-- ⭐⭐⭐ **阶跃函数阻断传递：两条不可能性**。

1. **不 Lipschitz**：对**任意** `L`，存在 `x y` 使
   `L·|x-y| < |stepAt c x - stepAt c y|`；
2. **无一致衰减**：对**任意** `v`，存在 `x ∈ [0,1]` 使
   `|stepAt c x - v| ≥ 1/2`（与 `n` 无关）。

**为什么两条合起来才是完整否定**：
  - **第 1 条**（局部）：不存在 Lipschitz 常数 ⟹ §1 的桥梁**断**；
  - **第 2 条**（全局）：细化无助于减小误差 ⟹ 即使放弃 Lipschitz，
    **近似也不行**。

  **«正定理（带假设）+ 两条不可能性» 是本项目最强的论证形态**：
  不只说「有假设就够用」，
  还**证明**「没有该假设时，连近似都不行」。

  这与第 65 轮「前件必要性」、第 179 轮撞子反例同族，但**更强**：
  那里的反例只破坏一条结论，这里破坏**两条**。

  ⚠ 第 1 条对**任意** `L` 成立（不只某个 `L`）——
  这使「阶跃函数**永远**不 Lipschitz」而非「某个常数不够」。 -/
theorem step_blocks_transfer (c : ℝ) (L : ℝ) :
    (∃ x y : ℝ, L * |x - y| < |stepAt c x - stepAt c y|)
      ∧ (∀ (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) (hn : 0 < n)
          (_hne : ∀ k : ℤ, (k : ℝ) / (n : ℝ) ≠ c) (v : ℝ),
          ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 1 / 2 ≤ |stepAt c x - v|) :=
  ⟨step_not_lipschitz c L,
   fun hc0 hc1 n hn hne v => no_uniform_decay c hc0 hc1 n hn hne v⟩

end LipschitzNS

/-! ---------------------------------------------------------------------------
  §2  闭包成员：失效键可达原键，与「薄」替换引理
  --------------------------------------------------------------------------- -/

namespace ClosureAllNS

open FateV2.Core
open FateV2.Core.DeclGraph
open FateV2.Core.DeclGraphAll
open FateV2.Core.DeclGraphT14All

universe u

/-- ⭐⭐⭐ **失效键可达原键（深度 2），及成员关系的替换**。

1. **可达**：`∀ d ∈ invalidate g k bk, k ∈ closureAll g 2 [d.key]`
   —— 每个被失效的声明，其键能在**深度 2** 内到达原键 `k`；
2. **替换**：`aL = bL ⟹ (x ∈ closureAll g n aL → x ∈ closureAll g n bL)`
   —— 成员关系**沿等式替换**（薄定理）。

**为什么「深度 2」有意义**：
  `invalidate` 只传播**一层**（直接依赖者），
  而 `closureAll g 2` 覆盖**两层**。
  所以本条说明「原键仍在被失效者的可达范围内」
  —— 这是失效传播**方向正确**的证据。

  与第 167 轮 `RevClosure`（问「谁依赖我」）互补：
  那里关于**依赖图方向**，这里关于**传播后的可达性**。

**⚠ 第 2 条是**薄**定理，但**不是**空洞**：
  它的证明是 `Eq.rec`（即 `hL ▸`），几乎没有数学内容。
  但它是**正确的替换引理**，下游要用它做 `rw`。

  **区分「薄」与「空洞」很重要**：
  - **空洞**（`True`）：去掉后什么也不损失；
  - **薄**（本定理）：内容少，但**不可省略**（可被引用）。

  第 192/193 轮的判定标准在此**需细化**：
  「去掉证明后是否还有信息」判**空洞**；
  而「薄」定理的信息**就是它本身可被引用**。 -/
theorem invalidate_reaches_original_and_transfer [DecidableEq K] (g : DeclGraph K)
    (k : K) (bk : BodyKind) :
    ((∀ d ∈ invalidate g k bk, k ∈ closureAll g 2 [d.key])
      ∧ (∀ (n : Nat) (aL bL : List K) (x : K), aL = bL →
          (x ∈ closureAll g n aL → x ∈ closureAll g n bL))) :=
  ⟨invalidate_keys_in_closureAll g k bk,
   fun n aL bL x hL => mem_closureAll_transfer g n aL bL x hL⟩

end ClosureAllNS

end LipschitzClosureCapstone

end FateV2.Integration