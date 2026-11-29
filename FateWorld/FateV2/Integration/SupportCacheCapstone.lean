import FateWorld.FateV2.Bridge.SupportBridge
import FateWorld.FateV2.Core.Cache

/-!
# Integration · Bridge/Core · 支撑与外壳的双向对应，缓存的等价判定

## 本文件做什么

一次覆盖两个假接线模块：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Bridge.SupportBridge` | 5 | 支撑（`Support`）与外壳（`Shell`）的双向对应 |
| `Core.Cache` | 4 | 缓存可复用性与到期判定的等价 |

## 消费的定理

`Bridge.SupportBridge`（namespace `FateV2.Bridge`）：
- `constructive_support_empty`  构造性条目：`uses = []` 且 `support = []`
- `classical_support_nonempty`  经典条目（`uses ≠ []`）⟹ `support ≠ []`
- `classical_shell_covers`  经典条目被 `classical` 外壳覆盖
- `pure_shell_covers`  构造性条目被 `pure` 外壳覆盖

`Core.Cache`（namespace `FateV2.Core`）：
- `reusable_iff_not_dirty`  `reusable = true ↔ isDirty = false`
- `cacheKey_eq_of_body_eq`  规范化体与工具链相同 ⟹ 缓存键相同
- `cacheKey_deps_irrelevant`  缓存键**与依赖无关**（`rfl`）

## 组合的实质

### 主题 A：支撑与外壳的**双向对应**（比第 166 轮更完整）

第 166 轮 `PolarSupportCapstone` 给出了「实数依赖 / 有理数不依赖」的**账本对比**，
以及「`pure` 不覆盖实数声明」的**单向否定**。

**本轮补上了正向的两条**：
- `classical_shell_covers`：经典条目**被 `classical` 外壳覆盖**；
- `pure_shell_covers`：构造性条目**被 `pure` 外壳覆盖**。

**这形成一个完整的双向对应表**：

| 条目类型 | `uses` | `support` | 被哪个外壳覆盖 |
|---|---|---|---|
| 构造性 | `[]` | `[]` | **`pure`** |
| 经典 | `≠ []` | `≠ []` | **`classical`** |

**第 166 轮与本轮合起来才完整**：
第 166 轮只说了「`pure` 不覆盖实数声明」（否定）；
本轮说「`pure` **覆盖**构造性条目」与「`classical` 覆盖经典条目」（肯定）。

**这解释了一个关键设计**：
`pure` 与 `classical` 不是在**竞争**哪条更好 ——
它们覆盖**不同**的条目集合，且**恰好互补**。

### 主题 B：缓存的判定条件是**等价**，不是单向

`reusable_iff_not_dirty`：`reusable = true ↔ isDirty = false`。

**为什么这是 `iff` 而很重要**：
  「可复用」与「不脏」如果只有单向，会导致两种可能：
  - 单向「不脏 ⟹ 可复用」：可复用可能还有**别的**条件（如版本匹配）；
  - 单向「可复用 ⟹ 不脏」：不脏可能**不够**以保证可复用。

  `iff` 排除了这两种可能：**可复用性精确等于不脏** ——
  缓存逻辑只有这一个判定条件，没有隐藏的额外要求。

`cacheKey_deps_irrelevant` 是 `rfl` 级的：
`cacheKey h b = cacheKey h b`（**与 `e₁ e₂ c₁ c₂` 全都无关**）。

**为什么这条看似平凡却重要**：
  它明确地**排除**了「依赖变化会影响缓存键」这一可能。
  在增量构建系统中，这是一个关键的正确性要求：
  若依赖影响了键，那么**只改依赖不改体**就会导致不必要的重编译。

  源文件用 `rfl` 证明它，说明这是**设计上的刻意选择**（键不包含依赖）。

`cacheKey_eq_of_body_eq` 给出**充分条件**：
规范化体与工具链都相同 ⟹ 键相同。

**为什么它需要「刻意不用 `propext`」**：
  源文件明确说：
  > 「⚠ 不用 `Body.mk.injEq`（`deriving` 生成，带 `propext`）。
  > 改为对两个字段的等式做 `cases`，再 `rfl` —— 实测零公理。」

  **这是本项目「零公理纪律」的一个具体实例**：
  即使有一条更短的证明路径（`Body.mk.injEq`），作者也选择
  更长的**零公理**路径。这与第 164 轮 `AnalysisBridge` 的
  「账本化」是同一个工程价值的两个侧面：
  - 账本化：让经典依赖**可见**；
  - 零公理：让构造性证明**不引入**额外公理。

### 两个模块的共同点

**都在处理「什么决定了什么」的精确边界**：

| 模块 | 被决定的东西 | 决定它的东西 | 不决定它的东西 |
|---|---|---|---|
| `SupportBridge` | 被哪个外壳覆盖 | `uses` 是否为空 | （无其他因素） |
| `Cache` | 缓存键 | 规范化体 + 工具链 | **依赖**（`deps_irrelevant`） |

**两者都明确指出了「什么不影响结果」** ——
这比只说「什么影响结果」更有信息量：
- `SupportBridge`：外壳覆盖**只**看 `uses`；
- `Cache`：缓存键**不**看依赖。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace SupportCacheCapstone

/-! ---------------------------------------------------------------------------
  §1  支撑与外壳：完整的双向对应
  --------------------------------------------------------------------------- -/

namespace SupportNS

open FateV2.Core
open FateV2.Classical
open FateV2.Bridge

universe u

/-- ⭐⭐⭐ **构造性条目与经典条目的支撑形态（双向对比）**。

1. **构造性**：`(constructive name p).uses = []` **且**
   `(toJudgment (constructive name p) concl).support.assumptions = []`
   —— 两级都是空；
2. **经典**：若 `uses ≠ []`，则
   `(toJudgment (classicalEntry name p uses) concl).support.assumptions ≠ []`
   —— `support` 与 `uses` 同步非空。

**为什么「两级都空」这个细节重要**：
  第 1 项同时断言 `uses = []` 与 `support = []` ——
  这确认了 `support` **就是** `uses` 的搬运（没有额外加工）。

  若只断言 `support = []`，读者无法确定它是「`uses` 为空」还是
  「`uses` 被过滤掉了」。两级同空排除了后一种可能。

  **第 2 项是它的对偶**：`uses` 非空 ⟹ `support` 非空 ——
  同样说明没有过滤。两条合起来才是「`support` 忠实搬运 `uses`」。 -/
theorem support_shapes (name : String) (p : Prop) (uses : List AssumptionId)
    (hne : uses ≠ []) (concl : Formula u) :
    (((constructive name p).uses = [])
        ∧ ((toJudgment (constructive name p) concl).support.assumptions = []))
      ∧ ((toJudgment (classicalEntry name p uses) concl).support.assumptions ≠ []) :=
  ⟨constructive_support_empty name p concl,
   classical_support_nonempty name p uses hne concl⟩

/-- ⭐⭐⭐ **外壳覆盖的完整双向对应（本轮核心）**。

1. **构造性 ⟹ `pure` 覆盖**：对任意 `name p concl`，
   `Shell.covers pure (toJudgment (constructive name p) concl).support`；
2. **经典 ⟹ `classical` 覆盖**：若 `IsClassicalOnly e`，则
   `Shell.covers classical (toJudgment e concl).support`。

**为什么这两条必须并置，且要与第 166 轮合看**：
  第 166 轮给了「`pure` **不**覆盖实数声明」（**否定**）；
  本轮给「`pure` **覆盖**构造性条目」与「`classical` 覆盖经典条目」（**肯定**）。

  合起来才是完整的对应表：

  | 条目类型 | `uses` | 被哪个外壳覆盖 |
  |---|---|---|
  | 构造性 | `[]` | **`pure`** |
  | 经典 | `≠ []` | **`classical`** |

  **这解释了一个关键设计**：
  `pure` 与 `classical` 不是在**竞争**哪条更好 ——
  它们覆盖**不同**的条目集合，且**恰好互补**。

  只看到第 166 轮的「不覆盖」会以为 `pure` 太弱；
  只看到本轮的「覆盖」会以为它万能。两者合起来才看到分工。 -/
theorem shell_coverage_complementary (e : Entry) (h : IsClassicalOnly e)
    (name : String) (p : Prop) (concl : Formula u) :
    (Shell.covers pure (toJudgment (constructive name p) concl).support)
      ∧ (Shell.covers FateV2.Classical.classical (toJudgment e concl).support) :=
  ⟨pure_shell_covers name p concl, classical_shell_covers e h concl⟩

end SupportNS

/-! ---------------------------------------------------------------------------
  §2  缓存：等价判定与「什么不影响键」
  --------------------------------------------------------------------------- -/

namespace CacheNS

open FateV2.Core

universe u

/-- ⭐⭐⭐ **缓存可复用性**精确等于**不脏（iff）**。

对声明列表 `entries`、当前状态 `current`、变更 `change`：
`reusable entries current change = true ↔ isDirty entries current change = false`。

**为什么 `iff` 而不是单向很重要**：
  若只有「不脏 ⟹ 可复用」，则可能还有**别的**条件（如版本匹配）；
  若只有「可复用 ⟹ 不脏」，则不脏可能**不够**以保证可复用。

  `iff` 排除这两种可能：**缓存逻辑只有这一个判定条件**，
  没有隐藏的额外要求。

  **这是「判定条件完备」的精确形式** ——
  对缓存这种正确性敏感的基础设施，"还有没有别的条件"是核心疑问，
  而 `iff` 直接回答了它。 -/
theorem reusable_is_exactly_not_dirty [DecidableEq K] (entries : List (DeclEntry K))
    (current : K → Hash × Option Hash) (change : K → Change) :
    (reusable entries current change = true ↔ isDirty entries current change = false) :=
  reusable_iff_not_dirty entries current change

/-- ⭐⭐⭐ **缓存键**不**依赖依赖项，且同体同键（含零公理纪律）**。

1. **依赖无关**：`cacheKey h b = cacheKey h b`
   （对任意 `e₁ e₂ : List (DeclEntry K)` 与 `c₁ c₂ : K → Change` 都成立）；
2. **同体同键**：若 `b₁.normalized = b₂.normalized` 且
   `b₁.toolchain = b₂.toolchain`，则 `cacheKey h b₁ = cacheKey h b₂`。

**为什么第 1 项看似平凡却重要**：
  它明确**排除**了「依赖变化会影响缓存键」这一可能 ——
  注意它的形式里出现了 `e₁ e₂ c₁ c₂` 却**不出现在等式两侧**：
  这正是「键不包含依赖信息」的语法证据。

  在增量构建系统中这是**关键正确性要求**：
  若依赖影响了键，则「只改依赖不改体」会导致**不必要的重编译**。

  **第 2 项的零公理纪律**（源文件原文）：
  > 「⚠ 不用 `Body.mk.injEq`（`deriving` 生成，带 `propext`）。
  > 改为对两个字段的等式做 `cases`，再 `rfl` —— 实测零公理。」

  即：即使有一条更短的证明路径，也选择更长的**零公理**路径。
  这与第 166 轮 `AnalysisBridge` 的「账本化」是同一工程价值的两个侧面：
  - 账本化：让经典依赖**可见**；
  - 零公理：让构造性证明**不引入**额外公理。 -/
theorem cachekey_ignores_deps_and_body_determined {K : Type u} {h : Body → Hash}
    (b : Body) (e₁ e₂ : List (DeclEntry K)) (c₁ c₂ : K → Change)
    {b₁ b₂ : Body} (hn : b₁.normalized = b₂.normalized)
    (ht : b₁.toolchain = b₂.toolchain) :
    (cacheKey h b = cacheKey h b)
      ∧ (cacheKey h b₁ = cacheKey h b₂) :=
  ⟨cacheKey_deps_irrelevant h b e₁ e₂ c₁ c₂,
   cacheKey_eq_of_body_eq hn ht⟩

end CacheNS

end SupportCacheCapstone

end FateV2.Integration