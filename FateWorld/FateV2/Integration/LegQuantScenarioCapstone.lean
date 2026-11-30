import FateWorld.FateV2.Predict.LegContribution
import FateWorld.FateV2.Predict.QuantCompletion
import FateWorld.FateV2.Predict.Scenario

/-!
# Integration · Predict · 谁可以去掉（冗余腿），谁在塌缩（商基数），谁决定选择

## 本文件做什么

一次覆盖**三个**假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.LegContribution` | 6 | 腿的**冗余性**（何时一条腿不贡献） |
| `Predict.QuantCompletion` | 6 | 商基数的**塌缩判据** |
| `Predict.Scenario` | 6 | 选择**只由场景列表决定** |

## 消费的定理

`Predict.LegContribution`（namespace `FateV2.Predict.LegContribution`）：
- `redundant_iff_kernel`  冗余 **⟺** 该腿核被其余腿核蕴含（`Iff.rfl`）
- `single_leg_redundant_iff_constant`  `n = 1` 时冗余 **⟺ 常值**
- `constant_leg_drops_out`  **常值腿可从联合核中删去**

`Predict.QuantCompletion`（namespace `FateV2.Predict.QuantCompletion`）：
- `quot_card_eq_card_iff_discrete`  **商不塌缩 ⟺ 关系离散**（`iff`）
- `bridge_quot_card_le_pow`  桥商 **≤** `2^|Graph|`

`Predict.Scenario`（namespace `FateV2.Predict.Scenario`）：
- `no_prob_currently`  无概率 ⟹ **不** `HasProb`
- `choose_depends_only_on_scenarios`  **选择只依赖场景列表**
- `foldl_score_ge_head`  折叠取最大 **≥** 首元素

## 组合的实质

### 主题 A：冗余的定义**就是**「核被其余蕴含」

`redundant_iff_kernel` 的证明是 `Iff.rfl` ——
**即：`Redundant` 的定义本身就是这样，没有额外内容。**

**为什么 `Iff.rfl` 在这里是**信息**而非空洞**：
  它告诉我们**冗余的本质**是「信息的蕴含」——
  不是「数值不重要」，不是「统计上无关」，而是**核（可分辨关系）被决定**。

  **«冗余 = 被蕴含» 这个理解决定了所有下游论证的形状。**

`constant_leg_drops_out` 是**冗余的充分条件**：
若腿 `i` 是常值（`∀ s, f i s = c`），则它可以**从联合核中删去** ——
`(∀ j ≠ i, f j a = f j b) → ∀ j, f j a = f j b`。

**即：常值腿对分辨力**零贡献**。**

`single_leg_redundant_iff_constant` 是**退化情形**：
`n = 1` 时「其余腿」是空集，故冗余的假设**空真**，
于是冗余 **⟺ 常值**。

**为什么这个退化情形重要 —— 它揭示了「空真」的陷阱**：
  在 `n = 1` 时，任何腿都**自动**满足「核被其余蕴含」（空集蕴含一切）。
  若不检查这个退化，会得出「单腿总是冗余」的**荒谬**结论。

  **本定理把「空真」与「真正的冗余」区分开**：
  单腿冗余 **⟺** 常值 —— **有真实条件，不是空真。**

  **«空真前提必须被显式检查» 是本项目的反复教训**
  （第 192 轮 `condRel_contraction_is_vacuous` 的空洞、
  第 189 轮 `hsep_is_nonvacuous` 的非空洞性）。

### 主题 B：商**不**塌缩 ⟺ 关系**离散**

`quot_card_eq_card_iff_discrete`：
`Nat.card (Quotient r) = Nat.card α ↔ ∀ a b, r.r a b → a = b`。

**这是 `iff`，两个方向都证**：
- **正向**（`trivial_of_quot_card_eq_card`）：等基数 ⟹ 关系离散；
- **反向**（`quot_card_eq_card_iff_trivial`）：离散 ⟹ 等基数（商映射是双射）。

**为什么「iff」在这里至关重要**：
  若只有反向（「离散 ⟹ 等基数」），读者会以为**还有别的**情况使基数相等
  （例如某些非离散关系也恰好不合并任何元素？—— 那正是离散的定义）。

  `iff` 排除这种可能：**基数不变的唯一原因就是关系离散。**

  **即：商的塌缩程度被关系完全决定，没有第三种机制。**

`bridge_quot_card_le_pow`：`|Quot (bridgeSetoid bridge)| ≤ 2^|Graph|`。

**这是**上界**，与第 195 轮 `equiv1_quot_card_le_pow` 同型**：
那里的界是 `|Action → Set Resp|`，这里是 `2^|Graph|`。

**两者的共同点**：**界由**类型**决定，与具体关系内容无关。**

### 主题 C：选择只由场景列表决定

`choose_depends_only_on_scenarios`：
若两棵树的 `scenarios` 列表相同，则 `choose` 相同。

**即：`choose` 通过 `scenarios` **因子化** —— 它不读树的其它部分。**

**为什么这是「不依赖」型陈述（与第 176 轮同型）**：
  它不是「`choose` 等于某值」，而是「`choose` **不看**别的字段」。
  这类陈述**界定接口**：算 `choose` 只需场景列表。

  **且它的证明极短**（`unfold Tree.choose; rw [h]`）——
  因为 `choose` 的**定义**就是 `scenarios` 的函数。

  **«定义即因子化» 使这条定理几乎是免费的**，
  但它仍值得写出来：**下游需要用这个等式做 `rw`**（第 194 轮的「薄但不可省」）。

`no_prob_currently`：`s.prob = none ⟹ ¬ s.HasProb`。

**即：无概率的已知 ⟹ 不具备概率。**

**这条与 `known_degeneracy_reference : True := trivial` 形成对照**：
  后者是**字面 `True` 占位**（源文件说明「本模块不重新证明它，只把它指出来」）；
  前者是**真实的条件推理**。

  **⚠ 本文件不把 `known_degeneracy_reference` 纳入任何定理** ——
  它只是**指针**，不是内容（第 192 轮规则的延续：
  空洞命题不以任何形式进入定理列表）。

`foldl_score_ge_head`：`s.score ≤ (fold 取最大).score`。

**即：折叠的结果是**上界**（它是最大值）。**

### 三个模块的共同点

**都在问「谁决定谁」与「谁可以去掉」**：

| 模块 | 问题 | 答案 |
|---|---|---|
| `LegContribution` | 哪条腿可以**去掉**？ | 被其余蕴含的（含常值腿） |
| `QuantCompletion` | 商何时**不塌缩**？ | 关系离散时，且仅此时 |
| `Scenario` | `choose` 由**什么**决定？ | 只由场景列表 |

**三者都是「约化」问题**：
- 前者约化**观测集**（删冗余腿）；
- 中者约化**商**（何时等价于原集）；
- 后者约化**输入**（只需场景列表）。

**«约化的边界在哪里» 是本轮三模块的共同问题** ——
而三者给出的答案都是**精确的 `iff` 或显式条件**，不是经验法则。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace LegQuantScenarioCapstone

/-! ---------------------------------------------------------------------------
  §1  冗余腿：被蕴含、常值、空真陷阱
  --------------------------------------------------------------------------- -/

namespace LegNS

open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.LegContribution

universe u v

variable {SCM : Type u}

/-- ⭐⭐⭐ **冗余的本质是「核被其余蕴含」，且常值腿可删去**。

1. **定义性刻画**：`Redundant f i ↔
   ∀ a b, (∀ j, j ≠ i → (Setoid.ker (f j)) a b) → (Setoid.ker (f i)) a b`（`Iff.rfl`）；
2. **常值腿可删**：若 `f i` 恒等于 `c`，则
   `(∀ j ≠ i, f j a = f j b) → ∀ j, f j a = f j b`。

**为什么 `Iff.rfl` 在这里是**信息**而非空洞**：
  它告诉我们**冗余的本质**是「信息的蕴含」——
  不是「数值不重要」，不是「统计无关」，而是**核（可分辨关系）被决定**。

  **«冗余 = 被蕴含» 这个理解决定了所有下游论证的形状。**

**第 2 条是冗余的**充分条件**：
  常值腿对分辨力**零贡献**，故可从联合核中删去。 -/
theorem redundancy_is_entailment {n : ℕ} {F : Fin n → Type v}
    (f : ∀ i, SCM → F i) (i : Fin n) {c : F i}
    (hc : ∀ s : SCM, f i s = c) {a b : SCM}
    (h : ∀ j, j ≠ i → f j a = f j b) :
    ((Redundant f i ↔
        ∀ a b, (∀ j, j ≠ i → (Setoid.ker (f j)) a b) → (Setoid.ker (f i)) a b)
      ∧ (∀ j, f j a = f j b)) :=
  ⟨redundant_iff_kernel f i, constant_leg_drops_out f i c hc h⟩

/-- ⭐⭐⭐ **`n = 1` 的退化：冗余 ⟺ 常值（空真陷阱的显式排除）**。

`Redundant f i ↔ ∀ a b : SCM, f i a = f i b`（`f : ∀ _ : Fin 1, SCM → SCM`）。

**为什么这个退化情形重要 —— 它揭示了「空真」的陷阱**：
  `n = 1` 时「其余腿」是**空集**，故冗余的假设
  （`∀ j ≠ i, ...`）**空真**成立。

  若不检查这个退化，会得出「**单腿总是冗余**」的**荒谬**结论。

  本定理把「空真」与「真正的冗余」区分开：
  **单腿冗余 ⟺ 常值** —— 有**真实条件**，不是空真。

  **«空真前提必须被显式检查» 是本项目的反复教训**
  （第 192 轮 `condRel_contraction_is_vacuous` 的空洞、
  第 189 轮 `hsep_is_nonvacuous` 的非空洞性）。 -/
theorem single_leg_vacuous_trap (f : ∀ _ : Fin 1, SCM → SCM) (i : Fin 1) :
    (Redundant f i ↔ ∀ a b : SCM, f i a = f i b) :=
  single_leg_redundant_iff_constant f i

end LegNS

/-! ---------------------------------------------------------------------------
  §2  商基数：不塌缩 ⟺ 离散
  --------------------------------------------------------------------------- -/

namespace QuantNS

open FateV2.Model
open FateV2.Modeling
open FateV2.Predict
open FateV2.Predict.QuantCompletion

universe u v

/-- ⭐⭐⭐ **商不塌缩 **⟺** 关系离散（两个方向都证）**。

`Nat.card (Quotient r) = Nat.card α ↔ ∀ a b : α, r.r a b → a = b`。

**为什么「`iff`」比单向强得多**：
  若只有「离散 ⟹ 等基数」，读者会以为**还有别的**情况使基数相等。

  `iff` 排除这种可能：**基数不变的唯一原因就是关系离散。**

  **即：商的塌缩程度被关系完全决定，没有第三种机制。**

  这与第 195 轮 `equiv1_quot_card_le_pow`（只给上界）对照：
  那里是**不等式**（界），这里是**等式判据**（充要）。 -/
theorem quotient_does_not_collapse_iff_discrete [Finite α] (r : Setoid α) :
    (Nat.card (Quotient r) = Nat.card α ↔ ∀ a b : α, r.r a b → a = b) :=
  quot_card_eq_card_iff_discrete r

/-- ⭐⭐ **桥商的固定上界（与第 195 轮同型）**。

`Nat.card (Quotient (bridgeSetoid bridge)) ≤ 2 ^ (univ : Set Graph).ncard`。

**与第 195 轮 `equiv1_quot_card_le_pow` 的共同点**：
**界由**类型**决定，与具体关系内容无关。**

  第 195 轮：`≤ |Action → Set Resp|`
  本轮：`≤ 2^|Graph|`

  **两者都说明：商的规模被**载体类型**约束，而不被关系的具体形状约束。** -/
theorem bridge_quotient_fixed_bound [Finite SCM] {Graph : Type v} [Finite Graph]
    (bridge : Graph → Set SCM) :
    (Nat.card (Quotient (FateV2.Predict.BridgeQuotient.bridgeSetoid bridge))
        ≤ 2 ^ (Set.univ : Set Graph).ncard) :=
  bridge_quot_card_le_pow bridge

end QuantNS

/-! ---------------------------------------------------------------------------
  §3  场景：选择只由场景列表决定
  --------------------------------------------------------------------------- -/

namespace ScenarioNS

open FateV2.Predict
open FateV2.Predict.Scenario

universe u

variable {State : Type u}

/-- ⭐⭐⭐ **选择只由场景列表决定，且无概率 ⟹ 不具概率**。

1. **因子化**：`t₁.scenarios = t₂.scenarios ⟹ t₁.choose = t₂.choose`；
2. **无概率**：`s.prob = none ⟹ ¬ s.HasProb`。

**为什么第 1 条是「不依赖」型陈述（与第 176 轮同型）**：
  它不是「`choose` 等于某值」，而是「`choose` **不看**树的其它字段」。
  这类陈述**界定接口**：算 `choose` 只需场景列表。

  且证明极短（`unfold Tree.choose; rw [h]`）——
  因为 `choose` 的**定义**就是 `scenarios` 的函数。

  **«定义即因子化» 使这条定理几乎是免费的**，
  但它仍值得写出来：**下游需要用这个等式做 `rw`**
  （第 194 轮的「薄但不可省」）。

**⚠ 对照**：同文件的 `known_degeneracy_reference : True := trivial`
是**字面 `True` 占位**（源文件说明「本模块不重新证明它，只把它指出来」）。
**本文件不把它纳入任何定理** —— 它只是**指针**，不是内容
（第 192 轮规则的延续：空洞命题不以任何形式进入定理列表）。 -/
theorem choose_factorizes_and_prob_absent (t₁ t₂ : FateV2.Predict.Tree State) (s : Scenario State)
    (h : t₁.scenarios = t₂.scenarios) (hp : s.prob = none) :
    ((t₁.choose = t₂.choose) ∧ (¬ s.HasProb)) :=
  ⟨choose_depends_only_on_scenarios t₁ t₂ h, no_prob_currently s hp⟩

/-- ⭐⭐ **折叠取最大的上界性**。

`s.score ≤ (rest.foldl (fun acc x => if acc.score ≤ x.score then x else acc) s).score`。

**即：折叠的结果是**上界**（它是最大值）。**

  这是 `foldl` + `if` 的**不变量**陈述 ——
  每一步都保持「当前值 ≥ 初始值」。 -/
theorem foldl_max_is_upper_bound (s : Scenario State) (rest : List (Scenario State)) :
    (s.score ≤ (rest.foldl (fun acc x => if acc.score ≤ x.score then x else acc) s).score) :=
  foldl_score_ge_head s rest

end ScenarioNS

end LegQuantScenarioCapstone

end FateV2.Integration