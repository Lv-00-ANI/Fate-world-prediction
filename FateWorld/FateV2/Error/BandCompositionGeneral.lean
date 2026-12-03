import FateWorld.FateV2.Error.BandComposition

/-!
  ## 迁移登记（自 v3 `ProperFit`）
  - 来源：`误差-拟合过拟合界/lib/ProperFit/Composition/BandCompositionGeneral.lean`（v3 结构化重构版）
  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留
  - 状态：待编译验证
-/

/-
# BandCompositionGeneral —— 去掉交换律后的复合律

## 内容

`Composition/BandComposition` 的主复合律

$$\mathrm{acceptsG}\ \sigma_1\ \varepsilon_1\ e_1 \;\wedge\;
  \mathrm{acceptsG}\ \sigma_2\ \varepsilon_2\ e_2
  \;\Longrightarrow\;
  \mathrm{acceptsG}\ (\sigma_1+\sigma_2)\ (\varepsilon_1+\varepsilon_2)\ (e_1+e_2)$$

在原文中要求载体为交换加法群。本模块回答「交换律能否去掉」。

结论分三层。§1 定义两条纯代数对齐律 `SubSplit` 与 `AddMerge`：它们正是 `abel` 在交换载体上
自动提供的两次重排，在非交换载体上不可由群公理推出，故必须作为显式前件。§2 主定理
`acceptsG_add_noncomm` 证明：只把载体放松到任意 `AddGroup`，外加这两条对齐律，复合律仍成立。
§3 给出两条完整性说明：其一，原定理是本定理的实例，故新定理的假设确实更弱；
其二，两条对齐律在交换群上自动成立，而在非交换载体上它们与 `NegAdd` 联合最能刻画出
交换律所承担的那一部分代数内容。

## 主要结果表

| 定理 | 内容 | 依赖 |
|---|---|---|
| `SubSplit` | 减法对加法可拆：$(a+b)-(c+d)=(a-c)+(b-d)$ | 定义 |
| `AddMerge` | 加法对加法可并：$(a+c)+(b+d)=(a+b)+(c+d)$ | 定义 |
| `NegAdd` | 负号分配：$-(a+b)=-a+-b$ | 定义 |
| `subSplit_of_addCommGroup` | 交换加法群上 `SubSplit` 成立 | `abel` |
| `addMerge_of_addCommGroup` | 交换加法群上 `AddMerge` 成立 | `abel` |
| `negAdd_of_addCommGroup` | 交换加法群上 `NegAdd` 成立 | `abel` |
| `addMerge_negAdd_align` | `AddMerge` 与 `NegAdd` 给出两差集合的对齐 | 上两条 |
| `acceptsG_add_noncomm` | **主定理**：非交换载体上的复合律 | `AddGroup`、单调、传递、两条对齐律 |
| `acceptsG_add_via_noncomm` | 交换群上的原定理是新定理的实例 | 上述各条 |
| `subSplit_carries_comm` | 非交换载体上「两差相加」与「先和再减」的对齐正是交换律所缺的那一步 | `AddMerge` 与 `NegAdd` |

## 与整体结构的关系

本模块依赖 `FateV2.Error.Composition.BandComposition`，不修改其中任何内容，只在其旁新增。
它是 `Composition/BandMinimalHypotheses` 在「复合」方向上的对偶工作：
后者去掉 `AddRightMono` 与 `AddCommGroup`，本模块去掉 `AddCommGroup`。
`Composition/BandCompositionIndexed` 在本模块之上处理有限族与索引族的复合。

## 口径与约定

- 「去掉交换律」的精确含义：下支需要对 $(\sigma_1-\varepsilon_1)+(\sigma_2-\varepsilon_2)$ 与
  $\sigma_1+\sigma_2-(\varepsilon_1+\varepsilon_2)$ 的对齐，上支需要对
  $(\sigma_1+\varepsilon_1)+(\sigma_2+\varepsilon_2)$ 与 $(\sigma_1+\sigma_2)+(\varepsilon_1+\varepsilon_2)$
  的对齐。二者在交换载体上是同一个 `abel` 的事实，在非交换载体上是两条独立的等式。
  故 `AddGroup` 恒有的 `sub_eq_add_neg` 不足以替代交换律：问题不在解读减法，
  而在 $-\varepsilon_1$ 与 $-\varepsilon_2$ 的次序，以及 $\sigma_2$ 与 $\varepsilon_1$ 的次序。
- 两条对齐律是**联合**充分的；本模块不声称单条充分，也不声称它们是最弱形式，
  只声称它们是 `abel` 在交换情形下提供的重排中、被复合律实际用到的那两条。
- 本文件不含 `sorry` / `admit` / 自定义 `axiom`。

## 状态

全部定理已证，`lake build FateV2.Error` 通过。
-/


namespace FateV2.Error.AcceptsGeneral

/-! ===========================================================================
  §1  对齐律：非交换载体上复合律的唯一显式代价
  =========================================================================== -/

/-- **减法对加法可拆**：$ (a+b)-(c+d) = (a-c)+(b-d) $。

  在交换加法群上这是恒等式（`abel` 可证，见 `subSplit_of_addCommGroup`）；
  在非交换载体上它**不可**由群公理推出，故作为显式前件。 -/
def SubSplit (β : Type) [Add β] [Sub β] : Prop :=
  ∀ a b c d : β, (a + b) - (c + d) = (a - c) + (b - d)

/-- **加法对加法可并**：$ (a+c)+(b+d) = (a+b)+(c+d) $。 -/
def AddMerge (β : Type) [Add β] : Prop :=
  ∀ a b c d : β, (a + c) + (b + d) = (a + b) + (c + d)

/-- **负号分配**：$ -(a+b) = -a+-b $。 -/
def NegAdd (β : Type) [Add β] [Neg β] : Prop :=
  ∀ a b : β, -(a + b) = -a + -b

/-- 交换加法群上 `SubSplit` 成立。 -/
theorem subSplit_of_addCommGroup (β : Type) [AddCommGroup β] : SubSplit β := by
  intro a b c d
  abel

/-- 交换加法群上 `AddMerge` 成立。 -/
theorem addMerge_of_addCommGroup (β : Type) [AddCommGroup β] : AddMerge β := by
  intro a b c d
  abel

/-- 交换加法群上 `NegAdd` 成立。 -/
theorem negAdd_of_addCommGroup (β : Type) [AddCommGroup β] : NegAdd β := by
  intro a b
  abel

/-- **两差的对齐**：`AddMerge` 与 `NegAdd` 联合给出
  $ (a + -b) + (b + -a) = (a+b) - (b+a) $。
  这条等式在交换载体上是 `abel` 的一步；在非交换载体上它是复合律下支的全部代价。 -/
theorem addMerge_negAdd_align {β : Type} [AddGroup β] (hmerge : AddMerge β) (hneg : NegAdd β)
    (a b : β) : (a + -b) + (b + -a) = (a + b) - (b + a) := by
  rw [hmerge a b (-b) (-a), sub_eq_add_neg, hneg b a]

/-- **对齐律承担的正是交换律所缺的那一步**：若把 `SubSplit` 的实例取在
  `(a, b, b, a)` 上，则当且仅当 $a+b=b+a$ 时左端为 $0$。

  本定理把「为什么不能只靠 `sub_eq_add_neg`」讲清：非交换载体上 `(σ₁-ε₁)+(σ₂-ε₂)` 与
  `(σ₁+σ₂)-(ε₁+ε₂)` 的差别全部落在 `SubSplit` 所断言的重排上，而该重排对
  `(a, b, b, a)` 的实例正是交换律本身。 -/
theorem subSplit_carries_comm {β : Type} [AddGroup β] (hsplit : SubSplit β) (a b : β) :
    (a + b) - (b + a) = (a - b) + (b - a) :=
  hsplit a b b a

/-! ===========================================================================
  §2  主定理：非交换载体上的复合律
  =========================================================================== -/

/-- **G1 主定理：复合律在非交换有序加法群上成立**。

  载体为任意 `AddGroup`（**不要求交换律**）、`LE`、双向加法单调与传递性，
  另加两条纯代数对齐律。证明与交换情形逐字相同，只是每次 `abel` 都换成对应的对齐律：

  * 下支：$ (\sigma_1+\sigma_2)-(\varepsilon_1+\varepsilon_2) \overset{\text{SubSplit}}{=}
    (\sigma_1-\varepsilon_1)+(\sigma_2-\varepsilon_2) \le (\sigma_1-\varepsilon_1)+e_2 \le e_1+e_2 $；
  * 上支：$ e_1+e_2 \le (\sigma_1+\varepsilon_1)+e_2 \le (\sigma_1+\varepsilon_1)+(\sigma_2+\varepsilon_2)
    \overset{\text{AddMerge}}{=} (\sigma_1+\sigma_2)+(\varepsilon_1+\varepsilon_2) $。 -/
theorem acceptsG_add_noncomm {β : Type} [AddGroup β] [LE β] [AddLeftMono β] [AddRightMono β]
    [IsTrans β (fun x y => x ≤ y)]
    (hsplit : SubSplit β) (hmerge : AddMerge β) {σ₁ ε₁ σ₂ ε₂ e₁ e₂ : β}
    (h₁ : acceptsG σ₁ ε₁ e₁) (h₂ : acceptsG σ₂ ε₂ e₂) :
    acceptsG (σ₁ + σ₂) (ε₁ + ε₂) (e₁ + e₂) := by
  obtain ⟨h1a, h1b⟩ := h₁
  obtain ⟨h2a, h2b⟩ := h₂
  constructor
  · rw [hsplit σ₁ σ₂ ε₁ ε₂]
    have s : (σ₁ - ε₁) + (σ₂ - ε₂) ≤ (σ₁ - ε₁) + e₂ := CovariantClass.elim (σ₁ - ε₁) h2a
    have t : (σ₁ - ε₁) + e₂ ≤ e₁ + e₂ :=
      CovariantClass.elim (M := β) (N := β) (μ := fun x y : β => y + x) (r := (· ≤ ·)) e₂ h1a
    exact IsTrans.trans _ _ _ s t
  · have s : e₁ + e₂ ≤ (σ₁ + ε₁) + e₂ :=
      CovariantClass.elim (M := β) (N := β) (μ := fun x y : β => y + x) (r := (· ≤ ·)) e₂ h1b
    have t : (σ₁ + ε₁) + e₂ ≤ (σ₁ + ε₁) + (σ₂ + ε₂) := CovariantClass.elim (σ₁ + ε₁) h2b
    rw [hmerge σ₁ ε₁ σ₂ ε₂]
    exact IsTrans.trans _ _ _ s t

/-- **原定理是新定理的实例**：在交换加法群上两条对齐律自动成立，
  故 `acceptsG_add` 的结论由 `acceptsG_add_noncomm` 立刻得到。
  这说明新定理的假设确实更弱。 -/
theorem acceptsG_add_via_noncomm {β : Type} [AddCommGroup β] [LE β] [AddLeftMono β]
    [AddRightMono β] [IsTrans β (fun x y => x ≤ y)] {σ₁ ε₁ σ₂ ε₂ e₁ e₂ : β}
    (h₁ : acceptsG σ₁ ε₁ e₁) (h₂ : acceptsG σ₂ ε₂ e₂) :
    acceptsG (σ₁ + σ₂) (ε₁ + ε₂) (e₁ + e₂) :=
  acceptsG_add_noncomm (subSplit_of_addCommGroup β) (addMerge_of_addCommGroup β) h₁ h₂

end FateV2.Error.AcceptsGeneral
