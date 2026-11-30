import FateWorld.FateV2.Predict.ParametricEquiv
import FateWorld.FateV2.Core.Binder

/-!
# Integration · Predict/Core · 何时可「下降」到商，何时结构操作是恒等

## 本文件做什么

一次覆盖两个假接线模块（均为 **0 stub**）：

| 源模块 | 真实定理 | 内容 |
|---|---:|---|
| `Predict.ParametricEquiv` | 9 | 桥关系在**商上良定义**的充分条件 |
| `Core.Binder` | 8 | 重名 / 提升的**恒等性**与数值项的构造子分派 |

## 消费的定理

`Predict.ParametricEquiv`（namespace `FateV2.Predict.ParametricEquiv`）：
- `fullBridgeSetoid_eq_univ`  全桥等价 = 限制在 `univ` 上的等价
- `qDetermined_descends`  **`Q`-确定 ⟹ 可下降**（核心）
- `descends_self_on_Q`  参考桥在 `Q` 上可下降

`Core.Binder`（namespace `FateV2.Core`）：
- `TermExt.numeric_bvar`  de Bruijn 索引**是**数值项
- `TermExt.not_numeric_lam`  **`lam` 不是**数值项
- `TermExt.rename_id`  恒等重名 = 恒等（经 `iterRen 0`）
- `TermExt.rename_id_iter`  `iterRen k` 保持项不变

## 组合的实质

### 主题 A：`Q`-确定 ⟹ 可下降 —— 良定义的**充分条件**

`qDetermined_descends`：若对每个 `g`，`bridge g` 的成员关系
**只依赖 `Q` 的某个子集 `Qg ⊆ Q`**，则 `b` 在 `~_Q`-类上**良定义**
（`DescendsOn bridge Q b`）。

**证明机制值得注意**：
  若 `s₁ ~_Q s₂`（即在所有 `q ∈ Q` 上一致），
  则对 `q ∈ Qg ⊆ Q` 也一致 ⟹ `s ∈ bridge q` 的真值不变 ⟹ 成员关系不变。

  **即：「只依赖 `Q` 的一部分」+「`~_Q` 是全 `Q` 上的一致」
  ⟹ 「在类上不变」。**

**为什么这是「良定义」的典型形式**：
  在商上定义函数/关系的**唯一**障碍是「类内取值不同」。
  本定理给出**排除该障碍的充分条件**：
  只要依赖集落在**等价定义所用的那个 `Q` 之内**，就安全。

  **即：等价关系的「分辨率」必须覆盖依赖的「范围」。**

**这个条件不可省（方向容易搞反）**：
  若依赖集**超出** `Q`（存在 `q ∉ Q` 被依赖），
  则 `~_Q` 无法区分该 `q` 的差异 ⟹ 类内可能取值不同 ⟹ 下降失败。

  所以正确的方向是 `Qg ⊆ Q`（**依赖集在等价范围内**），
  而不是反向。**这是「良定义」类定理的常见陷阱。**

`fullBridgeSetoid_eq_univ` 是一个**退化情形**：
全桥等价 `fullBridgeSetoid bridge` **就是** `bridgeSetoidOn bridge Set.univ`。

**即：当 `Q = univ`（不限制）时，两种等价定义重合。**

**这个退化情形的价值**：
  它说明 `bridgeSetoidOn` 是 `fullBridgeSetoid` 的**推广** ——
  后者是前者在 `Q = univ` 的特例。

  于是关于 `bridgeSetoidOn` 的定理**自动适用于** `fullBridgeSetoid`。

### 主题 B：重名的恒等性 —— 结构操作的**基态**

`TermExt.rename_id`：`rename (fun n => n) e = e`（**恒等重名 = 恒等**）。

`TermExt.rename_id_iter`：`∀ k e, rename (iterRen k) e = e`
（对**任意**起始层级 `k` 都是恒等）。

**为什么需要 `iterRen k` 这个"带层级"的版本**：
  `lam` 与 `let_` 会**提升层级**（`bvar` 索引 +1）。
  所以进入 `lam b` 时，必须用 `iterRen (k+1)` 而不是 `iterRen k`。

  **若只有 `k = 0` 的版本，无法在 `lam` 内部递归** ——
  这正是 `rename_id_iter` 对 `k` 做归纳的原因。

**证明结构与项结构的一致性**：
  `| k, .lift t => rfl`（提升不涉及变量）
  `| k, .lam b => congrArg lam (rec (k+1) b)`（层级 +1）
  `| k, .app f a => 两处 `congrArg` + `trans`

  **即：证明的递归形状与项的形状**一一对应**。

  **这是结构归纳法在语法项上的标准应用**：
  每条构造子对应一个分支，且分支的类型与构造子的元数匹配。

`numeric_bvar` 与 `not_numeric_lam` 是**构造子分派**的对照：
- `bvar n` **是**数值项（可以塞进 `add`）；
- `lam b` **不是**数值项（函数抽象不能当数值用）。

**为什么这对对照有内容**：
  `Numeric` 是按构造子定义的谓词（`def Numeric : TermExt L → Prop` 分情况）。
  两条定理**一起**确认了它**真的把 `bvar` 与 `lam` 分开** ——
  而不是「全都真」或「全都假」。

  **若只有 `numeric_bvar`，无法排除「`Numeric` 恒真」；
  加上 `not_numeric_lam` 才确认它是有区分力的谓词。**

  **这与第 189 轮 `hsep_is_nonvacuous`（前件有真有假）、
  第 190 轮「`trivial` 与 `rfl` 内容天差地别」是同一族纪律**：
  **有区分力的谓词必须给出两侧的例子。**

### 两个模块的共同点

**都在处理「何时某操作不改变语义」**：

| 模块 | 操作 | 不改变的条件 |
|---|---|---|
| `ParametricEquiv` | 桥在商上取值 | 依赖集 ⊆ `Q` |
| `Binder` | 重名 | 映射是恒等 |

**两者都是「不变性」问题，但一个在**语义层**（商上良定义），
一个在**语法层**（重名不改变项）。**

**且两者都需要精确的条件**：
- 前者需要 `Qg ⊆ Q`；
- 后者需要 `iterRen` 的层级随 `lam`/`let_` 递增。

**«不变性总是有条件的» 是本项目反复出现的主题。**

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ParametricBinderCapstone

/-! ---------------------------------------------------------------------------
  §1  桥在商上良定义：依赖集必须落在等价范围内
  --------------------------------------------------------------------------- -/

namespace ParamNS

open FateV2.Predict
open FateV2.Predict.ParametricEquiv

universe u v

variable {Graph : Type u} {SCM : Type v}

/-- ⭐⭐⭐ **`Q`-确定 ⟹ 可下降（良定义的充分条件）**。

若对每个 `g` 都存在 `Qg ⊆ Q` 使
`s ∈ b g ↔ ∀ q ∈ Qg, s ∈ bridge q`，
则 `b` 在 `~_Q`-类上**良定义**（`DescendsOn bridge Q b`）。

**证明机制**：
  若 `s₁ ~_Q s₂`（在所有 `q ∈ Q` 上一致），
  则对 `q ∈ Qg ⊆ Q` 也一致 ⟹ 成员关系真值不变 ⟹ 类内取值相同。

  **即：「只依赖 `Q` 的一部分」+「`~_Q` 是全 `Q` 上的一致」
  ⟹ 「在类上不变」。**

**为什么这是「良定义」的典型形式，且方向不可搞反**：
  在商上定义关系的**唯一**障碍是「类内取值不同」。
  本定理用「依赖集 ⊆ 等价定义范围」排除它。

  **即：等价关系的「分辨率」必须覆盖依赖的「范围」。**

  ⚠ **方向陷阱**：若依赖集**超出** `Q`（存在 `q ∉ Q` 被依赖），
  则 `~_Q` 无法区分该 `q` 的差异 ⟹ 下降**失败**。
  正确方向是 `Qg ⊆ Q`，**不是**反向。
  **这是「良定义」类定理最常见的错误。** -/
theorem qdetermined_gives_welldefined (bridge : Bridge Graph SCM) (Q : Set Graph)
    (b : Bridge Graph SCM)
    (h : ∀ g, ∃ Qg ⊆ Q, ∀ s, s ∈ b g ↔ ∀ q ∈ Qg, s ∈ bridge q) :
    DescendsOn bridge Q b :=
  descends_of_fiber_determined bridge Q b h

/-- ⭐⭐⭐ **退化情形：`Q = univ` 时两种等价定义重合**。

`fullBridgeSetoid bridge = bridgeSetoidOn bridge Set.univ`。

**为什么这个退化情形有价值**：
  它说明 `bridgeSetoidOn` 是 `fullBridgeSetoid` 的**推广** ——
  后者是前者在 `Q = univ` 的特例。

  **于是关于 `bridgeSetoidOn` 的定理自动适用于 `fullBridgeSetoid`**。

  **«把特殊情形识别为一般情形的实例» 是减少重复定理的标准手法** ——
  比「为两种情况各写一套」更易维护。

  这与第 192 轮 `condRel_contraction_is_vacuous` 的退化不同：
  那里的退化是**空洞**（无内容）；
  这里的退化是**有益的**（统一了两个定义）。 -/
theorem univ_case_unifies (bridge : Bridge Graph SCM) :
    (fullBridgeSetoid bridge = bridgeSetoidOn bridge Set.univ) :=
  fullBridgeSetoid_eq_univ bridge

end ParamNS

/-! ---------------------------------------------------------------------------
  §2  重名：恒等性及其层级处理
  --------------------------------------------------------------------------- -/

namespace BinderNS

open FateV2.Core

universe u

/-- ⭐⭐⭐ **恒等重名 = 恒等，且对任意起始层级成立**。

1. **`k = 0` 版**：`rename (fun n => n) e = e`；
2. **任意 `k` 版**：`∀ k e, rename (iterRen k) e = e`。

**为什么需要「带层级」的第 2 条**：
  `lam` 与 `let_` 会**提升层级**（`bvar` 索引 +1）。
  所以进入 `lam b` 时必须用 `iterRen (k+1)` 而非 `iterRen k`。

  **若只有 `k = 0` 的版本，无法在 `lam` 内部递归** ——
  这正是第 2 条对 `k` 做归纳的原因。

  **第 1 条是第 2 条在 `k = 0` 的特例**（与 §1 的退化结构相同）。

**证明结构与项结构的一致性**：
  `.lift t => rfl`（提升不涉及变量绑定）
  `.lam b => congrArg lam (rec (k+1) b)`（层级 +1）
  `.app f a => 两处 `congrArg` + `trans`

  **即：结构归纳的递归形状与语法项的形状**一一对应**。** -/
theorem rename_identity_at_all_levels {L : Type u} (e : TermExt L) :
    ((TermExt.rename (fun n => n) e = e)
      ∧ (∀ (k : Nat) (e' : TermExt L), TermExt.rename (iterRen k) e' = e')) :=
  ⟨TermExt.rename_id e, TermExt.rename_id_iter⟩

/-- ⭐⭐⭐ **数值项谓词**真的**区分构造子（两侧例子都给出）**。

1. **正面**：`Numeric (.bvar n)` —— de Bruijn 索引**是**数值项；
2. **负面**：`¬ Numeric (.lam b)` —— **`lam` 不是**数值项。

**为什么这对对照有内容 —— 不能只给一侧**：
  `Numeric` 是按构造子分情况定义的谓词。
  两条定理**一起**确认它**真的把 `bvar` 与 `lam` 分开** ——
  而不是「全都真」或「全都假」。

  **若只有 `numeric_bvar`，无法排除「`Numeric` 恒真」；
  加上 `not_numeric_lam` 才确认它是有区分力的谓词。**

  **这与第 189 轮 `hsep_is_nonvacuous`（前件有真有假）、
  第 190 轮「`trivial` 与 `rfl` 内容天差地别」是同一族纪律**：
  **有区分力的谓词必须给出两侧的例子。** -/
theorem numeric_separates_constructors {L : Type u} (n : Nat) (b : TermExt L) :
    (TermExt.Numeric (.bvar (L := L) n))
      ∧ (¬ TermExt.Numeric (.lam (L := L) b)) :=
  ⟨TermExt.numeric_bvar n, TermExt.not_numeric_lam b⟩

end BinderNS

end ParametricBinderCapstone

end FateV2.Integration