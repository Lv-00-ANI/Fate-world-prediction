import FateWorld.FateV2.Predict.PushCorrectness

/-!
# Integration · Predict · 推前合并的正确性（质量 / 支集 / 不重复 / 长度）

## 本文件做什么

`Predict/PushCorrectness.lean` 有 **35 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中六条，围绕 `ValidPush` 这一契约：

| 定理 | 内容 |
|---|---|
| `keyOf_addAt_hit` | 命中时键序不变 |
| `keyOf_addAt_miss` | 未命中时键前插 |
| `distEq_iff` | 分布相等 ⟺ 质量与长度相等 |
| `validPush_is_distribution` | `ValidPush` 展开为三条义务 |
| `allPos_not_sufficient_for_iff` | 全正**不足**以判定单射 |
| `pushMerge_len_le` | 合并后键数不增 |

## 组合的实质

**`ValidPush` 的三条义务**（`validPush_is_distribution`）：
质量守恒（`mass`）、支集受控（`support`）、键不重复（`nodup`）。
**三条缺一不可**：「推前仍是一个分布」需要全部 ——
只保质量会允许重复键，只保支集会允许质量漂移。

**长度界 `pushMerge_len_le` 是这三条的**计数版本**：
它说明合并不产生新键，因此长度**单调不增**。
这从**数量维度**印证了 `nodup` 义务 ——
若合并产生重复键，长度就可能超过原列表。

**`allPos_not_sufficient_for_iff` 是一条**否定**结果**：
「全正」（`AllPos`）看起来是判定 `zcollapse` 单射的强条件，
实际上**不够**。它与前面几条并置，说明
「局部看起来够强的条件，在全局判定上可能失效」——
这与 `SplitFromDAGCapstone` / `BridgeZipACapstone` 的反例模式一致。

**`distEq_iff` 值得单列**：它把「两个分布相等」这个**语义**问题，
退化成「两个自然数与长度相等」的**算术**问题 ——
下游做 `decide`/`omega` 时可以直接用。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace PushCorrectnessCapstone

open FateV2.Modeling
open FateV2.Predict

/-- ⭐⭐ **键插入的两种情形：命中不改，未命中前插**。

对 `beq`、目标键 `b`、列表 `l = (a,c) :: tl`：
1. 若 `beq a b = true`（命中），则 `keyOf (addAt beq b w l) = keyOf l`（键序不变）；
2. 若 `beq a b = false`（未命中），则 `keyOf (addAt beq b w l) = a :: keyOf (addAt beq b w tl)`
   （当前键保留，继续向后插入）。

**为什么必须并置**：这是 `addAt` 递归定义的**两个分支**。
只给命中分支不知道未命中时做什么；只给未命中分支不知道命中时
「键序不变」这一关键性质。两条合起来才是 `addAt` 的完整行为契约，
也是 `nodup` 义务得以维持的**归纳步**。 -/
theorem addAt_two_branches {β : Type} (beq : β → β → Bool) (b : β) (w : Nat)
    (l : List (β × Nat)) (a : β) (c : Nat) (tl : List (β × Nat))
    (hl : l = (a, c) :: tl) :
    (beq a b = true → keyOf (addAt beq b w l) = keyOf l)
      ∧ (beq a b = false →
          keyOf (addAt beq b w l) = a :: keyOf (addAt beq b w tl)) := by
  subst hl
  exact ⟨fun h => keyOf_addAt_hit beq b w ((a, c) :: tl) a c tl rfl h,
         fun h => keyOf_addAt_miss beq b w ((a, c) :: tl) a c tl rfl h⟩

/-- ⭐⭐⭐ **`ValidPush` 的三条义务，及其计数版本**。

1. **质量守恒**：`sumN L'.wt = sumN L.wt`；
2. **键不重复**：`L'.vals.Nodup`；
3. **支集受控**：`∀ z ∈ L'.vals, ∃ x ∈ L.vals, f x = z`；
4. **长度不增**：`(pushMerge f L).wt.length ≤ L.vals.length`。

**为什么四条必须并置**：
  第 1–3 条是 `ValidPush` 的**契约**（推前结果仍是同一个分布）；
  第 4 条是它的**计数推论** —— 长度单调不增正是「不产生新键」的
  数量表现。

  只引 1–3 看不出「合并不膨胀」这一工程量性质；
  只引第 4 条则不知道它由 `nodup` 保证。
  并置后「语义义务 + 计数界」的完整契约才成立。 -/
theorem validPush_obligations_and_length {α β : Type} [DecidableEq β]
    {f : α → β} {L : DiscLaw α} {L' : DiscLaw β} (h : ValidPush f L L') :
    (sumN L'.wt = sumN L.wt)
      ∧ L'.vals.Nodup
      ∧ (∀ z ∈ L'.vals, ∃ x ∈ L.vals, f x = z)
      ∧ ((pushMerge f L).wt.length ≤ L.vals.length) := by
  obtain ⟨hmass, hnodup, hsupp⟩ := validPush_is_distribution h
  exact ⟨hmass, hnodup, hsupp, pushMerge_len_le f L⟩

/-- ⭐⭐⭐ **分布相等的算术化，与「全正不足」的反例**。

1. **语义降为算术**：`DistEq L₁ L₂ ↔ (sumN L₁.wt = sumN L₂.wt ∧ L₁.wt.length = L₂.wt.length)`
   —— 分布相等退化为**两个自然数与长度**的比较；
2. **全正不足**：`AllPos posLaw ∧ ¬ InjOn zcollapse posLaw`
   —— 「全正」这一看似很强的条件，**不足**以判定 `zcollapse` 单射。

**为什么必须并置**：
  第 1 条是**正面工具**（把语义问题降为可判定问题）；
  第 2 条是**否定结果**（提醒「看起来够强的局部条件可能不够」）。

  只看到第 1 条会以为「分布层的判定都是可算的」；
  第 2 条表明**并非所有性质都能这样降维** ——
  单射性就不行，即使加上 `AllPos`。

  这与 `SplitFromDAGCapstone`、`BridgeZipACapstone` 的反例模式同构：
  **正向工具 + 否定边界**才能给出精确的适用范围。 -/
theorem distEq_arithmetic_and_allPos_insufficient {α : Type} (L₁ L₂ : DiscLaw α) :
    (DistEq L₁ L₂ ↔ (sumN L₁.wt = sumN L₂.wt ∧ L₁.wt.length = L₂.wt.length))
      ∧ (AllPos posLaw ∧ ¬ InjOn zcollapse posLaw) :=
  ⟨distEq_iff L₁ L₂, allPos_not_sufficient_for_iff⟩

end PushCorrectnessCapstone

end FateV2.Integration