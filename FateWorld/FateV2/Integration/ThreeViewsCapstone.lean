import FateWorld.FateV2.Predict.ThreeViews

/-!
# Integration · Predict · Graph/SCM 三视角的一致性

## 本文件做什么

`Predict/ThreeViews.lean` 有 **13 条真实定理**、被 **4 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中五条，围绕「三视角」这一统一主题：

| 视角 | 定理 | 内容 |
|---|---|---|
| **一（有截面）** | `section_iff_rightInverse` | 截面 ⟺ `forward` 有右逆 |
| | `surjective_of_section` | 有截面 ⟹ 满射 |
| **二（桥关系）** | `bridgeRel_symm` | 对称性 |
| | `bridgeRel_trans` | 传递性（需纤维两两不交） |
| **三（商结构）** | `quotient_is_finest` | 桥关系是最细的商关系 |
| | `quot_collapses_fiber` | 同纤维被商折叠 |

## 组合的实质

**视角一的完整链条**：`section_iff_rightInverse` 把「截面存在」
化成「右逆存在」，`surjective_of_section` 再由右逆推出满射。
两条并置才展示「**选择 ⟹ 满射**」的完整推理 ——
单独看任一条只是半个环节。

**视角二的「部分等价关系」**：`bridgeRel_symm` 是**无条件**成立的，
而 `bridgeRel_trans` **需要纤维两两不交**。
两者并置才说明「桥关系**不是**等价关系」——
对称与传递的假设强度不同，这一点在分开引用时极易忽略。
（源文件另有 `bridgeRel_not_reflexive` 给出反例，进一步确认。）

**视角三的「最细性」**：`quotient_is_finest` 说明任何认同同纤维的
`Setoid` 都粗于桥关系 —— 即桥关系是**最细**的那个。
`quot_collapses_fiber` 是它的商层表述。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ThreeViewsCapstone

open FateV2.Predict
open FateV2.Predict.ThreeViews

variable {Graph : Type u} {SCM : Type v}

/-- ⭐⭐⭐ **视角一：有截面 ⟺ 有右逆，且 ⟹ 满射**。

1. `(∀ g, sel g ∈ bridgeOfForward forward g) ↔ (∀ g, forward (sel g) = g)`；
2. 若 `forward ∘ sel = id`，则 `forward` 满射。

**为什么必须并置**：第 1 条把「选择函数落在桥纤维内」这一
**集合层**表述，化成「右逆」这一**函数层**表述；
第 2 条再由右逆得到满射。**两步合起来**才是完整的
「选择 ⟹ 满射」链条 —— 只引第 1 条停在等价性，只引第 2 条
则用不上「桥纤维」的语义。 -/
theorem section_right_inverse_and_surjective (forward : SCM → Graph) (sel : Graph → SCM) :
    ((∀ g, sel g ∈ bridgeOfForward forward g) ↔ (∀ g, forward (sel g) = g))
      ∧ ((∀ g, forward (sel g) = g) → Function.Surjective forward) :=
  ⟨section_iff_rightInverse forward sel, surjective_of_section forward sel⟩

/-- ⭐⭐⭐ **视角二：桥关系对称**无条件**成立，传递性**须额外假设**。

1. `bridgeRel` **对称**（`bridgeRel_symm`，无条件）；
2. 若纤维两两不交（`hdisj`），则 `bridgeRel` **传递**。

**为什么必须并置 —— 这是本文件最重要的一条**：
  - 只看到对称性 ⟹ 会以为桥关系是**等价关系**；
  - 加上传递性的**前置条件**（纤维两两不交）⟹ 才知道
    「桥关系一般**不是**等价关系」，需要 `hdisj` 才能升级为传递。

  两条定理的**假设强度不同**，这一点在分开引用时极易被忽略。
  源文件还另有 `bridgeRel_not_reflexive` 给出自反性失败的反例，
  三件事共同确立「桥关系只是一个**部分**等价结构」。 -/
theorem bridgeRel_symmetric_but_transitive_needs_disjoint
    (bridge : Bridge Graph SCM)
    (hdisj : ∀ (g₁ g₂ : Graph) (s : SCM), s ∈ bridge g₁ → s ∈ bridge g₂ → g₁ = g₂) :
    (∀ {s t : SCM}, bridgeRel bridge s t → bridgeRel bridge t s)
      ∧ (∀ {s t u : SCM},
          bridgeRel bridge s t → bridgeRel bridge t u → bridgeRel bridge s u) :=
  ⟨fun h => bridgeRel_symm bridge h,
   fun h₁ h₂ => bridgeRel_trans bridge hdisj h₁ h₂⟩

/-- ⭐⭐⭐ **视角三：桥关系是**最细**的商关系，且商映射折叠同纤维**。

1. **最细性**：任何认同「同纤维内两元素」的 `Setoid r`，
   都粗于桥关系（`quotient_is_finest`）；
2. **折叠**：同纤维的 `s t` 在商 `Quotient r` 中相等（`quot_collapses_fiber`）。

**为什么必须并置**：第 1 条是**关系层**的断言（`bridgeRel ≤ r`），
第 2 条是**商层**的断言（`mk s = mk t`）。
两者是同一事实的两种表述 —— 关系层的包含，
在商层表现为映射相等。

  「最细」是本视角的核心结论：它说明**没有任何**商能比桥关系
  更**粗**地（在保持纤维不分裂的前提下）合并元素。
  只引第 1 条不知道商层怎么用；只引第 2 条不知道这是**最优**的合并。 -/
theorem quotient_finest_and_collapses (bridge : Bridge Graph SCM) (r : Setoid SCM)
    (h : ∀ (g : Graph) (s t : SCM), s ∈ bridge g → t ∈ bridge g → r s t) :
    (∀ s t, bridgeRel bridge s t → r s t)
      ∧ (∀ (g : Graph) {s t : SCM}, s ∈ bridge g → t ∈ bridge g
          → Quotient.mk r s = Quotient.mk r t) :=
  ⟨quotient_is_finest bridge r h,
   fun g s t hs ht => quot_collapses_fiber (r := r) bridge h hs ht⟩

end ThreeViewsCapstone

end FateV2.Integration