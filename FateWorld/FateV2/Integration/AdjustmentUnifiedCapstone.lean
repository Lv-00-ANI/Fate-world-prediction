import FateWorld.FateV2.Predict.AdjustmentUnified

/-!
# Integration · Predict · 前门与后门：可用性互补与结论相异

## 本文件做什么

`Predict/AdjustmentUnified.lean` 有 **13 条真实定理**、被 **3 个模块 import**，
却没有任何一个调用它的名字。

它把**前门**（`WiringFrontdoor`）与**后门**（`R277` / `WiringBackdoorFixed`）
两条识别策略放在同一个框架里比较。本文件消费其中五条：

| 定理 | 内容 |
|---|---|
| `frontdoor_works_without_separating_set` | 前门**不需要**分离集即可识别 |
| `backdoor_rejects_empty_adjustment` | 后门**拒绝**空调整集 |
| `zb_frontdoor_fails_backdoor_works` | 在 `zb` 上前门**失效**、后门**可用** |
| `frontdoor_backdoor_side_by_side` | 两条策略的结论**并列**成立 |
| `frontdoor_and_backdoor_both_correct_but_distinct` | 两条都**正确**但**结论不同** |

## 组合的实质

**「互补」这一侧**（`zb_frontdoor_fails_backdoor_works`）：
在一个具体的 `zb` 模型上，
- 前门**不可能**：`¬ ∃ g, ∀ ux uz, zb.fZ ux uz = g uz`
  —— 即 `fZ` **真的依赖** `ux`，无法分解成只含 `uz` 的函数；
- 后门**可以**：`adjustLaw zb x y = doLaw2 zb x y`。

**两条并置才说明「互补」**：只给前者会以为「两种方法都失效」；
只给后者会以为「后门总是可行」。合起来才是
「**在这个模型上前门失效恰是后门有效的原因**」。

**「都正确但不同」这一侧**（第三条）：
两个 demo 模型上，前门公式与后门调整公式**各自**等于对应的干预律，
但**得出的干预律不相等**。

**这是最微妙的一条**：它说明
「识别公式正确」**不等于**「识别公式唯一」。
同一个干预量 `P(Y|do(X))` 在两个**不同**的模型上被两条**不同**的公式
正确算出 —— 因为模型本身就不同。

  只看到「都正确」会以为「两条公式等价」；
  加上「结论不同」才知道它们是**针对不同模型的合法工具**，
  而不是同一个量的两种算法。

**为什么五条必须并置**：
  前两条给出**单条策略的适用条件**（前门免分离集、后门需非空集）；
  后三条给出**两者关系**（互补 / 并列 / 相异）。
  这构成「何时选哪条」的完整判据表。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace AdjustmentUnifiedCapstone

open FateV2.Predict
open FateV2.Modeling
open FateV2.Model
open Finset
open FateV2.Predict.AdjustmentUnified

/-- ⭐⭐⭐ **两条策略的适用条件：前门免分离集，后门需非空集**。

1. **前门**：`R255.demo` 上正性条件成立，且
   `frontdoorFormula demo.joint demo.margXZ demo.margX x y = demo.doLaw x y` 对
   所有 `x y : Bool` 成立 —— **不需要**任何分离集前提；
2. **后门**：`¬ zbBackdoorSep false false ∅`
   —— 空调整集**不能**满足后门的分离条件。

**为什么必须并置**：
  第 1 条是前门的**优势**（不需要找分离集，只要正性）；
  第 2 条是后门的**义务**（必须提供非空调整集）。

  这两条合起来说明：**前门更"免前提"，后门更"需构造"**。
  单看任一条都得不出这个对比 —— 它们是两条不同定理的正反面。 -/
theorem strategies_prerequisites :
    ((FateV2.Predict.R255.demo.PosX ∧ FateV2.Predict.R255.demo.PosXZ)
        ∧ (∀ (x : Bool) (y : Bool),
            FateV2.Predict.Frontdoor.frontdoorFormula FateV2.Predict.R255.demo.joint
                FateV2.Predict.R255.demo.margXZ FateV2.Predict.R255.demo.margX x y
              = FateV2.Predict.R255.demo.doLaw x y))
      ∧ (¬ FateV2.Predict.R277.zbBackdoorSep false false
            (∅ : Set (FateV2.Predict.R277.ZVert FateV2.Predict.R277.zb))) :=
  ⟨frontdoor_works_without_separating_set, backdoor_rejects_empty_adjustment⟩

/-- ⭐⭐⭐ **互补性：在 `zb` 上前门失效**恰是**后门有效的原因**。

1. **前门不可能**：`¬ ∃ g : Bool → Bool, ∀ ux uz, zb.fZ ux uz = g uz`
   （`fZ` 真的依赖 `ux`，无法分解）；
2. **后门可用**：`adjustLaw zb x y = doLaw2 zb x y` 对所有 `x y` 成立。

**为什么这是本文件最有价值的一条**：
  只引第 1 条 ⟹ 会以为「两种方法在这个模型上都失效」；
  只引第 2 条 ⟹ 会以为「后门总是可行」（其实它有分离集义务）。

  合起来才是精确陈述：**前门失效与后门有效是同一个结构事实的两面** ——
  `fZ` 依赖 `ux` 使前门分解不可能，而 `zb` 上存在可用的后门分离集，
  使调整公式得以成立。

  这正是「**工具选择判据**」的核心：不是「哪个方法更好」，
  而是「**这个模型的结构支持哪个方法**」。 -/
theorem zb_complementarity :
    (¬ ∃ g : Bool → Bool, ∀ (ux uz : Bool), FateV2.Predict.R277.zb.fZ ux uz = g uz)
      ∧ (∀ x y : Bool,
          FateV2.Predict.R277.adjustLaw FateV2.Predict.R277.zb x y
            = FateV2.Predict.R277.doLaw2 FateV2.Predict.R277.zb x y) :=
  zb_frontdoor_fails_backdoor_works

/-- ⭐⭐⭐ **都正确，但结论不同 —— 「正确」不等于「唯一」**。

1. **前门正确**：在 `demoConfounded` 上
   `frontdoorFormula … false false = doLaw false false`；
2. **后门正确**：在 `zb` 上 `adjustLaw zb false false = doLaw2 zb false false`；
3. **两者结论不同**：`demoConfounded.fd.doLaw false false ≠ zb.doLaw2 false false`
   （不同的干预律）。

**为什么这条是本文件最微妙的一条**：
  第 1、2 条都说明「公式算对了」；
  第 3 条说明「算出来的**不是同一个数**」。

  这会让人警醒：**「识别公式正确」不等于「识别公式唯一」**。
  两条公式各自在**自己的模型**上正确，但它们算的是**不同模型**的
  干预律 —— 因此数值不同是**应该的**，不是矛盾。

  只看到「都正确」⟹ 会以为两条公式等价（进而误以为可以互换）；
  加上「结论不同」⟹ 才知道它们是**针对不同模型的合法工具**，
  而不是同一个量的两种算法。 -/
theorem both_correct_but_distinct :
    (FateV2.Predict.Frontdoor.frontdoorFormula
          FateV2.Predict.WiringFrontdoor.demoConfounded.fd.joint
          FateV2.Predict.WiringFrontdoor.demoConfounded.fd.margXZ
          FateV2.Predict.WiringFrontdoor.demoConfounded.fd.margX false false
        = FateV2.Predict.WiringFrontdoor.demoConfounded.fd.doLaw false false)
      ∧ (FateV2.Predict.R277.adjustLaw FateV2.Predict.R277.zb false false
          = FateV2.Predict.R277.doLaw2 FateV2.Predict.R277.zb false false)
      ∧ (FateV2.Predict.WiringFrontdoor.demoConfounded.fd.doLaw false false
          ≠ FateV2.Predict.R277.doLaw2 FateV2.Predict.R277.zb false false) :=
  frontdoor_and_backdoor_both_correct_but_distinct

end AdjustmentUnifiedCapstone

end FateV2.Integration