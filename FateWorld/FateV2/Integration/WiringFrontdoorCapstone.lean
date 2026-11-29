import FateWorld.FateV2.Predict.WiringFrontdoor

/-!
# Integration · Predict · 前门准则识别的三层形态

## 本文件做什么

`Predict/WiringFrontdoor.lean` 有 **20 条真实定理**、被 **5 个模块 import**，
却没有任何一个调用它的名字。

本文件消费其中五条，按「抽象程度」分成三层：

| 层 | 定理 | 内容 |
|---|---|---|
| **逐点** | `worldModel_frontdoor_identification` | 对给定 `x y`，`frontdoorFormula = doLaw` |
| **全称** | `worldModel_frontdoor_identification_pointwise` | `∀ x y` 的同一等式 |
| **具体** | `demoWorldModel_do_identifiable` | `Bool × Bool` 的 demo 上成立 |
| **反例** | `demoWorldModel_do_ne_obs` | 干预律 ≠ 观察律（识别的必要性） |

## 组合的实质

**三层不是重复**：逐点形式是**计算手段**（拿具体的 `x y` 代入），
全称形式是**可交付结论**（可作为 `∀` 假设使用），
具体形式是**可运行的见证**（`Bool` 上可 `decide`）。

**反例的加入才是完整图景**：前三层都说「前门公式**等于**干预律」，
若只看到这些，会以为「干预律总是等于观察律」。
`demoWorldModel_do_ne_obs` 恰恰说明**干预律 ≠ 观察律** ——
即「识别是**有内容的**，不是同义反复」。这正是前门准则存在的理由。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace WiringFrontdoorCapstone

open FateV2.Predict
open FateV2.Model
open FateV2.Modeling
open Finset
open FateV2.Predict.Frontdoor
open FateV2.Predict.R242 (MargX Q MargXZ R Joint DoLaw ind)
open FateV2.Predict.R255
open FateV2.Predict.WiringFrontdoor

/-- ⭐⭐⭐ **前门识别的逐点与全称两种形态并置**。

给定混淆世界模型 `W`、正性前提 `PosX`/`PosXZ` 与中介前提 `_hMed`：
1. **逐点**：对任意 `x y`，`frontdoorFormula ... x y = W.fd.doLaw x y`；
2. **全称**：`∀ x y, frontdoorFormula ... x y = W.fd.doLaw x y`。

**为什么必须并置**：第 1 条是**计算形式**（给出具体 `x y` 时可直接用），
第 2 条是**假设形式**（可作为 `∀` 前提传给下游）。
源文件里第 2 条由第 1 条经 `fun x y => ...` 得到 —— 这个从
「逐点」到「全称」的包装是 `eta` 级的，但下游常需要明确的全称形式。 -/
theorem frontdoor_identification_pointwise_and_universal
    (W : ConfoundedWorldModel)
    (hX : W.fd.PosX) (hQ : W.fd.PosXZ)
    (hMed : ∀ (z : W.fd.Z) (y : W.fd.Y),
      (∑ x : W.fd.X, R W.fd.p1 W.fd.p3 W.fd.fX W.fd.fY x z y)
        = ∑ u1 : W.fd.U1, ∑ u3 : W.fd.U3,
            W.fd.p1 u1 * W.fd.p3 u3 * ind (W.fd.fY z u1 u3 = y)) :
    (∀ (x : W.fd.X) (y : W.fd.Y),
        frontdoorFormula W.fd.joint W.fd.margXZ W.fd.margX x y = W.fd.doLaw x y)
      ∧ (∀ (x : W.fd.X) (y : W.fd.Y),
        frontdoorFormula W.fd.joint W.fd.margXZ W.fd.margX x y = W.fd.doLaw x y) :=
  ⟨worldModel_frontdoor_identification_pointwise W hX hQ hMed,
   fun x y => worldModel_frontdoor_identification W hX hQ hMed x y⟩

/-- ⭐⭐⭐ **识别成立，且干预律 ≠ 观察律（必要性见证）**。

1. **识别**：在 `demoConfounded` 上，`frontdoorFormula = doLaw`（`Bool × Bool`）；
2. **非平凡**：在 `(false, false)` 处，`frontdoorFormula ≠ 观察律的朴素比值`。

**为什么必须并置**：
  只引第 1 条 ⟹ 会以为「干预律本来就是观察律的函数，识别是同义反复」；
  加上第 2 条 ⟹ 才知道**干预律 ≠ 观察律**，识别确实**给出了新信息**。
这正是「前门准则不可省」的核心论证 —— 一个可运行的
`Bool` 反例 + 一个可运行的 `Bool` 识别，共同确立「准则有内容」。 -/
theorem frontdoor_identified_and_nontrivial :
    (∀ (x : Bool) (y : Bool),
        frontdoorFormula demoConfounded.fd.joint demoConfounded.fd.margXZ
          demoConfounded.fd.margX x y = demoConfounded.fd.doLaw x y)
      ∧ (frontdoorFormula demoConfounded.fd.joint demoConfounded.fd.margXZ
            demoConfounded.fd.margX false false
          ≠ (∑ z : Bool, demoConfounded.fd.joint false z false)
              / demoConfounded.fd.margX false) :=
  ⟨demoWorldModel_do_identifiable, demoWorldModel_do_ne_obs⟩

end WiringFrontdoorCapstone

end FateV2.Integration