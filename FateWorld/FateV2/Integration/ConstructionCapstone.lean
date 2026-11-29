import FateWorld.FateV2.Modeling.Construction

/-!
# Integration · Modeling · 构造记录的两层分离、合格性，与 σ 的可识别性

## 本文件做什么

`Modeling/Construction.lean` 有 **37 条真实定理**、被 **2 个模块 import**，
却没有任何一个调用它的名字。

它有三个子命名空间，分别讲三件事：

| 子域 | 主题 |
|---|---|
| `ConstructionRecord` | 构造记录：规格（`spec`）与产物（`result`）两层，及其组合 |
| `ConstructionProfile` | 剖面：粒度（`grain`）、σ 曲线、合格性（`Sound`） |
| `SigmaSplit` | σ 的方差分解（`B + V`）与可识别性 |

本文件消费其中五条：

| 定理 | 内容 |
|---|---|
| `two_layers_separate` | 规格与产物**两层独立存在** |
| `combine_no_faith` | 组合后 `faithClaim = none`（**无忠实性主张**） |
| `sound_witness` | 存在合格记录的**具体见证** |
| `sigma_of_split` | σ 的分解式 `σAt γ = √(scale · (B + V))` |
| `record_sigma_unidentifiable` | 某条件下 `σ` **不可识别** |

## 组合的实质

**「两层分离」是架构核心**：
`two_layers_separate` 说 `spec : Data` 与 `result : Model` **各自独立存在** ——
即「构造记录」不含「规格决定产物」这一跨层承诺。

**`combine_no_faith` 强化了这一点**：
组合两条记录时，`faithClaim` **被置为 `none`** ——
即**不主张**组合结果的忠实性。这是**谨慎的默认**：
没有忠实性论证就不声称。

**`sound_witness` 提供了「合格」的具体例**：
存在一条 `Sound` 记录。**这与 `combine_no_faith` 形成对照** ——
单条记录**可以**合格，但**组合**不自动继承。

**`sigma_of_split` 与 `record_sigma_unidentifiable` 是同一个「可识别性」问题的两面**：
- 前者：**给定**分解 `(B, V)` 时，σ 由公式**唯一确定**；
- 后者：**仅凭**误差曲线 `err`，`σ` 可能**无法识别**（不可识别）。

**为什么必须并置**：
  只看到前者 ⟹ 以为「σ 总能从数据算出」；
  只看到后者 ⟹ 以为「σ 完全不可知」。

  合起来才是精确陈述：**σ 在"给定分解"时唯一，
  在"只有误差曲线"时不可识别** ——
  可识别性取决于**观测到什么**，而不是 σ 本身的性质。

  这正是「参数可识别性」这一统计概念在库内的落点。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ConstructionCapstone

open FateV2.Core
open FateV2.Modeling
open FateV2.Modeling.ConstructionRecord
open FateV2.Modeling.ConstructionProfile
open FateV2.Modeling.ConstructionProfile.SigmaSplit

universe u

/-- ⭐⭐⭐ **两层分离，与组合时放弃忠实性主张**。

对构造记录族 `ConstructionRecord L Val V E Noise`：
1. **两层分离**：对任意记录 `R`，其 `spec : Data L` 与
   `result : Model Val V E Noise` **各自独立存在**；
2. **组合无忠实**：任意两条记录的组合 `(R₁.combine R₂ comb).faithClaim = none`。

**为什么必须并置 —— 这是本文件最重要的架构声明**：
  第 1 条说规格与产物**没有跨层承诺**（记录不强制 `spec` 决定 `result`）；
  第 2 条说**组合**更进一步，显式**拒绝**忠实性主张。

  合起来才是精确的架构立场：**构造记录是"账目"而非"合约"** ——
  它记录做了什么，不保证结果忠实。
  只有显式通过 `Sound` 检查的记录才被承认为合格。

  只引第 1 条 ⟹ 会以为「记录本身就是合约」（规格蕴含产物）；
  只引第 2 条 ⟹ 不知道单条记录也本来就没有跨层承诺。

  **这是"诚实登记"的架构化**：库不假装组合是忠实的。 -/
theorem two_layers_and_no_faith {L Val V E Noise : Type u}
    (R : ConstructionRecord L Val V E Noise)
    (R₁ R₂ : ConstructionRecord L Val V E Noise)
    (comb : Model Val V E Noise → Model Val V E Noise
      → Model Val V E Noise) :
    ((∃ d : Data L, d = R.spec)
        ∧ (∃ M : Model Val V E Noise, M = R.result))
      ∧ ((R₁.combine R₂ comb).faithClaim = none) :=
  ⟨two_layers_separate R, combine_no_faith R₁ R₂ comb⟩

/-- ⭐⭐⭐ **「合格」是可达到的（具体见证）**。

存在一条 `ConstructionRecord LitX Real SynthV SynthE (DiscLaw SynthE)` 满足 `Sound`。

**为什么这条必须与上一条并置**：
  上一条说「组合**不**自动继承忠实性」。

  如果故事到此为止，结论就是「没有任何记录是合格的」——
  这会让整个 `Sound` 概念变成**空概念**。

  `sound_witness` 表明**单条记录可以合格** ——
  于是 `Sound` 是**有内容的**约束，而不是空洞的形而上声明。

  **这是「否定 + 正例」的完整配对**：
  「组合不继承」（否定组合的自动性）
  「但存在合格记录」（肯定概念的实在性）。
  两者缺一，`Sound` 的地位就不清楚。 -/
theorem sound_is_attainable :
    ∃ R : FateV2.Modeling.ConstructionRecord
        LitX Real
        SynthV SynthE
        (DiscLaw SynthE), R.Sound :=
  sound_witness

/-- ⭐⭐⭐ **σ 的可识别性：给定分解则唯一，仅有误差曲线则不可识别**。

1. **给定分解 ⟹ 唯一**：对 `SigmaSplit S` 与任意粒度 `γ`，
   `S.base.sigmaAt γ = √(S.base.scale · (S.B + S.V))`
   —— σ 完全由分解参数 `(scale, B, V)` 决定；
2. **仅有误差曲线 ⟹ 不可识别**：若误差剖面 `W` 满足
   `∀ γ, W.err γ ≠ σ ∨ ∃ γ', W.err γ' < σ`，
   则 `¬ HasFitBoundaryN W σ` —— 即 `σ` **不能**作为拟合边界被识别。

**为什么这是本文件最有价值的一条 —— 它揭示「可识别性取决于观测什么」**：
  第 1 条：**如果**你观测到了 `(B, V)`（方差分解），σ 就是它们的函数，
  唯一且可计算。
  第 2 条：**如果**你只观测到 `err` 曲线（且它不满足边界条件），
  σ 就**无法**被识别 —— 即使理论上它与 `(B, V)` 有关。

  **所以"σ 可识别吗"这个问题没有绝对答案**：
  它取决于**观测层级**（是否能看到方差分解）。

  只引第 1 条 ⟹ 会以为「σ 总能算」；
  只引第 2 条 ⟹ 会以为「σ 根本不可知」。
  并置后才知道**分界线在"观测到什么"上**。

  这是统计"参数可识别性"概念在库内的精确落点。 -/
theorem sigma_identifiability_two_sides {L Val V E Noise : Type u}
    (S : SigmaSplit L Val V E Noise) (γ : Grain)
    {W : FateV2.ErrorN.ErrProfileN} (σ : Real)
    (h : ∀ γ' : Nat, W.err γ' ≠ σ ∨ ∃ γ'' : Nat, W.err γ'' < σ) :
    (S.base.sigmaAt γ = Real.sqrt (S.base.scale * (S.B + S.V)))
      ∧ (¬ FateV2.ErrorN.HasFitBoundaryN W σ) :=
  ⟨sigma_of_split S γ, record_sigma_unidentifiable σ h⟩

end ConstructionCapstone

end FateV2.Integration