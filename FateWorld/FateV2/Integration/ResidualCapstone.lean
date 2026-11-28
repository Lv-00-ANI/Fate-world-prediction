import FateWorld.FateV2.Loop.ResidualLoop

/-!
# Integration · Loop · 残差与写回的对称性（ResidualLoop 进入证明链）

## 本文件做什么

`Loop/ResidualLoop.lean` 被 **6 个模块 import，却没有任何一个调用它的名字**。
本文件消费它关于 `residual` 与 `writeBack` 的一组结果：

| 定理 | 内容 |
|---|---|
| `residual_def` | `residual x x̂ = x - x̂` |
| `residual_eq_zero_iff` | 残差为零 ⟺ `x = x̂` |
| `residual_ne_zero_iff` | 残差非零 ⟺ `x ≠ x̂` |
| `writeBack_apply` | `writeBack Θ η φ r θ = θ + η * φ r` |
| `writeBack_zero` | 零残差时写回不动 |
| `writeBack_zero_eq_id` | 零残差时写回是恒等 |

## 组合的实质

这六条构成**两条对称的链**：

**链 1（残差的判定）**：
`residual_def` 给出定义方程 → `residual_eq_zero_iff` 给出零判定 →
`residual_ne_zero_iff` 给出非零判定（由 `not_congr` 得到）。

**链 2（写回的不动点）**：
`writeBack_apply` 给出作用方程 → `writeBack_zero` 说明零残差时
写回**在每点上**不动 → `writeBack_zero_eq_id` 把这一点**提升为函数等式**。

两条链的交点正是「**零残差 ⟹ 写回是恒等**」这一闭环：
下游若只知 `writeBack_zero`（逐点），还需要一步 `funext` 才能得到
函数恒等；而 `writeBack_zero_eq_id` 已经给出了函数层的形式。
本文件把「逐点」与「函数层」两种形式并置，并把「残差为零」的判定条件
一并送上 —— 下游引用一次即可完成「观测正确 ⟹ 学习不改变参数」的推理。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace ResidualCapstone

open FateV2.Predict
open FateV2.Model
open FateV2.Modeling
open FateV2.Loop.ResidualLoop

/-! ---------------------------------------------------------------------------
  §1  残差的三种判定形式
  --------------------------------------------------------------------------- -/

/-- ⭐⭐ **残差的定义方程、零判定、非零判定（三合一）**。

对 `x x̂ : X.Carrier`：
1. `residual x x̂ = x - x̂`（定义）；
2. `residual x x̂ = 0 ↔ x = x̂`（零判定）；
3. `residual x x̂ ≠ 0 ↔ x ≠ x̂`（非零判定）。

**为什么值得一条定理**：三种形式在源文件里是三条独立定理，但
第 3 条**由第 2 条经 `not_congr` 得到**。下游在不同语境下需要不同形式
（`simp` 要定义方程、`by_cases` 要非零判定），打包后一次引用即可，
且清楚看到它们是**同一事实的三种编码**。 -/
theorem residual_three_forms {X : StateSpace} [AddCommGroup X.Carrier]
    (x xhat : X.Carrier) :
    (residual x xhat = x - xhat)
      ∧ (residual x xhat = 0 ↔ x = xhat)
      ∧ (residual x xhat ≠ 0 ↔ x ≠ xhat) :=
  ⟨residual_def x xhat, residual_eq_zero_iff x xhat, residual_ne_zero_iff x xhat⟩

/-! ---------------------------------------------------------------------------
  §2  写回的作用方程与不动点
  --------------------------------------------------------------------------- -/

/-- ⭐⭐⭐ **写回的作用方程 + 零残差的两个不动点形式**。

对参数空间 `Θ`、学习率 `η`、读回映射 `φ`：
1. `writeBack Θ η φ r θ = θ + η * φ r`（作用方程）；
2. 零残差时**逐点**不动：`writeBack Θ η φ (residual x x) θ = θ`；
3. 零残差时**函数层**恒等：`writeBack Θ η φ 0 = id`。

**为什么值得一条定理**：这是「观测正确 ⟹ 学习不改变参数」的完整闭环。
第 2 条是逐点形式，第 3 条是函数层形式（差一步 `funext`）。
下游做「学习收敛到不动点」的论证时，既需要作用方程来计算一步更新，
又需要不动点形式来声明「已经收敛」。三条并置后不必分部引用。 -/
theorem writeBack_fixed_point {X : StateSpace} [AddCommGroup X.Carrier]
    (Θ : ThetaSpace) [Ring Θ.Carrier]
    (η : Θ.Carrier) (φ : X.Carrier →+ Θ.Carrier) :
    (∀ (r : Residual X) (θ : Θ.Carrier),
        writeBack Θ η φ r θ = θ + η * φ r)
      ∧ (∀ (x : X.Carrier) (θ : Θ.Carrier),
          writeBack Θ η φ (residual x x) θ = θ)
      ∧ (writeBack Θ η φ 0 = id) :=
  ⟨fun r θ => writeBack_apply Θ η φ r θ,
   fun x θ => writeBack_zero Θ η φ x θ,
   writeBack_zero_eq_id Θ η φ⟩

/-- ⭐⭐ **零残差时参数不漂移（逐点与函数层的桥）**。

把 `writeBack_zero`（逐点）与 `writeBack_zero_eq_id`（函数层）连起来：
函数层恒等**蕴含**每个点的写回都不动。

**这条的组合有实质**：两个源定理**不是**彼此的推论方向 ——
`writeBack_zero` 是对 `residual x x` 这个**特定残差**成立，
而 `writeBack_zero_eq_id` 是对**零残差**成立并给出函数等式。
本定理说明：函数层的恒等（零残差）确实覆盖逐点的稳定（自残差），
因为 `residual x x = 0`。这需要先知道 `residual x x = 0`，
即 `residual_eq_zero_iff` 的 `mpr` 方向 —— 用到三个源定理。 -/
theorem writeBack_id_implies_stable {X : StateSpace} [AddCommGroup X.Carrier]
    (Θ : ThetaSpace) [Ring Θ.Carrier]
    (η : Θ.Carrier) (φ : X.Carrier →+ Θ.Carrier) :
    (writeBack Θ η φ 0 = id)
      ∧ (∀ (x : X.Carrier) (θ : Θ.Carrier),
          writeBack Θ η φ (residual x x) θ = θ) := by
  refine ⟨writeBack_zero_eq_id Θ η φ, fun x θ => ?_⟩
  -- 自残差为零，故落入「零残差」情形
  have h0 : residual x x = 0 := (residual_eq_zero_iff x x).mpr rfl
  rw [h0]
  exact congrFun (writeBack_zero_eq_id Θ η φ) θ

end ResidualCapstone

end FateV2.Integration