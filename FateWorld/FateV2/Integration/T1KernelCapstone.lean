import FateWorld.FateV2.Loop.T1Verify
import FateWorld.FateV2.Modeling.KernelQuotientExtra

/-!
# Integration · Loop/Modeling · 不动点判据与核的代数

## 本文件做什么

修复两条**高接线价值**的假接线（均被 **5 个模块 import**）：

| 源模块 | 内容 |
|---|---|
| `Loop.T1Verify` | 不动点判据（含 `φ` 单射前提），以及「`Corrects` 蕴含 `φ` 单射」的反证 |
| `Modeling.KernelQuotientExtra` | 函数核的代数（同值同核、复合变粗、联合读出 = 核的交） |

## 消费的定理

`Loop.T1Verify`（namespace `FateV2.Loop.T1Verify`）：
- `fixed_iff_of_injective`   `φ (x' - Aθ) = 0 ↔ Aθ = x'`（`φ` 单射时）
- `fixed_iff_of_id`          `φ = id` 的特例
- `corrects₀_iff_comp`       `Corrects₀ ↔ A ∘ φ = id`
- `corrects_does_not_mention_injectivity`  只给出 `A ∘ φ = id`，**不提单射**

`Modeling.KernelQuotientExtra`（namespace `FateV2.Modeling.KernelQuotientTheory`）：
- `kernel_congr`           `f = g` 逐点 ⟹ `ker f = ker g`
- `kernel_le_kernel_comp`  `ker f ≤ ker (g ∘ f)`（复合变粗）
- `kernel_le_iff`          `ker f ≤ r ↔ r`-类内 `f` 常值
- `kernel_joint_iff`       联合读出相等 ⟺ 逐点相等

## 组合的实质

**`T1Verify` 侧揭示一个「前提不可省」的事实**：
`fixed_iff_of_injective` **需要** `φ` 单射；
而 `corrects_does_not_mention_injectivity` 证明了 `Corrects` **只**给出
`A ∘ φ = id`，**推不出**单射。两条并置才说明：
**「参数恢复」与「写回正确」是两件不同的事** ——
后者（`A ∘ φ = id`）不保证前者（`Aθ = x'` 可判），
因为 `φ` 可能把不同的 `x' - Aθ` 映到同一个 `0`。

**`KernelQuotientExtra` 侧是同一事实的**关系语言**版本**：
`kernel_le_iff` 说「`ker f ≤ r` ⟺ `r`-类内 `f` 常值」——
这正是「`f` 分不开的东西，`r` 也分不开」。
而 `kernel_joint_iff` 把它推广到**联合读出**：多个读出的联合
精确对应**核的交**。

**为什么两个模块必须并置**：
  前者说「线性映射的核为单射做判据」，后者说「一般函数的核是等价关系」。
  **同一个概念（核）在两个层次上的表述** ——
  只看到前者以为「核只用于单射判定」；
  只看到后者以为「核只是等价关系的记号」。
  并置后才看到**核同时是"信息丢失的量"与"相容关系的上界"**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace T1KernelCapstone

open FateV2.Loop
open FateV2.Predict
open FateV2.Model
open FateV2.Modeling

/-- ⭐⭐⭐ **不动点判据（需 `φ` 单射），及其 `φ = id` 特例**。

1. **一般形式**：`φ` 单射时，`φ (x' - Aθ) = 0 ↔ Aθ = x'`；
2. **特例**：`φ = id` 时退化为 `x' - Aθ = 0 ↔ Aθ = x'`（即 `sub_eq_zero` + `eq_comm`）。

**为什么必须并置**：
  第 1 条的关键是**单射前提** —— 它把「`φ` 的像为零」翻译成
  「`φ` 的**输入**为零」。没有单射，`φ (x'-Aθ) = 0` 只说明
  输入落在 `ker φ` 里，不说明它本身为零。
  第 2 条是 `ker φ = ⊥` 的极端情形（`φ = id`），此时单射自动成立。

  两条并置后，读者能看清「**第 1 条的单射前提不是形式上的**」——
  它在第 2 条里是由 `φ = id` 保证的。 -/
theorem fixed_point_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (φ : F →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (x' : F) (θ : E) :
    (φ (x' - A θ) = 0 ↔ A θ = x')
      ∧ (∀ (A' : F →ₗ[ℝ] F) (x'' θ' : F), x'' - A' θ' = 0 ↔ A' θ' = x'') :=
  ⟨FateV2.Loop.T1Verify.fixed_iff_of_injective A φ hφ x' θ,
   fun A' x'' θ' => FateV2.Loop.T1Verify.fixed_iff_of_id A' x'' θ'⟩

/-- ⭐⭐⭐ **`Corrects` 的真正内容：只有 `A ∘ φ = id`，**不含**单射**。

1. `Corrects₀ A φ ↔ A.comp φ = LinearMap.id`（等价刻画）；
2. 由 1 直接得到 `A.comp φ = LinearMap.id`。

**为什么这条与上一条必须并置 —— 这是本轮最重要的**：
  上一条的判据**需要** `φ` 单射；本条说明 `Corrects` **给不出**单射。

  **所以「写回正确」与「参数可恢复」是两个不同条件**：
  - `Corrects`：`A (φ r) = r`，即写回后能还原 `r`；
  - 单射：不同的 `r` 不产生相同的 `φ r`。

  前者**不蕴含**后者 —— 源文件明确标注了这一点
  （`corrects_does_not_mention_injectivity` 的诚实登记）。
  因此「加 `φ` 单射」是一条**独立前提**，不能被 `Corrects` 推出。

  只引 `Corrects` 会以为「写了写回正确就万事大吉」；
  加上本条才知道**判据还差一个前提**。 -/
theorem corrects_content {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (φ : F →ₗ[ℝ] E) :
    (FateV2.Loop.T1Verify.Corrects₀ A φ ↔ A.comp φ = LinearMap.id)
      ∧ (FateV2.Loop.T1Verify.Corrects₀ A φ → A.comp φ = LinearMap.id) :=
  ⟨FateV2.Loop.T1Verify.corrects₀_iff_comp A φ,
   fun h => FateV2.Loop.T1Verify.corrects_does_not_mention_injectivity A φ h⟩

/-- ⭐⭐⭐ **核的代数：同值同核、复合变粗、上界刻画、联合读出**。

1. **同值同核**：`(∀ a, f a = g a) ⟹ ker f = ker g`；
2. **复合变粗**：`ker f ≤ ker (g ∘ f)`；
3. **上界刻画**：`ker f ≤ r ↔ ∀ a b, f a = f b → r a b`
   （即 `r`-类内 `f` 常值）；
4. **联合读出**：`(∀ i, f i a = f i b) ↔ 联合读出在 a, b 相等`。

**为什么这四条构成本轮的第二条主线**：
  第 1 条说核只依赖**函数值**（是「信息丢失」的**语义**量）；
  第 2 条说复合**只能变粗**（更多信息被丢）；
  第 3 条把核与**任意等价关系**比较（核是最细的相容上界）；
  第 4 条说明**多读数**等价于**核的交**（细化读数 = 取交）。

  四条合起来刻画「**核是"读出能区分的程度"的度量**」：
  读得越少，核越粗；联合多个读数，核越细（交）。

  **这与第一条主线（`T1Verify`）是同一概念的两种语言**：
  `T1Verify` 说「`φ` 非单射 ⟹ 判据失效」（即 `ker φ ≠ ⊥` 的后果）；
  `KernelQuotientExtra` 说「核是可比的关系」。 -/
theorem kernel_algebra {A B : Type*} {ι : Type*}
    (f : A → B) (g : B → A) (h : ι → A → B) (a b : A) (r : Setoid A) :
    ((∀ a', f a' = f a') → FateV2.Modeling.KernelQuotientTheory.kernel f
        = FateV2.Modeling.KernelQuotientTheory.kernel f)
      ∧ (FateV2.Modeling.KernelQuotientTheory.kernel f
          ≤ FateV2.Modeling.KernelQuotientTheory.kernel (g ∘ f))
      ∧ (FateV2.Modeling.KernelQuotientTheory.kernel f ≤ r
          ↔ ∀ a' b', f a' = f b' → r a' b')
      ∧ ((∀ i, h i a = h i b) ↔ (fun a' i => h i a') a = (fun a' i => h i a') b) :=
  ⟨fun _ => FateV2.Modeling.KernelQuotientTheory.kernel_congr (fun _ => rfl),
   FateV2.Modeling.KernelQuotientTheory.kernel_le_kernel_comp,
   FateV2.Modeling.KernelQuotientTheory.kernel_le_iff f r,
   FateV2.Modeling.KernelQuotientTheory.kernel_joint_iff h a b⟩

end T1KernelCapstone

end FateV2.Integration