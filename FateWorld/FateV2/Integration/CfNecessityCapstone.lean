import FateWorld.FateV2.Error.CfNecessity

/-!
# Integration · Error · 反事实是否被观测唯一决定？

## 本文件做什么

`Error/CfNecessity.lean` 有 **31 条真实定理**、被 **2 个模块 import**，
却没有任何一个调用它的名字。

它回答一个核心问题：
**「反事实律 `cfWithAbduction` 是否总等于干预律 `doLaw`？」**

本文件消费其中五条，按「一般判据 → 两个方向的反例」组织：

| 层级 | 定理 | 内容 |
|---|---|---|
| 展开 | `cfWithAbduction_eq_sum_post` | 反事实律 = `∑ post · 指示` |
| 展开 | `doLaw_eq_sum_pU` | 干预律 = `∑ pU · 指示` |
| **判据** | `cf_eq_doLaw_iff` | 两律相等 **⟺** 两个求和**逐点相等** |
| 充分 | `cf_eq_doLaw_of_fiber_mass` | 纤维质量和相等 ⟹ 两律相等 |
| **反例 A** | `converse_fails` | `φ` 依赖 `u` **但**两律仍相等 |
| **反例 B** | `M₄_diff_exists` | **存在**一格使两律**不等** |

## 组合的实质

**两个展开式是判据的技术基础**：
把两条律都化成「`∑_u (权重 u) · 指示`」的形式，
差别只在**权重**：`post M x y u` 对 `M.pU u`。
于是「两律相等」等价于「**两个权重在所有指示上给出相同求和**」。

**`cf_eq_doLaw_iff` 是这个等价的形式化** ——
它把「分布相等」这个**语义**问题，降为「求和相等」这个**算术**问题。

**两个反例解决了两个相反方向**：

- **反例 A（`converse_fails`）**：在 `M₃` 上，`φ` **确实依赖** `u`
  （`¬ ∃ f, ∀ u, (M₃.sg u).2 = f`），这看起来会破坏相等；
  **但**两律仍然**相等**。
  ⟹ 说明「`φ` 依赖 `u`」**不是**两律不等的原因。

- **反例 B（`M₄_diff_exists`）**：存在具体一格 `(true, true)` 使
  `cfWithAbduction M₄ false false true true = 1` 而
  `doLaw M₄ true true = 1/2`，**两者不等**。
  ⟹ 说明**它们真的可以不等**。

**为什么必须并置**：
  只引反例 A ⟹ 会以为「两律总是相等」（`M₃` 上确实如此）；
  只引反例 B ⟹ 会以为「两律总是不等」（其实多数情形相等）。

  合起来才是精确结论：**两律是否相等取决于具体的 `post` 分布**，
  既不能默认相等，也不能默认不等。而 `cf_eq_doLaw_iff` 给出了
  **判定方法**（比较两个权重求和）。

**`cf_eq_doLaw_of_fiber_mass` 给出一个可用的充分条件**：
若 `post` 与 `pU` 在**每个纤维**（`(M.sg u).2` 相同的那些 `u`）上质量和相等，
则两律相等。这是把判据化简为**纤维层面**的检查。

**源文件还记录了一个元层面的意义**：`M₄_diff_exists` 明确
**否定**了 `T43Abduction.lean` 文件头「不可能构造 `≠`」的断言。
即：这条反例不只是数学反例，还**纠正了一处文档声称**。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace CfNecessityCapstone

open FateV2.Modeling.PearlHierarchy FateV2.Modeling.SCMSemantics Finset
open FateV2.Predict.T43
open FateV2.Error.CfNecessity

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- ⭐⭐ **两条律的展开式，及其相等的判据**。

1. `cfWithAbduction M x y x' y' = ∑ u, post M x y u · [ (M.sg u).2 x' = y' ]`；
2. `doLaw M x' y' = ∑ u, M.pU u · [ (M.sg u).2 x' = y' ]`；
3. **判据**：`(∀ x' y', cf M x y x' y' = doLaw M x' y')` **⟺**
   `(∀ x' y', ∑ u, post M x y u · [ind] = ∑ u, M.pU u · [ind])`。

**为什么三条必须并置**：
  第 1、2 条把两条律化成**同构**的形式 —— 差别只在权重
  （`post` vs `pU`）。
  第 3 条据此把「分布相等」这个**语义**问题降为「求和相等」这个**算术**问题。

  **不并置就无法理解判据的来源**：
  只看第 3 条会以为它是一个技巧性的等价改写；
  看到第 1、2 条才知道它来自「两条律只差权重」这一结构事实。 -/
theorem two_laws_and_criterion (M : SCM X Y) (x : X) (y : Y) :
    (∀ (x' : X) (y' : Y),
        cfWithAbduction M x y x' y'
          = ∑ u : M.U, post M x y u * (if (M.sg u).2 x' = y' then (1 : ℝ) else 0))
      ∧ (∀ (x' : X) (y' : Y),
          doLaw M x' y'
            = ∑ u : M.U, M.pU u * (if (M.sg u).2 x' = y' then (1 : ℝ) else 0))
      ∧ ((∀ (x' : X) (y' : Y), cfWithAbduction M x y x' y' = doLaw M x' y')
          ↔ ∀ (x' : X) (y' : Y),
              (∑ u : M.U, post M x y u * (if (M.sg u).2 x' = y' then (1 : ℝ) else 0))
                = (∑ u : M.U, M.pU u * (if (M.sg u).2 x' = y' then (1 : ℝ) else 0))) :=
  ⟨fun x' y' => cfWithAbduction_eq_sum_post M x y x' y',
   fun x' y' => doLaw_eq_sum_pU M x' y',
   cf_eq_doLaw_iff M x y⟩

/-- ⭐⭐⭐ **两个方向的见证：`φ` 依赖 `u` 但不是原因，而两律真的可以不等**。

1. **反例 A**：在 `M₃` 上，`φ` **确实依赖** `u`
   （`¬ ∃ f : Bool → Bool, ∀ u, (M₃.sg u).2 = f`），
   **但**两律仍然**处处相等**（`∀ x' y', cf M₃ false false x' y' = doLaw M₃ x' y'`）；
2. **反例 B**：存在 `(x', y')` 使
   `cfWithAbduction M₄ false false x' y' ≠ cfNoAbduction M₄ x' y'`
   —— 即两律**真的可以不等**。

**为什么这是本文件最有价值的一条**：
  反例 A 打破了「`φ` 依赖 `u` ⟹ 两律不等」这一**看似自然**的猜想；
  反例 B 打破了「两律总是相等」这一**相反**的猜想。

  **两个猜想都被打破**，这是最精确的处境：
  相等的判定**不能**靠"`φ` 是否依赖 `u`"这种结构性直觉，
  必须**实际比较两个权重求和**（即上一条判据）。

  ⚠ 源文件另有一处诚实登记：`M₄_diff_exists` 明确**否定**了
  `T43Abduction.lean` 文件头「不可能构造 `≠` 的实例」这一**文档声称**。
  所以本定理不只给出数学反例，还**纠正了一处文档错误**。 -/
theorem two_counterexamples :
    ((¬ ∃ f : Bool → Bool, ∀ u : M₃.U, (M₃.sg u).2 = f)
        ∧ (∀ (x' y' : Bool), cfWithAbduction M₃ false false x' y' = doLaw M₃ x' y'))
      ∧ (∃ (x' y' : Bool),
          cfWithAbduction M₄ false false x' y' ≠ cfNoAbduction M₄ x' y') :=
  ⟨converse_fails, M₄_diff_exists⟩

/-- ⭐⭐⭐ **可用的充分条件：纤维质量和相等 ⟹ 两律相等**。

若对每个 `g : X → Y`，`post M x y` 与 `M.pU` 在纤维
`{u | (M.sg u).2 = g}` 上的**质量和相等**，则 `∀ x' y', cf = doLaw`。

**为什么这条比判据更实用**：
  判据（`cf_eq_doLaw_iff`）要求「**在所有指示函数上**求和相等」——
  指示的个数是 `|X| × |Y|`，逐项验证代价高。

  本条件把它化简为「**按纤维**比较质量和」—— 纤维的个数是
  `|X → Y|` 个函数，但每个只需**一次**求和比较。
  而且它是**充分**（不是充要）条件，意味着更易验证。

  **这正是"判据 → 实用充分条件"的典型演化**：
  先有精确判据，再导出可操作的检验方法。 -/
theorem fiber_mass_sufficient (M : SCM X Y) (x : X) (y : Y)
    (hfib : ∀ g : X → Y,
      (∑ u ∈ univ.filter (fun u => (M.sg u).2 = g), post M x y u)
        = (∑ u ∈ univ.filter (fun u => (M.sg u).2 = g), M.pU u)) :
    ∀ (x' : X) (y' : Y), cfWithAbduction M x y x' y' = doLaw M x' y' :=
  cf_eq_doLaw_of_fiber_mass M x y hfib

end CfNecessityCapstone

end FateV2.Integration