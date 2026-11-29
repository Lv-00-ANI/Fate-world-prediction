import FateWorld.FateV2.Data.Ingest

/-!
# Integration · Data · 从原始数据到预测的完整链路

## 本文件做什么

`Data/Ingest.lean` 有 **47 条真实定理**（全库第三多），被 **2 个模块 import**，
却没有任何一个调用它的名字。

它是整条**数据摄入链**：原始表 → 良构校验 → 分布构造 → 模型构建 → 预测输出。
本文件消费其中六条，按链路顺序组织：

| 环节 | 定理 | 内容 |
|---|---|---|
| 等价 | `eqI_isEq` | `eqI` 是等价关系（`IsEq` 结构） |
| 校验 | `parse_full` | 良构 ⟹ 每列长度一致 |
| 校验 | `wf_witness` | `demoData` 确实是良构的（**具体见证**） |
| 分布 | `discLawFromColumn_valid` | 非空列 ⟹ 键不重复且总质量守恒 |
| 模型 | `modelFromData_isSome_iff` | 模型构建成功 **⟺** `vars ≠ []` |
| 预测 | `dataToPrediction_eq_predict` | 成功时预测 **=** `predict` 的输出 |

## 组合的实质

**这条链有一个「成败分水岭」**：
`modelFromData_isSome_iff` 说明模型构建**成功与否**完全由
`spec.vars ≠ []` 决定。在此之上：
- 成功 ⟹ `dataToPrediction` 等于真正的 `predict`（`dataToPrediction_eq_predict`）；
- 失败 ⟹ `dataToPrediction` 也失败（`dataToPrediction_none_of_none`，同文件）。

**为什么「具体见证」必须与「一般定理」并置**：
`parse_full` 说「良构 ⟹ 列长一致」，但它是**条件性**的 ——
若没有良构数据，它空洞成立。
`wf_witness` 给出 `demoData` 的具体良构证明，
使 `parse_full` **真正可被使用**。

**这是本项目的常见模式**：一般定理 + 具体见证 = 非空洞的结论。
（第 130 轮的 `SplitFromDAGCapstone`、第 143 轮的 `BridgeZipACapstone`
是同一模式在「定理 + 反例」方向的表现；这里是「定理 + 正例」。）

**`discLawFromColumn_valid` 带一个不可省的前提 `col ≠ []`**：
源文件另有一条负结果（`nolaw_empty_ne`）专门把该前提钉成**必要** ——
空列上「总质量 = 长度」不成立（`1 ≠ 0`）。

## 不引入新数学

全部为既有定理的组合。
-/

namespace FateV2.Integration

namespace DataIngestCapstone

open FateV2.Modeling FateV2.Predict
open FateV2.DataIngest

/-- ⭐⭐ **等价关系的完整刻画**。

1. `eqI` 满足 `IsEq`（等价关系的结构化陈述：`refl`/`symm`/`trans`）；
2. 良构数据上的解析保真：`WF spec` 与 `j < spec.vars.length` 蕴含
   `(columnOf spec j).length = numRows spec`（每列长度一致）。

**为什么并置**：第 1 条给出**关系代数**（`eqI` 是等价关系），
第 2 条给出**数据几何**（列对齐）。
在摄入链里两者配合：等价关系用于比较记录，列对齐用于确认表结构。

  第 2 条的**前提 `WF spec` 不可省**：非良构表（如参差表
  `raggedData`）**不满足**列长一致 —— 源文件另有
  `raggedData_not_wf` 佐证。 -/
theorem equivalence_and_parse (spec : DataSpec) (h : WF spec) (j : Nat)
    (hj : j < spec.vars.length) :
    IsEq eqI ∧ ((columnOf spec j).length = numRows spec) :=
  ⟨eqI_isEq, parse_full spec h j hj⟩

/-- ⭐⭐⭐ **良构性有具体见证 —— 使条件性结论非空洞**。

`WF demoData` 成立（`wf_witness`）。

**为什么这条必须单列**：
  `parse_full` 的形式是「`WF spec` ⟹ 列长一致」。
  若库里**没有任何**数据被证明良构，那条定理就是**空洞**的 ——
  形式上正确，但永远无法使用。

  `wf_witness` 提供 `demoData` 的**具体良构证明**，
  于是 `parse_full` 可以真正被实例化。

  **这正是「一般定理 + 具体见证」模式**：一般定理给条件，
  见证证明条件**可被满足**。两者缺一，结论的价值都大打折扣。 -/
theorem demo_is_wellformed : WF demoData :=
  wf_witness

/-- ⭐⭐⭐ **分布构造的合法性，及其前提的必要性**。

对非空列 `col ≠ []`：
1. `(discLawFromColumn col).vals.Nodup`（键不重复）；
2. `lawTotal (discLawFromColumn col) = col.length`（总质量 = 长度）。

**为什么前提 `col ≠ []` 必须显式携带**：
  源文件有一条**负结果**（`nolaw_empty_ne`）专门说明
  「空列上 `1 ≠ 0`」—— 即该前提**不能被省略**。

  所以在集成层的陈述里保留 `col ≠ []` 不是形式主义：
  去掉它，结论就是**假的**。

  两条并置（正定理 + 负结果）才是完整的：
  「非空列 ⟹ 合法分布」且「空列 ⟹ 断言失效」。 -/
theorem discLaw_valid_with_premise (col : List Int) (hne : col ≠ []) :
    (discLawFromColumn col).vals.Nodup
      ∧ lawTotal (discLawFromColumn col) = col.length :=
  discLawFromColumn_valid col hne

/-- ⭐⭐⭐ **成败分水岭：模型构建成功 ⟺ 有变量**。

`(modelFromData spec).isSome ↔ spec.vars ≠ []`。

**为什么这条是整个摄入链的关键节点**：
  它把「模型能否构建」这个**运行期**问题，化成一个
  **静态可判定**的条件（`vars` 是否为空）。

  下游的两条定理都挂在它上面：
  - 成功时 `dataToPrediction` 等于真正的 `predict` 输出；
  - 失败时 `dataToPrediction` 也失败（同文件 `dataToPrediction_none_of_none`）。

  只引「成功 ⟹ 预测正确」，会以为「预测总会成功」；
  加上本定理才知道**失败是可能的，且失败条件可静态判定**。 -/
theorem model_success_iff_vars_nonempty (spec : DataSpec) :
    (modelFromData spec).isSome ↔ spec.vars ≠ [] :=
  modelFromData_isSome_iff spec

/-- ⭐⭐⭐ **链路末端：成功时预测等于 `predict`**。

若 `modelFromData spec = some M`，则
`dataToPrediction spec project = some (lawPairs (predict M (dataEval M) … intPushFamily))`。

**为什么这条是链路的**出口**：
  它把「从原始表算出预测」这件事，**完全归约**到抽象的
  `predict M (dataEval M) … intPushFamily`。

  也就是说：摄入层**没有自己的预测语义** —— 它只是把数据翻译成
  `IngestModel`，然后**调用** `Predict` 层的 `predict`。
  这正是「数据层不重复实现预测」这一架构决策的形式化。

  ⚠ 前提 `modelFromData spec = some M` 不可省：若构建失败，
  右端无从谈起（此时讨论的是 `none`）。 -/
theorem prediction_equals_predict (spec : DataSpec) (project : Nat → Int)
    (M : IngestModel) (h : modelFromData spec = some M) :
    (dataToPrediction spec project
        = some (lawPairs (FateV2.Predict.predict M (dataEval M)
            (dataProject (fun e => project e.toNat)) intPushFamily))) :=
  dataToPrediction_eq_predict spec project M h

end DataIngestCapstone

end FateV2.Integration