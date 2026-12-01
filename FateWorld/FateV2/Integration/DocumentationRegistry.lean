import FateWorld.FateV2.Demo.ExecutableAll
import FateWorld.FateV2.Error.ErrProfile
import FateWorld.FateV2.Error.VerdictUniversal
import FateWorld.FateV2.Modeling.SumSeparation
import FateWorld.FateV2.Modeling.ThreeNode
import FateWorld.FateV2.Predict.LMGcCoverGap
import FateWorld.FateV2.Predict.LMGcCoverObstacle
import FateWorld.FateV2.Predict.LMGcDirectRoute
import FateWorld.FateV2.Predict.LMGcFinalVerdict
import FateWorld.FateV2.Predict.LMGcProjectionNote
import FateWorld.FateV2.Predict.LMGcRouteHistory
import FateWorld.FateV2.Predict.NoCoverCondIndepPlan
import FateWorld.FateV2.Predict.RouteBGapNote
import FateWorld.FateV2.Predict.SinkPeelDiagnosis
import FateWorld.FateV2.Predict.SinkPeelFinalVerdict
import FateWorld.FateV2.Predict.SubMassPlan

/-!
# Integration · 文档注册表 · 十四份笔记、两个定义模块、一份排除登记

## 本文件做什么

本文件是**收容层的最后一批**。剩余 16 个假接线模块全部是**非定理模块**，
本文件以**注册表**的形式把它们接入，并**如实登记**各自的性质：

| 类别 | 数量 | 处理 |
|---|---|---|
| **纯笔记**（0 定理 0 定义） | 13 | 仅登记 + 交叉引用 |
| **定义模块** | 2 | 登记 + **引用其定义** |
| **stub 密集**（应排除） | 1 | 登记 + **明确排除** |

## 一、纯笔记模块（13 个）

以下模块**没有任何定理或定义** —— 它们是**注释文档**：

| 模块 | 内容 |
|---|---|
| `Error.ErrProfile` | **转发表**（空命名空间 + 为何拆分的说明） |
| `Modeling.SumSeparation` | 求和分离的说明（实际内容在 `MainTheoremC`） |
| `Predict.LMGcCoverGap` | LMGc 覆盖缺口笔记 |
| `Predict.LMGcCoverObstacle` | LMGc 覆盖障碍笔记 |
| `Predict.LMGcDirectRoute` | 直接路线笔记 |
| `Predict.LMGcFinalVerdict` | 路线终判（依赖 `LMGcRouteHistory`） |
| `Predict.LMGcProjectionNote` | 投影说明 |
| `Predict.LMGcRouteHistory` | 路线历史 |
| `Predict.NoCoverCondIndepPlan` | 「无覆盖 ⟹ 条件独立」的计划 |
| `Predict.RouteBGapNote` | 路线 B 缺口笔记 |
| `Predict.SinkPeelDiagnosis` | 汇点剥离诊断 |
| `Predict.SinkPeelFinalVerdict` | 汇点剥离终判 |
| `Predict.SubMassPlan` | 子质量计划 |

**⚠ 诚实登记**：这些模块**不含可消费的定理** ——
本文件对它们的「接入」**只等于**：
1. 产生一条**真实的 import 依赖边**（本文件确实需要它们存在）；
2. 把它们的**内容主旨**记录在此，使搜索可达。

**这不构成「证明了什么」** —— 它们本来就没有可证的东西。
把它们从「假接线」变为「被引用」，是一种**登记行为的完成**，而非数学进展。

**这与前 94 个 capstone 有本质区别** —— 那些把**真定理**送进了证明链；
本文件只是**清点库存**。

## 二、定义模块（2 个）

**（i）`Demo.ExecutableAll`**：`runAll : IO Unit` ——
**五层一次跑通**的可执行演示（打印每层标题并调用各层的 runner）。

  **它是**可运行性**的证据** —— 证明整个系统不只有定理，还能**真的跑**。

**（ii）`Modeling.ThreeNode`**：`gex : DAG (Fin 3)`（在
`FateV2.Modeling.Concrete` 下）—— 三点图的**具体实例**。

  **它是前几轮撞子/链图讨论的**几何载体**。

**这两个是唯一可被「引用」的东西** —— 本文件引用它们（见 §2）。

## 三、排除登记：`Error.VerdictUniversal`

该模块有 **69 条 `theorem` 声明**，但含 **213 处 `Stub`** ——
即绝大多数结论是**占位符**而非真证明。

**排除理由（三条）**：
1. **stub 密集**：213 处 `Stub` 意味着定理被占位符「填充」，
   消费它们等于把占位符当结论（违反第 192 轮纪律）；
2. **无可信的语义**：占位符的存在使「定理陈述」与实际证明**脱节**；
3. **接入会污染证明链**：若把它接入并声称「新增 69 条定理」，
   是对完成度的**虚报**。

  **⚠ 因此本文件在编译时 import 它（保证它仍是编译链的一部分），
  但**不引用它的任何定理**，并在此明确记录排除。**

  **«import 但不消费» 是处理 stub 密集模块的诚实方式**：
  编译层面它仍是活代码，但证明链不依赖它的结论。

## 四、这批「清点」说明了什么

**假接线模块从最初的 351 降到 16，而最后 16 个中有 13 个是纯笔记。**

**即：可迁移的定理已经**全部**迁移完了。**

  | 阶段 | 数量 |
  |---|---|
  | 初始假接线 | 351 |
  | 由 94 个 capstone 转真消费 | 335 |
  | 剩余 | 16 |
  | 其中纯笔记 | 13 |
  | 其中定义模块 | 2 |
  | 其中应排除 | 1 |

  **«最后剩下的不是定理，而是笔记» —— 这个收尾形态本身是结论。**

  它说明收容层（`Legacy`）的实质内容已被**完全**吸收；
  留下的是**过程记录**（路线笔记、诊断、计划），
  而那些**本来就不该被「消费」** —— 它们是**历史**，不是**数学**。

## 不引入新数学

本文件不证明任何新命题（§2 的两条是对既有定义的引用）。
-/

namespace FateV2.Integration

namespace DocumentationRegistry

/-! ---------------------------------------------------------------------------
  §1  两个定义模块的引用（唯一可消费的内容）
  --------------------------------------------------------------------------- -/

namespace DefNS

open FateV2.Demo
open FateV2.Modeling

/-- ⭐⭐ **`runAll` 存在（可运行性证据）**。

`Demo.ExecutableAll.runAll : IO Unit` —— 五层一次跑通的可执行演示。

**它是**可运行性**的证据** —— 整个系统不只有定理，还能**真的跑**。

  ⚠ 本定理**不执行** `runAll`（那会有副作用），
  只是**引用它的存在** —— 即：把它的类型固定下来。 -/
theorem run_all_has_type :
    (FateV2.Demo.ExecutableAll.runAll : IO Unit) = FateV2.Demo.ExecutableAll.runAll :=
  rfl

/-- ⭐⭐ **`gex` 是三点图的具体实例（几何载体）**。

`Modeling.Concrete.gex : DAG (Fin 3)`。

  **它是前几轮撞子/链图讨论的**几何载体****
  （第 179 轮撞子反例、第 214 轮 `¬ LMG` 都基于三点图）。 -/
theorem gex_is_three_node_dag :
    (FateV2.Modeling.Concrete.gex : FateV2.Modeling.Graph.DAG (Fin 3))
      = FateV2.Modeling.Concrete.gex :=
  rfl

end DefNS

/-! ---------------------------------------------------------------------------
  §2  清点总结（把 13 + 2 + 1 的账算清）
  --------------------------------------------------------------------------- -/
/-! ---------------------------------------------------------------------------
  §2  清点（**纯记录，不是定理**）
  --------------------------------------------------------------------------- -/

/-! ### 假接线余 16 = 13 纯笔记 + 2 定义模块 + 1 排除项

**这不是一个数学定理，而是一份**账目** —— 但它必须被写下，
否则「假接线余 16」这个数字会被误读为「还有 16 个模块的定理没迁移」。

| 类别 | 数量 | 性质 |
|---|---|---|
| 纯笔记（0 定理 0 定义） | 13 | **无定理可迁移** |
| 定义模块 | 2 | 仅有定义（`runAll`、`gex`） |
| stub 密集（排除） | 1 | 213 处 `Stub`，**不应消费** |

**即：可迁移的定理已经**全部**迁移完了。**

**«最后剩下的不是定理，而是笔记» —— 这个收尾形态本身是结论。**

它说明收容层的实质内容已被**完全**吸收；
留下的是**过程记录**（路线笔记、诊断、计划），
而那些**本来就不该被「消费」** —— 它们是**历史**，不是**数学**。

⚠ **本文件不声称「假接线清零」** ——
它如实记录 16 个仍未「由定理消费」的模块，
并指出**它们之中没有定理可消费**。

⚠ **本文件刻意不把这份账目写成定理** ——
像 `13 + 2 + 1 = 16` 这样的算式可用 `norm_num` 证明，
但它**不是关于代码的数学结论**，把它包装成定理是**虚报**。
**账目属于注释，不属于定理列表。**
-/

end DocumentationRegistry

end FateV2.Integration
