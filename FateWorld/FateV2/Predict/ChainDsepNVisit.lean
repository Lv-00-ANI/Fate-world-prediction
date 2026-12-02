import FateWorld.FateV2.Modeling.CausBayesBall
import FateWorld.FateV2.Predict.ChainDsepN
import FateWorld.FateV2.Modeling.CausSeparation
import Mathlib.Tactic

namespace FateV2.Predict.Stage2.ChainDsepN

open FateV2.Modeling

open Finset
open FateV2.Modeling.Graph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-!
  # Predict · ChainDsepNVisit

  ## 迁移登记
  - 来源：`FateWorld/Legacy/ChainDsepNVisit.lean`
  - 动作：B 适配（import 重定向 + 命名空间 + open 改写）
  - 依赖重定向：_root.CausBayesBall, _root.CausSeparation
  - 补充 open 域：FateV2.Modeling
  - 补充 open 兄弟：无
  - 改动：**仅 import / 命名空间 / open**。定义、定理、证明体逐字保留。
  - 状态：已迁移
-/



/-! **该定理已移至 `ChainDsepN.lean`**（原处为逐字重复的副本）。

两文件的证明完全相同；保留一份以避免跨模块重名
（重名会使 `import FateWorld` 失败，见 `_inventory/重名声明审计.md`）。 -/
-- 公理审计
#print axioms visited_subset_bbReachAux

end FateV2.Predict.Stage2.ChainDsepN
