import FateWorld
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# 公理测绘器 —— 一次遍历 `FateV2` **全部常量**，输出其公理依赖

## 为什么用元程序而不是逐条 `#print axioms`

`FateV2` 有 **12,732** 条定理/引理（另有大量 `def`）。
逐条 `#print axioms` 需要同样多次命令，且每次都要先解析名字
——而名字提取本身就是出错源（本轮实测：靠源码扫描提取的 776 个名字中
**100 个根本无法解析**，根因是 `namespace` / `end` 配平在个别文件里
不是逐行可判的）。

元程序走 `Environment` 常量表，**一次遍历**覆盖全部，**名字直接来自环境**，
不存在「猜名字」问题。

## API 要点

`Lean.collectAxioms` 是**单子式**的：

```lean
let axioms ← Lean.collectAxioms name      -- MetaM / CoreM NameSet
```

（`Mathlib/Util/AssertNoSorry.lean` 即这样用法。）

## 输出（CSV，stdout）

    模块,常量名,是否命题,公理数,公理列表

公理列表以 `;` 分隔；零公理写空。汇总写 stderr。
-/

open Lean Elab Command

namespace AxiomMap

/-- 经典三条（裁决 D-016）。 -/
def classicalAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-- `pref` 是否为 `nm` 的前缀。 -/
def under (pref : Name) (nm : Name) : Bool := pref.isPrefixOf nm

/-- 取域（名字第二段）。 -/
def domainOf (nm : Name) : String :=
  match nm.components with
  | _ :: d :: _ => d.toString
  | _ => "?"

end AxiomMap

open AxiomMap in
run_cmd do
  let env ← getEnv

  -- 1. 纯函数收集全部 `FateV2.` 常量
  let names : Array Name :=
    env.constants.fold (init := #[]) fun acc nm _ =>
      if under `FateV2 nm then acc.push nm else acc

  -- 2. 稳定排序
  let sorted := names.qsort (fun a b => a.toString < b.toString)

  IO.println "模块,常量名,是否命题,公理数,公理列表"

  let mut total := 0
  let mut zeroAx := 0
  let mut withClassical := 0
  let mut withOther := 0
  let mut others : Array String := #[]

  for nm in sorted do
    let axs ← Lean.collectAxioms nm
    let strs : List String := axs.toList.map (fun n => n.toString)
    let sortedAxs := strs.mergeSort (· < ·)
    let rendered := String.intercalate ";" sortedAxs
    total := total + 1
    if sortedAxs.isEmpty then
      zeroAx := zeroAx + 1
    else
      if sortedAxs.any (fun p => classicalAxioms.contains p) then
        withClassical := withClassical + 1
      let odd := sortedAxs.filter (fun p => !classicalAxioms.contains p)
      if !odd.isEmpty then
        withOther := withOther + 1
        others := others.push s!"{nm} -> {odd}"
    let isPropConst ← liftTermElabM do
      let ci ← getConstInfo nm
      Meta.isProp ci.type
    let propTag := if isPropConst then "prop" else "data"
    IO.println s!"{domainOf nm},{nm},{propTag},{sortedAxs.length},{rendered}"

  IO.eprintln s!"[SUMMARY] total={total} zero_axiom={zeroAx} \
with_classical={withClassical} with_other={withOther}"
  if !others.isEmpty then
    IO.eprintln "[NONCLASSICAL]"
    for o in others do
      IO.eprintln s!"  {o}"
