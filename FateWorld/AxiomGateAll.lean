import FateWorld.FateV2All
import FateWorld.FateV2.Meta.AxiomGate

/-!
# `AxiomGateAll` —— **全库**公理闸门（构建期强制）

## 与 `FateV2/Meta/AxiomGate.lean` 的分工

| 文件 | 覆盖范围 | 是否进默认构建 |
|---|---|---|
| `FateV2/Meta/AxiomGate.lean` | `Core`（零公理）/ `Classical` / `Bridge` | 是 |
| **本文件** | **整个 `FateV2.`**（1072 模块） | 是 |

## 为什么现在才可能

本文件 `import FateWorld.FateV2All` ——
而 `FateV2All` 是第 227 轮才建成的：

**总入口 `FateWorld.lean` 同时导入 `FateV2/` 与 `Legacy/`，
两层命名空间未隔离，有 154 处跨层重名，所以总入口根本无法构建**
（详见 `_inventory/重名声明审计.md`）。

第 226–227 轮修掉 `FateV2` 内部的 3 处重名后，
`FateV2All` 成为**第一个能让整个验证层汇入单一环境的入口**
（`Build completed successfully (9731 jobs)`）。

## 它强制什么

「**全库只用三条经典公理**」——
`propext` / `Classical.choice` / `Quot.sound`，别无第四条。

**并且它会抓 `sorry`**：`Lean.collectAxioms` 把 `sorryAx` 也列为公理，
而 `sorryAx` 不在允许列表里 ⟹ **任何 `sorry` 都会让本闸门失败**。
这比文本扫描（`check_sorry.py`）更强：它抓的是**编译后的实际依赖**。

## 与实测的一致性

第 223 轮的环境遍历测绘（`_inventory/公理测绘.csv`，11,923 个常量）
得出：`with_other = 0`，且公理集合恰为三条。
本闸门是把同一结论变成**每次构建都强制**。

⚠ **本闸门不覆盖 `Legacy/`** —— 它没有入口（154 处跨层重名未解决）。
-/

namespace FateV2.Meta

/-! **全库硬约束**：`FateV2.` 下所有手写命题只许依赖三条经典公理。

失败时 Lean 会逐条列出「哪个声明、越了哪条公理」。 -/
#assert_axioms_subset_in FateV2 "propext Classical.choice Quot.sound"

end FateV2.Meta
