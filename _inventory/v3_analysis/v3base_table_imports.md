#### 表 I：Error 外部 import 改写（按来源域）

| 来源域 | 指向 Error 的 import 边数 | 涉及文件数 | 改写规则 |
|---|---:|---:|---|
| Integration | 42 | 36 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| Loop | 36 | 19 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| Predict | 12 | 11 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| Demo | 3 | 3 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| Core | 1 | 1 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| GroupA.lean | 65 | 1 | 集中点：**65 条** import 逐条按新子目录改写（见 §5 说明） |
| Modeling | 2 | 1 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| GroupD.lean | 1 | 1 | import FateWorld.FateV2.Error.X → ...Error.<Sub>.X |
| **合计** | **162** | **73** | 仅改 import 行，basename 不变（4 个跨域件例外：改域前缀） |