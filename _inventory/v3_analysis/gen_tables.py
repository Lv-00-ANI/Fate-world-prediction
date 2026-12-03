# -*- coding: utf-8 -*-
"""Emit markdown tables for the report. Run: python _inventory/v3_analysis/gen_tables.py"""
import json,os,collections,sys
sys.stdout.reconfigure(encoding='utf-8')
d=json.load(open(r'_inventory\v3_analysis/raw_decls.json',encoding='utf-8'))
A=d['A'];B=d['B']
bb=collections.defaultdict(list)
for r,x in B.items(): bb[x['basename']].append(r)
L=r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\Legacy'
Lnames=set()
for dp,_,fs in os.walk(L):
    for fn in fs:
        if fn.endswith('.lean'): Lnames.add(fn)

out=[]
out.append('#### 表 1-2a：全部 113 个 ProperFit 模块 ↔ FateV2 对应（逐模块）\n')
out.append('| # | A 模块 (ProperFit/) | B 对应 (FateV2/) | 状态 | A定理 | B定理 | A行 | B行 | 定理集一致 | Legacy有祖先 |')
out.append('|---|---|---|---|---:|---:|---:|---:|:--:|:--:|')
i=0
for r in sorted(A):
    i+=1
    x=A[r]; ms=bb.get(x['basename'],[])
    if len(ms)==1:
        b=ms[0]; y=B[b]
        st='同名对应' if b.startswith('Error/') else '改名/跨域(同名)'
        same='是' if set(x['thms'])==set(y['thms']) else '否'
        bl='有' if x['basename'] in Lnames else '—'
        out.append('| %d | %s | %s | %s | %d | %d | %d | %d | %s | %s |'%(i,r,b,st,x['thm'],y['thm'],x['lines'],y['lines'],same,bl))
    elif len(ms)==0:
        bl='有' if x['basename'] in Lnames else '—'
        out.append('| %d | %s | **（全 FateV2 均无同名）** | **仅A有** | %d | - | %d | - | - | %s |'%(i,r,x['thm'],x['lines'],bl))
    else:
        out.append('| %d | %s | MULTI:%s | 多匹配 | %d | - | %d | - | - | - |'%(i,r,';'.join(ms),x['thm'],x['lines']))
open(r'_inventory/v3_analysis/table_modules.md','w',encoding='utf-8').write('\n'.join(out))

# B-only 50 table
Aset=set(x['basename'] for x in A.values())
Bonly=[r for r in B if r.startswith('Error/') and os.path.basename(r) not in Aset]
out2=['#### 表 2-3：FateV2/Error 独有模块（50 个，A 侧无同名文件，必须保留）\n',
      '| # | 模块 | 定理 | 定义 | 行数 |','|---|---|---:|---:|---:|']
for j,r in enumerate(sorted(Bonly),1):
    x=B[r]; out2.append('| %d | %s | %d | %d | %d |'%(j,r,x['thm'],x['defn'],x['lines']))
open(r'_inventory/v3_analysis/table_bonly.md','w',encoding='utf-8').write('\n'.join(out2))

# 23 absent table
miss=[r for r in A if not bb.get(os.path.basename(r))]
out3=['#### 表 2-1：A 侧全库缺席的 23 个模块（真正需要迁入）\n',
      '| # | 模块 | 命名空间 | 定理 | 定义 | 行数 | 依赖(可解析) |','|---|---|---|---:|---:|---:|---|']
for j,r in enumerate(sorted(miss),1):
    x=A[r]
    deps=[m for m in x['imports'] if not m.startswith('Mathlib')]
    out3.append('| %d | %s | `%s` | %d | %d | %d | %d 条（见 §3） |'%(j,r,' / '.join(x['namespaces']),x['thm'],x['defn'],x['lines'],len(deps)))
open(r'_inventory/v3_analysis/table_aonly.md','w',encoding='utf-8').write('\n'.join(out3))
print('wrote table_modules.md (%d rows), table_bonly.md (%d), table_aonly.md (%d)'%(i,len(Bonly),len(miss)))
