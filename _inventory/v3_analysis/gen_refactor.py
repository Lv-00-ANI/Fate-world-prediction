# -*- coding: utf-8 -*-
"""Emit refactor tables. Run: python _inventory/v3_analysis/gen_refactor.py"""
import json,collections,sys
sys.stdout.reconfigure(encoding='utf-8')
rows=json.load(open(r'_inventory/v3_analysis/classify.json',encoding='utf-8'))

def dpath(r):
    if r['grp']: return 'Error/%s/%s/'%(r['sub'],r['grp'])
    return 'Error/%s/'%r['sub']

# table 115
out=['#### 表 A：FateV2/Error 现有 115 模块 → v3 子目录归类（逐文件）\n',
     '| # | 现文件（flat） | 目标子目录 | 现命名空间 | 定理 | 文档标题 | 归类依据 |',
     '|---|---|---|---|---:|---|---|']
for i,r in enumerate(sorted(rows,key=lambda x:(x['sub'],x['grp'],x['base'])),1):
    out.append('| %d | `Error/%s.lean` | `%s` | `%s` | %d | %s | %s |'%(
        i,r['file'],dpath(r),r['ns'],r['th'],r['title'].replace('|','/'),r['why']))
open(r'_inventory/v3_analysis/table_classify.md','w',encoding='utf-8').write('\n'.join(out))

# per-dir summary
agg=collections.defaultdict(lambda:[0,0,0])  # mods, thm, subgroups-set
for r in rows:
    key=r['sub']+('/'+r['grp'] if r['grp'] else '')
    agg[key][0]+=1; agg[key][1]+=r['th']
out2=['#### 表 B：按 v3 子目录汇总（115 模块，重构前）\n',
      '| v3 子目录 | 模块数 | 定理数 |','|---|---:|---:|']
for k in sorted(agg): out2.append('| `Error/%s/` | %d | %d |'%(k,agg[k][0],agg[k][1]))
out2.append('| **合计** | **115** | **%d** |'%sum(r['th'] for r in rows))
open(r'_inventory/v3_analysis/table_dirs.md','w',encoding='utf-8').write('\n'.join(out2))

# 23 additions landing
add=[
 ('Bound/LipschitzTransferGap.lean','Error/Bound/','`FateV2.Error.Bound`'),
 ('Bound/LipschitzTransferSup.lean','Error/Bound/','`FateV2.Error.Bound`'),
 ('Bound/MultiClass.lean','Error/Bound/','`FateV2.Error.Bound`'),
 ('Bound/ResolutionBudget.lean','Error/Bound/','`FateV2.Error.Bound`'),
 ('Boundary/BoundaryStrictBoth.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/CarrierBridge.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/ConstraintMonotone.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/Decidability.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/ProfileDetermined.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/ScaleTheory.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/ScaleTheoryImage.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/Spectrum.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/Stability.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Boundary/UniversalBoundary.lean','Error/Boundary/','`FateV2.Error.Boundary`'),
 ('Composition/BandComposition.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Composition/BandCompositionGeneral.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Composition/BandCompositionIndexed.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Composition/BandMinimalHypotheses.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Composition/BandScale.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Composition/BandToleranceSharp.lean','Error/Composition/','`FateV2.Error.Composition`'),
 ('Constructive.lean','Error/（根）','`FateV2.Error`'),
 ('Sigma/SigmaFromSequence.lean','Error/Sigma/','`FateV2.Error.Sigma`'),
 ('Sigma/SigmaNotEndpointDetermined.lean','Error/Sigma/','`FateV2.Error.Sigma`'),
]
out3=['#### 表 C：v3 缺失的 23 模块 → FateV2/Error 落点\n',
      '| # | v3 模块 | 目标路径 | 目标命名空间 |','|---|---|---|---|']
for i,(a,p,ns) in enumerate(add,1): out3.append('| %d | `%s` | `%s` | %s |'%(i,a,p,ns))
open(r'_inventory/v3_analysis/table_add.md','w',encoding='utf-8').write('\n'.join(out3))
print('wrote table_classify.md(%d), table_dirs.md, table_add.md(%d)'%(sum(1 for r in rows),len(add)))
print('front totals: modules=%d thm=%d'%(len(rows),sum(r['th'] for r in rows)))
