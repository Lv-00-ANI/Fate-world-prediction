# -*- coding: utf-8 -*-
"""Cross-domain migration plan + regenerate Error-internal classification (without cross ones).
Run: python _inventory/v3_analysis/gen_cross.py
"""
import json,collections,os,re,sys
sys.stdout.reconfigure(encoding='utf-8')
OUT=r'_inventory/v3_analysis'
rows=json.load(open(os.path.join(OUT,'final_classify.json'),encoding='utf-8'))
raw=json.load(open(os.path.join(OUT,'raw_decls.json'),encoding='utf-8'))
B=raw['B']; bl=json.load(open(os.path.join(OUT,'blast.json'),encoding='utf-8')); extref=bl['error_modules_ext_ref']

# cross-domain decisions: base -> (targetDomain, targetSubfolder, verdict, newns)
CROSS={
 'GridGeometry':('Rules','Rules/','必须迁（本质几何）','FateV2.Rules.GridGeometry'),
 'TightCells':('Rules','Rules/','必须迁（本质几何）','FateV2.Rules.TightCells'),
 'MainLoopSupportBridge':('Loop','Loop/','可留可迁（建议迁：主循环桥）','FateV2.Loop.MainLoopSupport'),
 'Layer1NoisyChain':('Loop','Loop/','可留可迁（建议迁：重度依赖 Loop）','FateV2.Loop.Layer1NoisyChain'),
}
# the other 5 boundary modules: stay in Error but land in subdir
STAY={
 'OptimalFit':('Basic','Error/Basic/','必须留 Error（v3 Basic）','FateV2.Error.Core'),
 'OptimalityGapTheory':('Bound','Error/Bound/','必须留 Error（本质最优性间隙=误差界）','FateV2.Error.OptimalityGapTheory'),
 'OptimalityPattern':('Bound','Error/Bound/','必须留 Error','FateV2.Error.OptimalityPattern'),
 'OptimalityThirdInstance':('Bound','Error/Bound/','必须留 Error','FateV2.Error.OptimalityThirdInstance'),
 'FinCondIndepSymm':('Composition','Error/Composition/','可留可迁（建议留：0 引用，主题=条件独立）','FateV2.Error.FinCondIndepSymm'),
}
def ns(key):
    m=B['Error/%s.lean'%key]['namespaces']; return ' / '.join(m) if m else '(root)'
def thm(key): return B['Error/%s.lean'%key]['thm']
def refs(key): return extref.get('Error/%s.lean'%key,[])

# ---- Error-internal table (exclude CROSS) ----
err=[r for r in rows if r['base'] not in CROSS]
def dpath(r): return 'Error/%s/%s/'%(r['sub'],r['grp']) if r['grp'] else 'Error/%s/'%r['sub']
t=['#### 表 A：留在 Error 的模块 → v3 子目录（跨域的 4 个见 §3.5）\n',
   '| # | 现文件 | 目标子目录 | 现命名空间 | 定理 | 归类依据 |','|---|---|---|---:|---:|---|']
for i,r in enumerate(sorted(err,key=lambda x:(x['sub'],x['grp'],x['base'])),1):
    t.append('| %d | `Error/%s` | `%s` | `%s` | %d | %s |'%(i,r['file'],dpath(r),r['ns'],r['th'],r['note']))
open(os.path.join(OUT,'ref_table_classify_v2.md'),'w',encoding='utf-8').write('\n'.join(t))

agg=collections.defaultdict(lambda:[0,0])
for r in err:
    k=r['sub']+('/'+r['grp'] if r['grp'] else ''); agg[k][0]+=1; agg[k][1]+=r['th']
o=['#### 表 B：留在 Error 的模块按子目录汇总\n','| v3 子目录 | 模块数 | 定理数 |','|---|---:|---:|']
for k in sorted(agg): o.append('| `Error/%s/` | %d | %d |'%(k,agg[k][0],agg[k][1]))
o.append('| **合计（留 Error）** | **%d** | **%d** |'%(len(err),sum(r['th'] for r in err)))
open(os.path.join(OUT,'ref_table_dirs_v2.md'),'w',encoding='utf-8').write('\n'.join(o))

# ---- cross / boundary table (the 9) ----
x=['#### 表 D：9 个边界模块的最终归属（含跨域）\n',
   '| 模块 | 现命名空间 | 定理 | 归属判定 | 目标位置 | 新模块 id | 新命名空间 | 需同步改的外部引用 |',
   '|---|---|---:|---|---|---|---|---|']
for base in ['GridGeometry','TightCells','MainLoopSupportBridge','Layer1NoisyChain','OptimalFit','OptimalityGapTheory','OptimalityPattern','OptimalityThirdInstance','FinCondIndepSymm']:
    if base in CROSS:
        dom,sub,verdict,newns=CROSS[base]; tgt='`FateV2/%s/`'%dom; nid='FateWorld.FateV2.%s.%s'%(dom,base)
    else:
        subdir,sub,verdict,newns=STAY[base]; tgt='`%s`'%sub; nid='FateWorld.FateV2.Error.%s'%base
    rs=refs(base)
    rsx='; '.join('`%s`'%x.replace('GroupA.lean','GroupA.lean') for x in rs) if rs else '**无（0 引用）**'
    x.append('| `%s` | `%s` | %d | %s | %s | `%s` | `%s` | %s |'%(base,ns(base),thm(base),verdict,tgt,nid,newns,rsx))
open(os.path.join(OUT,'table_cross.md'),'w',encoding='utf-8').write('\n'.join(x))

# numbers for narrative
err_th=sum(r['th'] for r in err)
cross_th=sum(thm(k) for k in CROSS)
print('Error-internal modules:',len(err),' thm:',err_th)
print('Cross moved out:',len(CROSS),' thm:',cross_th)
print('5 boundary stay-in-Error covered:',len(STAY))
print('dirs:',dict((k,v) for k,v in agg.items()))
print('Rules += GridGeometry,TightCells ; Loop += MainLoopSupportBridge,Layer1NoisyChain')
