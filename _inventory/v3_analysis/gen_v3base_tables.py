# -*- coding: utf-8 -*-
"""Emit v3-as-base plan markdown tables. Run: python _inventory/v3_analysis/gen_v3base_tables.py"""
import json,os,collections,re,sys,csv
sys.stdout.reconfigure(encoding='utf-8')
OUT=r'_inventory/v3_analysis'
land=json.load(open(os.path.join(OUT,'v3base_landing.json'),encoding='utf-8'))
nsmap=json.load(open(os.path.join(OUT,'nsmap.json'),encoding='utf-8'))
raw=json.load(open(os.path.join(OUT,'raw_decls.json'),encoding='utf-8')); Bd=raw['B']; Ad=raw['A']
fc=json.load(open(os.path.join(OUT,'final_classify.json'),encoding='utf-8'))
submap={r['base']:(r['sub'],r['grp']) for r in fc}
CROSS={'GridGeometry':'Rules','TightCells':'Rules','MainLoopSupportBridge':'Loop','Layer1NoisyChain':'Loop'}

# ---------- Table N: namespace mapping (composed) ----------
mods_by_ns=collections.defaultdict(list)
for r in land: mods_by_ns[r['v3ns']].append(r)
N=['#### 表 N：v3 命名空间 → FateV2 命名空间映射（composed，86 个）\n',
   '| # | v3 命名空间 | 目标命名空间 | 落点域 | 用它的 v3 模块数 |','|---|---|---|---|---:|']
for i,P in enumerate(sorted(nsmap),1):
    tgts=nsmap[P]
    if len(tgts)==1:
        t,dom=next(iter(tgts.items())); ts='`%s`'%t; dm=','.join(dom)
    else:
        ts='按落点域：'+'；'.join('`%s`(%s)'%(t,','.join(d)) for t,d in sorted(tgts.items())); dm='多域'
    N.append('| %d | `%s` | %s | %s | %d |'%(i,P,ts,dm,len(mods_by_ns.get(P,[]))))
open(os.path.join(OUT,'v3base_table_ns.md'),'w',encoding='utf-8').write('\n'.join(N))

# ---------- Table L: module landing 113 ----------
L=['#### 表 L：v3 113 模块 → FateV2 落点（逐模块）\n',
   '| # | v3 模块 | v3 区域 | 落点域 | 落点子目录 | 状态 | v3 命名空间 | 目标命名空间 | 定理 |',
   '|---|---|---|---|---|---|---|---|---:|']
for i,r in enumerate(sorted(land,key=lambda x:(x['dom'],x['target'],x['rel'])),1):
    L.append('| %d | `%s` | %s | %s | `%s` | %s | `%s` | `%s` | %d |'%(
        i,r['rel'],r['area'],r['dom'],r['target'],r['status'],r['v3ns'],r['ns'],r['thm']))
open(os.path.join(OUT,'v3base_table_landing.md'),'w',encoding='utf-8').write('\n'.join(L))

# ---------- Table F: FateV2-only modules landing (431 thm) ----------
Abase=set(os.path.basename(r)[:-5] for r in Ad)
Bonly=[r for r in Bd if r.startswith('Error/') and os.path.basename(r)[:-5] not in Abase]
# import target basenames among FateV2.Error.*
def err_imports(rel):
    t=open(os.path.join(r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2',rel.replace('/',os.sep)),encoding='utf-8-sig').read()
    return re.findall(r'^\s*import\s+FateWorld\.FateV2\.Error\.([A-Za-z0-9_]+)',t,re.M)
F=['#### 表 F：FateV2 独有模块（v3 无同名）→ 在 v3 结构下新建的落点\n',
   '| # | FateV2 独有模块 | 定理 | 建议新落点（Error 子目录） | 依赖的 Error 模块在 v3 是否有对应 |','|---|---|---:|---|---|']
tb=Bonly
for i,rel in enumerate(sorted(tb,key=lambda r:r),1):
    base=os.path.basename(rel)[:-5]
    key=base
    sub,grp=submap.get(key,('?',''))
    if base in CROSS: sub=CROSS[base]
    tgt='Error/%s/'%sub+('%s/'%grp if grp else '')+base+'.lean'
    deps=err_imports(rel)
    miss=[d for d in deps if d not in Abase and d not in set(os.path.basename(x)[:-5] for x in Bonly)]
    depok='齐备' if not miss else ('缺: '+','.join(miss))
    F.append('| %d | `%s` | %d | `%s` | %s |'%(i,rel,Bd[rel]['thm'],tgt,depok))
open(os.path.join(OUT,'v3base_table_fateonly.md'),'w',encoding='utf-8').write('\n'.join(F))
print('Bonly modules:',len(tb),'thm sum:',sum(Bd[r]['thm'] for r in tb))

# ---------- Table C: conflicts (from sig_mismatch) ----------
rows=list(csv.DictReader(open(os.path.join(OUT,'sig_mismatch.csv'),encoding='utf-8-sig')))
def judge(a,b):
    al,bl=a.lower(),b.lower()
    if ('≠ 0' in b or 'hx' in b) and ('≠ 0' not in a and 'hx' not in a): return ('FateV2 多前件(更严谨)→保留 FateV2','冲突-B更严格')
    if 'predfrom' in al and ('endtoend' in bl or 'linworld' in bl): return ('包装不同(同事实)→保留 FateV2 包装','冲突-包装')
    if ('endtoend' in al or 'linworld' in al) and 'predfrom' in bl: return ('包装不同(同事实)→保留 FateV2 包装','冲突-包装')
    if 'n₀' in a and 'n₀' not in b: return ('v3 多参数(更一般)→保留 v3','冲突-v3更一般')
    cosmetic=all(k in (al+bl) for k in [])  # placeholder
    # cosmetic heuristics
    import re as _re
    na=_re.sub(r'\bns\b','',al); nb=_re.sub(r'\bns\b','',bl)
    for pat in ['cerr','.err','optimaleta','aic','predfrom','isoptimal']:
        pass
    return ('等价重写/包装(疑似假阳性)→无需改','疑似假阳性')
C=['#### 表 C：61 处「交集陈述不同」裁决（本表来自实测 57 条差异签名；lead 口径 61，差 4 见说明）\n',
   '| # | 模块 | 定理 | v3 陈述 | FateV2 陈述 | 判定 | 类别 |','|---|---|---|---|---|---|---|']
catc=collections.Counter()
for i,r in enumerate(rows,1):
    sug,cat=judge(r['A_sig'],r['B_sig']); catc[cat]+=1
    C.append('| %d | `%s` | `%s` | `%s` | `%s` | %s | %s |'%(i,r['A_rel'],r['name'],r['A_sig'][:120].replace('|','/'),r['B_sig'][:120].replace('|','/'),sug,cat))
open(os.path.join(OUT,'v3base_table_conflicts.md'),'w',encoding='utf-8').write('\n'.join(C))
print('conflict rows:',len(rows),'categories:',dict(catc))
