# -*- coding: utf-8 -*-
"""Final authoritative classification of 115 Error modules -> v3 subdirs.
Rule: for the 65 intersection modules use v3's ACTUAL subdir; for B-only use family rules
      with a few documented refinements over the lead's draft.
Run: python _inventory/v3_analysis/classify2.py
"""
import os,re,json,collections,sys
sys.stdout.reconfigure(encoding='utf-8')
B=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2\Error"
A=r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
AW=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
def strip_c(t):
    t=re.sub(r'/-.*?-/',lambda m:'\n'*m.group(0).count('\n'),t,flags=re.S)
    return re.sub(r'--[^\n]*','',t)
def thm(p):
    t=strip_c(open(p,encoding='utf-8-sig').read())
    return len(re.findall(r'^\s*(?:(?:private|protected|noncomputable)\s+)*theorem\s',t,re.M))
def ns(p):
    t=open(p,encoding='utf-8-sig').read()
    m=re.findall(r'^\s*namespace\s+([A-Za-z0-9_.]+)',t,re.M); return m[0] if m else '(none)'
# v3 area for intersection
bb=collections.defaultdict(list)
for dp,_,fs in os.walk(AW):
    for f in fs:
        if f.endswith('.lean') and dp.startswith(os.path.join(AW,'Error')):
            bb[f].append(os.path.relpath(os.path.join(dp,f),AW).replace('\\','/'))
def a_area(basename):
    p=os.path.join(A,basename)
    if not os.path.exists(p): return None
    t=open(p,encoding='utf-8-sig').read()
    return None
# build A basename->area
Aare={}
for dp,_,fs in os.walk(A):
    for f in fs:
        if f.endswith('.lean'):
            rel=os.path.relpath(os.path.join(dp,f),A).replace('\\','/')
            Aare[f[:-5]]=(rel.split('/')[0] if '/' in rel else '(root)')
# Error basenames set
Efiles=sorted(f for f in os.listdir(B) if f.endswith('.lean'))
Ebase={f[:-5] for f in Efiles}
# v3 subdir for a basename IF that basename exists in A AND maps into Error
# (all 65 intersection are those whose basename in Ebase and in Aare with area in the 9 dirs)
DIRMAP={'Basic':'Basic','Boundary':'Boundary','Bound':'Bound','Composition':'Composition','Sigma':'Sigma',
        'Identifiability':'Identifiability','Dimension':'Dimension','Estimation':'Estimation','Geometry':'Geometry'}

OVR={  # B-only refinements (subdir, subgroup, note)
 'H3LowerBound':('Bound','','lead: Bound'), 'H5AdjudicationK':('Bound','','lead: Bound'),
 'BlockLayerLowerBound':('Bound','','lead: Bound'), 'ErrorQuadruple':('Bound','','lea: Bound'),
 'LoopBound':('Bound','','跨域 Rules，lead: Bound'), 'LoopBoundReal':('Bound','','跨域 Loop，lead: Bound'),
 'Layer1NoisyChain':('Bound','','跨域 Loop，lead: Bound'), 'PipelineLipschitz':('Bound','','lead: Bound'),
 'ContinuousEvalQ':('Bound','','**偏离 lead**：ℚ 值 thetaN 递推求值，属上界计算'),
 'AudUnivLayer2':('Boundary','','**偏离 lead**：内容为 univ_* 边界定理，比照 v3 UniversalBoundary 归 Boundary'),
 'AudUnivLayer2b':('Boundary','','**偏离 lead**：同上'),
 'AdjudicationKUnified':('Boundary','','lead: Boundary（裁决层谱）'),
 'ShellEscrow':('Composition','','预算托管组合，lead: Composition'),
 'MainLoopSupportBridge':('Composition','','跨域 Loop 桥接，lead: Composition'),
 'FinCondIndepSymm':('Composition','','自含；lead: Composition/顶层'),
 'CfNecessity':('Identifiability','','**偏离 lead**：反事实必要性=因果可辨识，且跨 Predict'),
 'GaussMarkovScalarSymm':('Estimation','','Gauss-Markov 对称'), 'EstimateErrorBound':('Estimation','','估计侧误差界'),
 'ObsErrorRandom':('Estimation','','估计'), 'ObsEstSharp':('Estimation','','估计'),
 'ObsEstimationStrongG4Link':('Estimation','','估计'), 'ObsEstimationWeakConsumer':('Estimation','','估计'),
 'NoiseIdentifiability':('Identifiability','','噪声可辨识'),
 'R44SigmaAssembly':('Sigma','','σ 组合装配'),
 'OptimalityThirdInstance':('Bound','','跨域 Predict，lead: Bound'),
}
def classify(base):
    # intersection -> v3 area
    if base in Aare and Aare[base] in DIRMAP and base in Ebase and base in Aare:
        # ensure it's genuinely an intersection (A area is one of 9)
        pass
    if base in Aare and Aare[base] in DIRMAP:
        return (DIRMAP[Aare[base]],'', 'v3 实际归类')
    # B-only families
    if base.startswith('ErrorBoundE'): return ('Bound','E','误差界 E 系列')
    if base.startswith('FirstLayer'): return ('Bound','FirstLayer','第一层误差界')
    if base.startswith('ChainErrorBudget'): return ('Bound','Chain','链式误差预算')
    if base in OVR: return OVR[base]
    return ('UNCLASSIFIED','','')

rows=[]
for f in Efiles:
    b=f[:-5]; sub,grp,note=classify(b)
    rows.append(dict(file=f,base=b,sub=sub,grp=grp,note=note,ns=ns(os.path.join(B,f)),th=thm(os.path.join(B,f))))
unc=[r['base'] for r in rows if r['sub']=='UNCLASSIFIED']
print('total',len(rows),'unclassified',unc)
c=collections.Counter(r['sub'] for r in rows); print('by dir',dict(c))
print('THM total (stripped):',sum(r['th'] for r in rows))
json.dump(rows,open(r'_inventory/v3_analysis/final_classify.json','w',encoding='utf-8'),ensure_ascii=False,indent=1)

def dpath(r): return 'Error/%s/%s/'%(r['sub'],r['grp']) if r['grp'] else 'Error/%s/'%r['sub']
out=['#### 表 A：FateV2/Error 现有 115 模块 → v3 子目录归类（逐文件）\n',
     '| # | 现文件 | 目标子目录 | 现命名空间 | 定理 | 归类依据 |','|---|---|---|---:|---:|---|']
for i,r in enumerate(sorted(rows,key=lambda x:(x['sub'],x['grp'],x['base'])),1):
    out.append('| %d | `Error/%s` | `%s` | `%s` | %d | %s |'%(i,r['file'],dpath(r),r['ns'],r['th'],r['note']))
open(r'_inventory/v3_analysis/ref_table_classify.md','w',encoding='utf-8').write('\n'.join(out))
agg=collections.defaultdict(lambda:[0,0])
for r in rows:
    k=r['sub']+('/'+r['grp'] if r['grp'] else ''); agg[k][0]+=1; agg[k][1]+=r['th']
o2=['#### 表 B：按 v3 子目录汇总（115 模块，重构前）\n','| v3 子目录 | 模块数 | 定理数 |','|---|---:|---:|']
for k in sorted(agg): o2.append('| `Error/%s/` | %d | %d |'%(k,agg[k][0],agg[k][1]))
o2.append('| **合计** | **115** | **%d** |'%sum(r['th'] for r in rows))
open(r'_inventory/v3_analysis/ref_table_dirs.md','w',encoding='utf-8').write('\n'.join(o2))
print('done')
