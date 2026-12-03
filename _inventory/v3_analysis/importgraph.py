# -*- coding: utf-8 -*-
"""Import-graph + merge-risk analysis over FateV2.
- Full reverse-dependency map (who imports each Error module) repo-wide.
- Which B-only Error modules depend on 'hot' modules that A changed.
Run: python _inventory/v3_analysis/importgraph.py
"""
import os,re,sys,json,collections
sys.stdout.reconfigure(encoding='utf-8')
B_ROOT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
OUT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\_inventory\v3_analysis"

def walk(root):
    o=[]
    for dp,_,fs in os.walk(root):
        for fn in fs:
            if fn.endswith('.lean'): o.append(os.path.relpath(os.path.join(dp,fn),root).replace('\\','/'))
    return sorted(o)
B=walk(B_ROOT)
def modid(rel): return 'FateWorld.FateV2.'+rel[:-5].replace('/','/').replace('/','.')
id2rel={modid(r):r for r in B}
imports={r:re.findall(r'^\s*import\s+(FateWorld\.FateV2\.[A-Za-z0-9_.]+)',open(os.path.join(B_ROOT,r.replace('/',os.sep)),encoding='utf-8-sig').read(),re.M) for r in B}
# reverse map: module-id -> importers
rev=collections.defaultdict(list)
for r,deps in imports.items():
    for d in deps:
        rev[d].append(r)

# Hot modules A changed (divergent statements) - relative Error paths
hot=['Error/ChainBudgetBound.lean','Error/OptimalityGapTheory.lean','Error/SigmaLandscape.lean',
     'Error/ChainErrorBudgetGrounded.lean','Error/SigmaGammaFromData.lean','Error/SigmaUnified.lean',
     'Error/SigmaEstimation.lean','Error/BridgeNW.lean','Error/LipschitzTransfer.lean','Error/OptimalStop.lean']
print('=== Reverse dependents (repo-wide) of A-divergent modules ===')
for h in hot:
    mid=modid(h)
    deps=sorted(set(rev.get(mid,[])))
    err=[x for x in deps if x.startswith('Error/')]
    print('%-38s imported by %d modules (%d in Error)'%(h,len(deps),len(err)))
    if err: print('      Error importers:', ', '.join(err))

# B-only Error modules (no same basename in A)
A_ROOT=r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
Arel=walk(A_ROOT); Aset=set(os.path.basename(x) for x in Arel)
Bonly=[r for r in B if r.startswith('Error/') and os.path.basename(r) not in Aset]
print('\n=== B-only Error modules that import an A-divergent module ===')
hotmid={modid(h):h for h in hot}
found=False
for r in sorted(Bonly):
    hits=[hotmid[d] for d in imports[r] if d in hotmid]
    if hits: print('  %-38s -> imports %s'%(r,', '.join(hits))); found=True
if not found: print('  (none directly import a divergent module)')

# deeper: one hop - B-only imports X, X imports hot
print('\n=== B-only Error modules reaching a divergent module within 2 hops ===')
def reaches2(r):
    out=set()
    for d1 in imports[r]:
        if d1 in hotmid: out.add(hotmid[d1])
        for d2 in imports.get(id2rel.get(d1,''),[]):
            if d2 in hotmid: out.add(hotmid[d2])
    return out
for r in sorted(Bonly):
    s=reaches2(r)
    if s: print('  %-38s ~> %s'%(r,', '.join(sorted(s))))

# also: which of the 50 B-only modules import ANY of the 65 intersection Error modules (common case)
inter=[r for r in B if r.startswith('Error/') and os.path.basename(r) in Aset]
interset=set(modid(x) for x in inter)
cnt=0
for r in Bonly:
    if any(d in interset for d in imports[r]): cnt+=1
print('\nB-only Error modules importing >=1 intersection Error module: %d / %d'%(cnt,len(Bonly)))
