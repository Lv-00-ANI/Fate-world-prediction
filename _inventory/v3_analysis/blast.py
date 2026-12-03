# -*- coding: utf-8 -*-
"""Blast radius: which modules import each FateV2/Error module, and from which domain.
Moving Error/*.lean into subdirs changes module IDs -> every importer must update.
Run: python _inventory/v3_analysis/blast.py
"""
import os,re,sys,collections,json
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
def modid(rel): return 'FateWorld.FateV2.'+rel[:-5].replace('/','.')
id2rel={modid(r):r for r in B}
imp={r:re.findall(r'^\s*import\s+(FateWorld\.FateV2\.[A-Za-z0-9_.]+)',open(os.path.join(B_ROOT,r.replace('/',os.sep)),encoding='utf-8-sig').read(),re.M) for r in B}
err=[r for r in B if r.startswith('Error/')]
errset=set(modid(r) for r in err)

# reverse edges INTO Error modules
ext=collections.defaultdict(set)   # target Errmodule -> set of external importers(domain/file)
internal=0
extedges=0
domainedges=collections.Counter()
importers_ext=set()
for r,deps in imp.items():
    dom=r.split('/')[0]
    for d in deps:
        if d in errset:
            if dom=='Error':
                internal+=1
            else:
                extedges+=1
                importer_dom=dom
                ext[d].add(r)
                importers_ext.add(r)
                domainedges[importer_dom]+=1

print('Error modules:',len(err))
print('intra-Error import edges (source->Error target):',internal)
print('external import edges (non-Error source -> Error target):',extedges)
print('distinct external importer modules:',len(importers_ext))
print('\n=== external import edges by importer domain ===')
for k,v in domainedges.most_common(): print('  %-14s %d edges'%(k,v))
print('\n=== Error modules imported from OUTSIDE Error, with external importer count (top 40) ===')
rows=sorted(((len(s),id2rel[t],sorted(s)) for t,s in ext.items()),reverse=True)
for n,rel,imps in rows[:40]:
    print('  %2d  %-38s <- e.g. %s'%(n,rel,', '.join(x.split('/')[0]+'/'+os.path.basename(x) for x in imps[:3])))
print('\nTotal Error modules referenced externally:',len(ext))
print('Error modules with ZERO external refs:',len(errset)-len(ext))
# save mapping for doc
json.dump({'ext_edges_by_domain':dict(domainedges),'ext_distinct_importers':len(importers_ext),
           'ext_edge_total':extedges,'intra_error_edges':internal,
           'error_modules_ext_ref':{id2rel[t]:sorted(s) for t,s in ext.items()}},
          open(os.path.join(OUT,'blast.json'),'w',encoding='utf-8'),ensure_ascii=False,indent=1)
