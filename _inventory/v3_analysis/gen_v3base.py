# -*- coding: utf-8 -*-
"""v3-as-base plan: module landing (113) + namespace mapping (composed) + counts.
Run: python _inventory/v3_analysis/gen_v3base.py
"""
import json,re,os,collections,sys
sys.stdout.reconfigure(encoding='utf-8')
OUT=r'_inventory/v3_analysis'
A=r'C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit'
raw=json.load(open(os.path.join(OUT,'raw_decls.json'),encoding='utf-8'))
Ad=raw['A']; Bd=raw['B']
fc=json.load(open(os.path.join(OUT,'final_classify.json'),encoding='utf-8'))
# base(no ext) -> (sub,grp) for B modules (pre-cross)
submap={(r['base']):(r['sub'],r['grp']) for r in fc}
CROSS={'GridGeometry':'Rules','TightCells':'Rules','MainLoopSupportBridge':'Loop','Layer1NoisyChain':'Loop'}
bb=collections.defaultdict(list)
for r in Bd: bb[os.path.basename(r)[:-5]].append(r)   # stem -> B rels

def domainroot(d):
    return {'Error':'FateV2.Error','Loop':'FateV2.Loop','Model':'FateV2.Model','Predict':'FateV2.Predict',
            'Rules':'FateV2.Rules','Modeling':'FateV2.Modeling'}.get(d, 'FateV2.'+d)
def mapns(P, domain):
    if not P.startswith('ProperFit'): return P  # defensive
    tail=P[len('ProperFit'):]
    if tail=='' or tail=='.': return domainroot(domain)
    if tail=='.Error': return 'FateV2.Error'
    if tail.startswith('.Error.'): return 'FateV2.Error'+tail[len('.Error'):]
    if tail=='.ErrorN': return 'FateV2.ErrorN'
    if tail.startswith('.ErrorN.'): return 'FateV2.ErrorN'+tail[len('.ErrorN'):]
    if tail=='.Core': return 'FateV2.Error.Core'
    sub=tail.lstrip('.')
    root=domainroot(domain)
    dname={'Error':'Error','Loop':'Loop','Model':'Model','Predict':'Predict','Rules':'Rules','Modeling':'Modeling'}.get(domain,domain)
    if sub==dname: return root
    if sub.startswith(dname+'.'): return root+sub[len(dname):]
    return root+'.'+sub

def fullpaths(path):
    """yield full composed namespace paths where declarations occur (stack with end)."""
    txt=open(path,encoding='utf-8-sig').read()
    stack=[]; seen=set()
    for m in re.finditer(r'^\s*(namespace|end)(?:\s+([A-Za-z0-9_.]*))?\s*$',txt,re.M):
        kw,name=m.group(1),m.group(2) or ''
        if kw=='namespace':
            stack.append(name); seen.add('.'.join(stack))
        else:
            if name and stack and stack[-1]==name: stack.pop()
            elif stack: stack.pop()
    return seen

# ---- module landing ----
rows=[]
Abyrel={r:v for r,v in Ad.items()}
nsmap=collections.defaultdict(lambda:collections.defaultdict(set))  # fullns -> mapped -> set(domains)
for rel,x in sorted(Abyrel.items()):
    base=rel[:-5].split('/')[-1]
    area=x['area']
    paths=fullpaths(os.path.join(A,rel.replace('/',os.sep)))
    # pick deepest path (longest) as primary
    P=max(paths,key=len) if paths else 'ProperFit'
    if base in bb and len(bb[base])==1:
        brel=bb[base][0]; bdom=brel.split('/')[0]
        if base in CROSS: bdom=CROSS[base]
        if bdom=='Error':
            sub,grp=submap.get(base,('?',''))
            target='Error/%s/'%sub+('%s/'%grp if grp else '')
            status='覆盖'
        elif bdom in ('Loop','Model','Predict','Rules','Modeling','Core','Bridge','Export','Meta'):
            target='%s/'%bdom; status='覆盖' if bdom in ('Loop','Model','Predict','Rules') else '追加(非Error域)'
        else:
            target=bdom+'/'; status='覆盖'
        dom=bdom
    else:
        # 23 new
        sub=ADD23.get(rel,('?',))[0] if False else None
        # fallback use area
        if area in ('Bound','Boundary','Composition','Sigma','Identifiability','Estimation','Dimension'):
            sub=area; status='新增'; dom='Error'
        elif area in ('Loop',): sub='Loop'; status='新增'; dom='Loop'
        elif area=='Founding': sub='Model'; status='新增'; dom='Model'
        elif area=='Geometry': sub='Rules'; status='新增'; dom='Rules'
        else: sub='Error'; status='新增'; dom='Error'
        target='%s/'%sub
    tns=mapns(P,dom)
    nsmap[P][tns].add(dom)
    rows.append(dict(rel=rel,area=area,dom=dom,target=target,status=status,v3ns=P,ns=tns,thm=x['thm']))

c=collections.Counter(r['dom'] for r in rows)
print('113 landing domains:',dict(c))
print('status:',dict(collections.Counter(r['status'] for r in rows)))
# distinct composed namespaces
allP=set(r['v3ns'] for r in rows)
print('distinct composed v3 namespaces used by modules:',len(allP))
ambiguous=[P for P,d in nsmap.items() if len(d)>1]
print('namespaces mapping to >1 target:',len(ambiguous))
for P in ambiguous[:20]: print('   ',P,dict(nsmap[P]))
json.dump(rows,open(os.path.join(OUT,'v3base_landing.json'),'w',encoding='utf-8'),ensure_ascii=False,indent=1)
json.dump({P:{t:sorted(d) for t,d in dd.items()} for P,dd in nsmap.items()},open(os.path.join(OUT,'nsmap.json'),'w',encoding='utf-8'),ensure_ascii=False,indent=1)
