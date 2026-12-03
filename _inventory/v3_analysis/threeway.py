# -*- coding: utf-8 -*-
"""Three-way diff: Legacy(ancestor proxy) vs A(ProperFit v3) vs B(FateV2/Error).
Classifies each common declaration as: unchanged / A-changed / B-changed / both.
Run: python _inventory/v3_analysis/threeway.py
"""
import os,re,json,sys,collections
sys.stdout.reconfigure(encoding='utf-8')
A_ROOT=r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
B_ROOT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
L_ROOT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\Legacy"
OUT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\_inventory\v3_analysis"

DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|partial\s+|unsafe\s+)*(theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\u00c0-\uffff\'.]+)')
def strip_c(t):
    t=re.sub(r'/-.*?-/',lambda m:'\n'*m.group(0).count('\n'),t,flags=re.S)
    return re.sub(r'--[^\n]*','',t)
def extract(path):
    txt=strip_c(open(path,encoding='utf-8-sig').read()); lines=txt.split('\n'); out={}
    i=0;n=len(lines)
    while i<n:
        m=DECL.match(lines[i])
        if not m: i+=1;continue
        kind,name=m.group(1),m.group(2);buf=[];depth=0;j=i;ended=False
        while j<n:
            line=lines[j];start=m.end() if j==i else 0;k=start
            while k<len(line):
                ch=line[k];two=line[k:k+2]
                if ch in '([{⟨⦃': depth+=1
                elif ch in ')]}⟩⦄': depth-=1
                if depth<=0:
                    if two==':=': buf.append(line[start:k]);ended=True;break
                    if ch=='|' and (k==0 or line[k-1] in ' \t'): buf.append(line[start:k]);ended=True;break
                    if line[k:k+5]=='where' and (k+5>=len(line) or not line[k+5].isalnum()): buf.append(line[start:k]);ended=True;break
                k+=1
            if ended:break
            buf.append(line[start:]);j+=1
        out[name]=(kind,' '.join(buf));i=j+1
    return out
def norm(sig):
    s=re.sub(r'\s+',' ',sig).strip()
    s=re.sub(r'\b(?:ProperFit|FateV2|FateWorld|_root_)(?:\.(?:[A-Za-z0-9_\u00c0-\uffff\']|\.)+)+','NS',s)
    s=s.replace('⟨','(').replace('⟩',')').replace('⦃','(').replace('⦄',')')
    return re.sub(r'\s+',' ',s).strip().rstrip(',')

def walk(root):
    o=[]
    for dp,_,fs in os.walk(root):
        for fn in fs:
            if fn.endswith('.lean'): p=os.path.join(dp,fn);o.append(os.path.relpath(p,root).replace('\\','/'))
    return sorted(o)
A=walk(A_ROOT);B=walk(B_ROOT);L=walk(L_ROOT)
bb=collections.defaultdict(list); lb=collections.defaultdict(list)
for r in B: bb[os.path.basename(r)].append(r)
for r in L: lb[os.path.basename(r)].append(r)
cache={}
def get(root,r):
    k=(root,r)
    if k not in cache: cache[k]=extract(os.path.join(root,r.replace('/',os.sep)))
    return cache[k]

stats=collections.Counter(); detail=[]; noL=[]
covered=0
for ar in A:
    bms=bb.get(os.path.basename(ar),[])
    if len(bms)!=1: continue
    br=bms[0]
    lms=lb.get(os.path.basename(ar),[])
    if len(lms)!=1:
        noL.append((ar,br,len(lms))); continue
    covered+=1
    lr=lms[0]
    ad,bd,ld=get(A_ROOT,ar),get(B_ROOT,br),get(L_ROOT,lr)
    for name,(kind,sig) in ad.items():
        if kind not in ('theorem','lemma','def','abbrev'): continue
        na=norm(sig)
        # ancestor present?
        if name in ld:
            nl=norm(ld[name][1])
        else:
            nl=None
        nb=norm(bd[name][1]) if name in bd else None
        if nb is None: continue
        if nl is None:
            # ancestor lacked it -> presence is an addition somewhere
            if na==nb: cat='added-both-equal'
            else: cat='added-A&B-differ'
        elif na==nl and nb==nl: cat='unchanged'
        elif na!=nl and nb==nl: cat='A-changed'
        elif na==nl and nb!=nl: cat='B-changed'
        elif na==nb and na!=nl: cat='both-same-change'
        else: cat='both-differ'
        stats[cat]+=1
        if cat in ('A-changed','B-changed','both-differ','added-A&B-differ'):
            detail.append(dict(module=ar, name=name, cat=cat,
                A=na[:220], B=(nb or '')[:220], L=(nl or '')[:220]))

print('Matched pairs:',sum(1 for r in A if len(bb.get(os.path.basename(r),[]))==1))
print('Pairs with unique Legacy ancestor file:',covered)
print('Pairs without UniqueLegacy:',len(noL))
print('\n=== category counts over these pairs ===')
for k,v in stats.most_common(): print('%6d  %s'%(v,k))
with open(os.path.join(OUT,'threeway_detail.csv'),'w',newline='',encoding='utf-8-sig') as f:
    import csv;w=csv.DictWriter(f,fieldnames=['module','name','cat','A','B','L']);w.writeheader();w.writerows(detail)
print('\n=== A-changed (B kept ancestor) by module ===')
am=collections.Counter(d['module'] for d in detail if d['cat']=='A-changed')
for m,c in am.most_common(): print(' %3d %s'%(c,m))
print('\n=== B-changed (A kept ancestor) by module ===')
bm=collections.Counter(d['module'] for d in detail if d['cat']=='B-changed')
for m,c in bm.most_common(): print(' %3d %s'%(c,m))
print('\n=== both-differ / added-A&B-differ by module ===')
cm=collections.Counter(d['module'] for d in detail if d['cat'] in ('both-differ','added-A&B-differ'))
for m,c in cm.most_common(): print(' %3d %s'%(c,m))
