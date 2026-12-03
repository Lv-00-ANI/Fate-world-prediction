# -*- coding: utf-8 -*-
"""Final aggregate numbers for the report. Run: python _inventory/v3_analysis/final_stats.py"""
import os,re,json,sys,collections
sys.stdout.reconfigure(encoding='utf-8')
A_ROOT=r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
B_ROOT=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
def strip_c(t):
    t=re.sub(r'/-.*?-/',lambda m:'\n'*m.group(0).count('\n'),t,flags=re.S)
    return re.sub(r'--[^\n]*','',t)
def walk(root):
    o=[]
    for dp,_,fs in os.walk(root):
        for fn in fs:
            if fn.endswith('.lean'): p=os.path.join(dp,fn);o.append(os.path.relpath(p,root).replace('\\','/'))
    return sorted(o)
A=walk(A_ROOT); B=walk(B_ROOT)
def cnt(rel,root):
    t=strip_c(open(os.path.join(root,rel),encoding='utf-8-sig').read())
    th=len(re.findall(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*theorem\s+',t,re.M))
    le=len(re.findall(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*lemma\s+',t,re.M))
    df=len(re.findall(r'^\s*(?:private\s+|noncomputable\s+)*def\s+',t,re.M))
    lines=open(os.path.join(root,rel),encoding='utf-8-sig').read().count('\n')+1
    return th,le,df,lines
bb=collections.defaultdict(list)
for r in B: bb[os.path.basename(r)].append(r)
matched=[r for r in A if len(bb.get(os.path.basename(r),[]))==1]
unmatched=[r for r in A if len(bb.get(os.path.basename(r),[]))==0]
def agg(rels,root):
    th=le=df=ln=0
    for r in rels:
        a,b,c,d=cnt(r,root); th+=a;le+=b;df+=c;ln+=d
    return th,le,df,ln
print('A total          : files=%d  thm/lem/def/lines=%s'%(len(A),agg(A,A_ROOT)))
print('A unmatched(23)  : files=%d  thm/lem/def/lines=%s'%(len(unmatched),agg(unmatched,A_ROOT)))
print('A matched(90)    : files=%d  thm/lem/def/lines=%s'%(len(matched),agg(matched,A_ROOT)))
Berr=[r for r in B if r.startswith('Error/')]
print('B Error total    : files=%d  thm/lem/def/lines=%s'%(len(Berr),agg(Berr,B_ROOT)))
# A modules mapping into Error
toErr=[r for r in A if bb.get(os.path.basename(r)) and len(bb[os.path.basename(r)])==1 and bb[os.path.basename(r)][0].startswith('Error/')]
print('A modules mapping into Error:',len(toErr))
BonlyErr=[r for r in Berr if os.path.basename(r) not in set(os.path.basename(x) for x in A)]
print('B-only Error modules (%d):'%len(BonlyErr))
for r in sorted(BonlyErr):
    print('   ',r, cnt(r,B_ROOT))
# domain distribution of all A
dom=collections.Counter()
for r in A:
    m=bb.get(os.path.basename(r),[])
    dom[m[0].split('/')[0] if m else '(none)']+=1
print('A -> B domain:',dict(dom))
