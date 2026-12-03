# -*- coding: utf-8 -*-
"""Quantify rewrite scope + collision risk.
Run: python _inventory/v3_analysis/scope.py
"""
import os, re, json, sys, collections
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
            if fn.endswith('.lean'):
                p=os.path.join(dp,fn);o.append((os.path.relpath(p,root).replace('\\','/'),p))
    return o

A={r:p for r,p in walk(A_ROOT)}
B={r:p for r,p in walk(B_ROOT)}
bb=collections.defaultdict(list)
for r in B: bb[os.path.basename(r)].append(r)
miss=[r for r in A if not bb.get(os.path.basename(r))]

def stats(paths):
    nimp=ntok=0
    for p in paths:
        t=strip_c(open(p,encoding='utf-8-sig').read())
        nimp+=len(re.findall(r'^\s*import\s+',t,re.M))
        ntok+=len(re.findall(r'\bProperFit\b',t))
    return nimp,ntok

# A-23 rewrite scope
imp,tok=stats([A[r] for r in miss])
print('=== 23 unmatched modules rewrite scope ===')
print('total import lines:',imp,'   `ProperFit` identifier occurrences (comment-stripped):',tok)
mp=[len(re.findall(r'^\s*import\s+',strip_c(open(A[r],encoding='utf-8-sig').read()),re.M)) for r in miss]
print('per-module imports: min=%d max=%d avg=%.1f  modules-with-Mathlib-import=%d'%(min(mp),max(mp),sum(mp)/len(mp),sum(1 for r in miss if 'Mathlib' in open(A[r],encoding='utf-8-sig').read())))

# matched 90 rewrite scope (for scheme B)
matched=[r for r in A if bb.get(os.path.basename(r)) and len(bb[os.path.basename(r)])==1]
imp2,tok2=stats([A[r] for r in matched])
print('\n=== 90 matched modules rewrite scope (whole-replace) ===')
print('total import lines:',imp2,'   ProperFit token occurrences:',tok2)

# whole-A totals
impa,toka=stats([A[r] for r in A])
print('\n=== all 113 modules (whole replace incl 23) ===')
print('imports:',impa,' ProperFit tokens:',toka)

# collision risk: A-23 short theorem names vs ALL B theorem short names
def thm_names(p):
    t=strip_c(open(p,encoding='utf-8-sig').read())
    return set(re.findall(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_\u00c0-\uffff\'.]+)',t,re.M))
a23=collections.defaultdict(set)
for r in miss: a23[r]=thm_names(A[r])
Ball=collections.defaultdict(list)
for r in B:
    for nm in thm_names(B[r]): Ball[nm].append(r)
print('\n=== collision: A-23 theorem short-names that ALSO appear in some B module ===')
coll=0
for r in miss:
    hit={nm:Ball[nm] for nm in a23[r] if nm in Ball}
    if hit:
        coll+=len(hit)
        print(' %-40s %d collisions e.g. %s'%(r,len(hit),list(hit.items())[:3]))
print('total colliding short-names:',coll)

# vacuity scan comment-stripped across all A and all B Error
def vac(p):
    t=strip_c(open(p,encoding='utf-8-sig').read())
    return (len(re.findall(r'^\s*(?:theorem|lemma)\s+[^\n]*:\s*True\s*:=',t,re.M)),
            len(re.findall(r'\bsorry\b',t)), len(re.findall(r'^\s*axiom\s+',t,re.M)))
av=[(r,)+vac(A[r]) for r in A]
bv=[(r,)+vac(B[r]) for r in B if r.startswith('Error/')]
print('\n=== comment-stripped True-hole / sorry / axiom ===')
print('A total True-hole thms:',sum(x[1] for x in av),' sorry:',sum(x[2] for x in av),' axiom decls:',sum(x[3] for x in av))
for x in av:
    if x[1] or x[2] or x[3]: print('   A',x)
print('B(Error) total True-hole thms:',sum(x[1] for x in bv),' sorry:',sum(x[2] for x in bv),' axiom decls:',sum(x[3] for x in bv))
for x in bv:
    if x[1] or x[2] or x[3]: print('   B',x)
