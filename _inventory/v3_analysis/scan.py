# -*- coding: utf-8 -*-
"""
Structural scanner for the ProperFit (A / v3 source) vs FateV2 (B / target) comparison.
Read-only. Emits CSV + JSON under _inventory/v3_analysis/.
Reproduce:  python _inventory/v3_analysis/scan.py
"""
import os, re, json, csv, sys, io

sys.stdout.reconfigure(encoding='utf-8')

A_ROOT = r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
B_ROOT = r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
OUT = r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\_inventory\v3_analysis"

RE_IMPORT   = re.compile(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$')
RE_NS       = re.compile(r'^\s*namespace\s+([A-Za-z0-9_.]+)\s*$')
RE_DECL     = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|partial\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\s+([A-Za-z0-9_\u00c0-\uffff\'.]+)')
RE_THM      = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+([A-Za-z0-9_\u00c0-\uffff\'.]+)')
# vacuity / weakening markers
RE_TRUE_HOLE= re.compile(r':\s*True\s*:?=|=\s*True\b|\u2227\s*True\b|True\s*\u2192|\u2192\s*True\b')

def scan_file(path):
    with open(path,'r',encoding='utf-8-sig') as f:
        txt=f.read()
    lines=txt.split('\n')
    imports=[]; nss=[]; thms=[]; decls=[]
    thm=0; lem=0; dfn=0; other=0
    true_hole=0
    sorry=len(re.findall(r'\bsorry\b',txt))
    admit=len(re.findall(r'\badmit\b',txt))
    axiom_decl=len(re.findall(r'^\s*axiom\s+',txt,re.M))
    for ln in lines:
        m=RE_IMPORT.match(ln)
        if m: imports.append(m.group(1))
        m=RE_NS.match(ln)
        if m: nss.append(m.group(1))
        if RE_TRUE_HOLE.search(ln): true_hole+=1
        m=RE_DECL.match(ln)
        if m:
            kind,name=m.group(1),m.group(2)
            decls.append((kind,name))
            if kind=='theorem': thm+=1; thms.append(name)
            elif kind=='lemma': lem+=1; thms.append(name)
            elif kind=='def': dfn+=1
            else: other+=1
    return dict(lines=len(lines), bytes=os.path.getsize(path), imports=imports,
                namespaces=nss, thm=thm, lem=lem, defn=dfn, other=other,
                thms=thms, decls=decls, true_hole=true_hole, sorry=sorry,
                admit=admit, axiom_decl=axiom_decl)

def walk(root):
    out=[]
    for dp,_,fs in os.walk(root):
        for fn in fs:
            if fn.endswith('.lean'):
                p=os.path.join(dp,fn)
                rel=os.path.relpath(p,root).replace('\\','/')
                out.append((rel,p))
    return sorted(out)

def area_of(rel):
    return rel.split('/')[0] if '/' in rel else '(root)'

A={}; B={}
for rel,p in walk(A_ROOT):
    d=scan_file(p); d['rel']=rel; d['area']=area_of(rel); d['basename']=rel.split('/')[-1]
    A[rel]=d
for rel,p in walk(B_ROOT):
    d=scan_file(p); d['rel']=rel; d['area']=area_of(rel); d['basename']=rel.split('/')[-1]
    B[rel]=d

# basename index over whole FateV2
b_by_base={}
for rel,d in B.items(): b_by_base.setdefault(d['basename'],[]).append(rel)

rows=[]
for rel,d in A.items():
    matches=b_by_base.get(d['basename'],[])
    rows.append(dict(
        A_rel=rel, A_area=d['area'], basename=d['basename'], A_lines=d['lines'],
        A_thm=d['thm'], A_lem=d['lem'], A_def=d['defn'],
        B_matches=';'.join(matches),
        B_lines=';'.join(str(B[m]['lines']) for m in matches),
        B_thm=';'.join(str(B[m]['thm']) for m in matches),
        B_lem=';'.join(str(B[m]['lem']) for m in matches),
        B_def=';'.join(str(B[m]['defn']) for m in matches),
        n_B=len(matches),
        A_ns=';'.join(d['namespaces']) or '(none)',
        B_ns=';'.join(B[m]['namespaces'][0] for m in matches if B[m]['namespaces']) if matches else '',
        A_true_hole=d['true_hole'], B_true_hole=';'.join(str(B[m]['true_hole']) for m in matches),
        A_sorry=d['sorry'], B_sorry=';'.join(str(B[m]['sorry']) for m in matches),
    ))

with open(os.path.join(OUT,'module_compare.csv'),'w',newline='',encoding='utf-8-sig') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

# theorem-name level diff for matched Unique pairs
thm_diff=[]
for rel,d in A.items():
    ms=b_by_base.get(d['basename'],[])
    if len(ms)==1:
        b=B[ms[0]]
        aset=set(d['thms']); bset=set(b['thms'])
        thm_diff.append(dict(A_rel=rel, B_rel=ms[0], A_thms=len(aset), B_thms=len(bset),
            only_A=len(aset-bset), only_B=len(bset-aset), common=len(aset&bset),
            only_A_names=';'.join(sorted(aset-bset)),
            only_B_names=';'.join(sorted(bset-aset))))
with open(os.path.join(OUT,'thm_diff.csv'),'w',newline='',encoding='utf-8-sig') as f:
    w=csv.DictWriter(f,fieldnames=list(thm_diff[0].keys())); w.writeheader(); w.writerows(thm_diff)

# raw decl dump
json.dump({'A':{k:{kk:vv for kk,vv in v.items()} for k,v in A.items()},
           'B':{k:{kk:vv for kk,vv in v.items()} for k,v in B.items()}},
          open(os.path.join(OUT,'raw_decls.json'),'w',encoding='utf-8'), ensure_ascii=False)

# summary
tot=lambda D,f: sum(D[r][f] for r in D)
print("A modules:",len(A)," A lines:",tot(A,'lines')," A thm:",tot(A,'thm')," A lem:",tot(A,'lem')," A def:",tot(A,'defn'))
print("B(Error-wide scan root=FateV2) modules:",len(B)," lines:",tot(B,'lines')," thm:",tot(B,'thm')," lem:",tot(B,'lem')," def:",tot(B,'defn'))
matchedA=[r for r in rows if r['n_B']>=1]
print("A modules with basename match in FateV2:",len(matchedA)," unmatched:",len(rows)-len(matchedA))
print("A modules with multiple B matches:",[r['A_rel'] for r in rows if r['n_B']>1])
print("A total sorry:",tot(A,'sorry')," A axiom decls:",tot(A,'axiom_decl')," A True-hole lines:",tot(A,'true_hole'))
print("unmatched list:", [r['A_rel'] for r in rows if r['n_B']==0])
