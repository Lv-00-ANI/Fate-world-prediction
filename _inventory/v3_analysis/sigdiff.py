# -*- coding: utf-8 -*-
"""Compare theorem/def *signatures* (statement text) between matched A/B modules.
Normalizes namespace prefixes and whitespace, then diffs. Read-only.
Run: python _inventory/v3_analysis/sigdiff.py
Outputs: sig_mismatch.csv, sig_summary.txt
"""
import os, re, json, csv, sys, collections
sys.stdout.reconfigure(encoding='utf-8')

A_ROOT = r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
B_ROOT = r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2"
OUT = r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\_inventory\v3_analysis"

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|partial\s+|unsafe\s+)*(theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\u00c0-\uffff\'.]+)')

def strip_comments(txt):
    # remove /- ... -/ (non-nested ok) and -- line comments, preserving newlines
    txt = re.sub(r'/-.*?-/', lambda m: '\n'*m.group(0).count('\n'), txt, flags=re.S)
    txt = re.sub(r'--[^\n]*', '', txt)
    return txt

def extract_decls(path):
    txt = open(path, encoding='utf-8-sig').read()
    txt = strip_comments(txt)
    lines = txt.split('\n')
    out = {}
    i = 0
    n = len(lines)
    while i < n:
        m = DECL.match(lines[i])
        if not m:
            i += 1; continue
        kind, name = m.group(1), m.group(2)
        # collect signature text until top-level ':=' or 'where' or (for def) '|'
        buf = []
        depth = 0
        j = i
        ended = False
        while j < n:
            seg = lines[j] if j > i else lines[j][m.end()-0:] if False else lines[j]
            # start from char after decl keyword on first line
            start = m.end() if j == i else 0
            k = start
            line = lines[j]
            stop = len(line)
            while k < len(line):
                ch = line[k]
                two = line[k:k+2]
                if ch in '([{⟨⦃':
                    depth += 1
                elif ch in ')]}⟩⦄':
                    depth -= 1
                if depth <= 0:
                    if two == ':=':
                        buf.append(line[start:k]); ended = True; break
                    if ch == '|' and (k == 0 or line[k-1] in ' \t'):
                        buf.append(line[start:k]); ended = True; break
                    if line[k:k+5] == 'where' and (k+5 >= len(line) or not line[k+5].isalnum()):
                        buf.append(line[start:k]); ended = True; break
                k += 1
            if ended: break
            buf.append(line[start:])
            j += 1
        sig = ' '.join(buf)
        out[name] = (kind, sig)
        i = j + 1
    return out

def norm(sig):
    s = re.sub(r'\s+', ' ', sig).strip()
    # unify namespace prefixes
    s = re.sub(r'\b(?:ProperFit|FateV2|FateWorld|_root_)(?:\.(?:[A-Za-z0-9_\u00c0-\uffff\']|\.)+)+', 'NS', s)
    s = s.replace('⟨', '(').replace('⟩', ')').replace('⦃','(').replace('⦄',')')
    s = re.sub(r'\s+', ' ', s).strip().rstrip(',')
    return s

def walk(root):
    out = []
    for dp, _, fs in os.walk(root):
        for fn in fs:
            if fn.endswith('.lean'):
                p = os.path.join(dp, fn); rel = os.path.relpath(p, root).replace('\\','/'); out.append((rel,p))
    return out

A = {rel: extract_decls(p) for rel,p in walk(A_ROOT)}
B = {rel: extract_decls(p) for rel,p in walk(B_ROOT)}
bb = collections.defaultdict(list)
for r in B: bb[os.path.basename(r)].append(r)

rows=[]; pairs=0; common=0; mismatch=0
per_module=collections.Counter()
for ar, adecls in sorted(A.items()):
    ms = bb.get(os.path.basename(ar), [])
    if len(ms) != 1: continue
    br = ms[0]; pairs += 1
    bdecls = B[br]
    for name,(kind,sig) in adecls.items():
        if kind not in ('theorem','lemma','def','abbrev'): continue
        if name not in bdecls: continue
        common += 1
        na, nb = norm(sig), norm(bdecls[name][1])
        if kind != bdecls[name][0]:
            # kind change is a diff too
            pass
        if na != nb:
            mismatch += 1; per_module[ar]+=1
            rows.append(dict(A_rel=ar, B_rel=br, name=name, kind=kind,
                             A_sig=na[:400], B_sig=nb[:400]))

with open(os.path.join(OUT,'sig_mismatch.csv'),'w',newline='',encoding='utf-8-sig') as f:
    w=csv.DictWriter(f,fieldnames=['A_rel','B_rel','name','kind','A_sig','B_sig']); w.writeheader(); w.writerows(rows)

print('matched pairs:',pairs,'common decl names:',common,'signature-mismatches:',mismatch)
print('mismatch rate: %.2f%%'%(100.0*mismatch/common if common else 0))
print('\n=== modules by mismatch count ===')
for m,c in per_module.most_common():
    print('%4d  %s'%(c,m))
