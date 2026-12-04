# -*- coding: utf-8 -*-
"""分类 86 个「覆盖」模块：v3 版本 vs FateV2 现有版本。
输出三类：
  SAME_THMS  —— 定理名集合完全相同（覆盖安全，只需改 import/namespace）
  DOC_ONLY   —— 定理名相同且正文归一化后无差异（最安全）
  DIFF       —— 定理名集合不同，或正文有实质差异（需裁决）
"""
import os
import re
import json

V3 = r'C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit'
FV = os.path.join(r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction', 'FateWorld', 'FateV2', 'Error')
OUT = os.path.join(r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction', '_tmp', 'cover_class.json')


def strip_comments(s):
    out = []
    i, n, d = 0, len(s), 0
    while i < n:
        if d == 0 and s.startswith('/-', i):
            d = 1; i += 2; continue
        if d > 0:
            if s.startswith('/-', i):
                d += 1; i += 2; continue
            if s.startswith('-/', i):
                d -= 1; i += 2; continue
            if s[i] == '\n':
                out.append('\n')
            i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(s[i]); i += 1
    return ''.join(out)


def norm_body(src):
    """去注释、去 import、去 namespace 行、统一前缀，返回非空行列表"""
    code = strip_comments(src)
    s = code.replace('ProperFit.ErrorN', 'P.ErrorN')
    s = re.sub(r'\bProperFit\b', 'P', s)
    s = s.replace('FateV2.ErrorN', 'P.ErrorN')
    s = re.sub(r'\bFateV2\b', 'P', s)
    lines = []
    for ln in s.split('\n'):
        t = ln.strip()
        if not t:
            continue
        if t.startswith('import '):
            continue
        if t.startswith('namespace ') or t.startswith('end ') or t == 'end':
            continue
        if t.startswith('open '):
            continue
        lines.append(re.sub(r'\s+', ' ', t))
    return lines


def thm_names(src):
    code = strip_comments(src)
    return sorted(re.findall(r'(?m)^(?:theorem|lemma)\s+(\S+?)[\s(:]', code))


def find_v3(mod):
    for dp, _, fs in os.walk(V3):
        if mod + '.lean' in fs:
            return os.path.join(dp, mod + '.lean')
    return None


def main():
    fv_files = sorted(f[:-5] for f in os.listdir(FV) if f.endswith('.lean'))
    rows = []
    for mod in fv_files:
        v3p = find_v3(mod)
        if not v3p:
            continue
        a = open(v3p, encoding='utf-8', errors='ignore').read()
        b = open(os.path.join(FV, mod + '.lean'), encoding='utf-8', errors='ignore').read()
        ta, tb = thm_names(a), thm_names(b)
        na, nb = norm_body(a), norm_body(b)
        if ta == tb and na == nb:
            kind = 'DOC_ONLY'
        elif ta == tb:
            kind = 'SAME_THMS_DIFF_BODY'
        else:
            kind = 'DIFF_THMS'
        rows.append({
            'mod': mod,
            'v3_path': os.path.relpath(v3p, V3).replace(os.sep, '/'),
            'kind': kind,
            'v3_thm_n': len(ta),
            'fv_thm_n': len(tb),
            'only_v3': sorted(set(ta) - set(tb)),
            'only_fv': sorted(set(tb) - set(ta)),
            'body_diff_lines': len([1 for x, y in zip(na, nb) if x != y]) + abs(len(na) - len(nb)),
        })
    json.dump(rows, open(OUT, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)

    from collections import Counter
    c = Counter(r['kind'] for r in rows)
    print(f'可比对模块: {len(rows)}')
    for k, v in c.most_common():
        print(f'  {k:<22}{v:>4}')
    print()
    for k in ('DIFF_THMS', 'SAME_THMS_DIFF_BODY'):
        sub = [r for r in rows if r['kind'] == k]
        if not sub:
            continue
        print(f'=== {k}（{len(sub)}）===')
        for r in sub:
            ov, of = r['only_v3'][:3], r['only_fv'][:3]
            print(f"  {r['mod']:<32} v3={r['v3_thm_n']:<4} fv={r['fv_thm_n']:<4} 仅v3={ov} 仅fv={of}")


if __name__ == '__main__':
    main()
