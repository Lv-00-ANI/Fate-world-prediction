import csv, os, re
ROOT = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
V2 = os.path.join(ROOT, 'FateWorld', 'FateV2')
rows = list(csv.DictReader(open(os.path.join(ROOT, '_inventory', '引用图.csv'), encoding='utf-8-sig')))
fake = {r['模块']: int(r['被import']) for r in rows if r['状态'] == '假接线'}


def real_theorems(rel):
    """统计真实顶层定理数（排除 /-! ... -/ 内的代码围栏）"""
    dom, name = rel.split('.', 1)
    p = os.path.join(V2, dom, name.replace('.', os.sep) + '.lean')
    if not os.path.exists(p):
        return 0
    n = 0
    depth = 0
    for line in open(p, encoding='utf-8'):
        if depth == 0 and re.match(r'^theorem\s+\w+', line):
            n += 1
        depth += line.count('/-') - line.count('-/')
        if depth < 0:
            depth = 0
    return n


cands = []
for rel, imp in fake.items():
    if '.' not in rel:
        continue
    t = real_theorems(rel)
    if t >= 3:
        cands.append((imp, t, rel))
cands.sort(key=lambda x: (-x[0], -x[1]))
print('假接线中「被 import 多 且 真实定理 >= 3」的候选:')
for imp, t, rel in cands[:15]:
    print(f'  {rel:<46} 被import{imp:>3}  真实定理{t:>3}')