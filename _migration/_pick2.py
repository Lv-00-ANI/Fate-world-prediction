import csv, os, re
ROOT = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
V2 = os.path.join(ROOT, 'FateWorld', 'FateV2')
rows = list(csv.DictReader(open(os.path.join(ROOT, '_inventory', '引用图.csv'), encoding='utf-8-sig')))
fake = [r['模块'] for r in rows if r['状态'] == '假接线']


def analyse(rel):
    dom, name = rel.split('.', 1)
    p = os.path.join(V2, dom, name.replace('.', os.sep) + '.lean')
    if not os.path.exists(p):
        return None
    src = open(p, encoding='utf-8').read()
    # 剥离注释
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src.startswith('/-', i):
            depth = 1; i += 2; continue
        if depth > 0:
            if src.startswith('/-', i): depth += 1; i += 2; continue
            if src.startswith('-/', i): depth -= 1; i += 2; continue
            i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        out.append(src[i]); i += 1
    code = ''.join(out)
    thms = re.findall(r'(?m)^theorem\s+([A-Za-z_][\w\']*)', code)
    stub = len(re.findall(r'\bStub\d*\b|\bstub\b', code))
    return len(thms), stub


cands = []
for rel in fake:
    if '.' not in rel:
        continue
    r = analyse(rel)
    if r is None:
        continue
    nt, stub = r
    cands.append((nt, stub, rel))
cands.sort(key=lambda x: (-x[0], x[1]))
print(f'假接线 {len(cands)} 个，按真实定理数排序（前 20）:')
print(f'  {"模块":<44} {"定理":>4} {"stub":>5}')
for nt, stub, rel in cands[:20]:
    print(f'  {rel:<44} {nt:>4} {stub:>5}')
print()
print('有实质内容（stub=0 且定理数>=4）的候选:')
for nt, stub, rel in cands:
    if stub == 0 and nt >= 4:
        print(f'  {rel:<44} 定理{nt:>3}')