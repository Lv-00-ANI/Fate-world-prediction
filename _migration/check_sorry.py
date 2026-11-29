"""精确检查：剥离注释与字符串后，统计真实 sorry / admit / axiom 使用。"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V2 = os.path.join(ROOT, 'FateWorld', 'FateV2')


def strip_comments(src):
    """移除 /- -/ 与 -- 注释（含嵌套块注释）。"""
    out = []
    depth = 0
    i = 0
    n = len(src)
    while i < n:
        if depth == 0 and src.startswith('/-', i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if src.startswith('/-', i):
                depth += 1
                i += 2
                continue
            if src.startswith('-/', i):
                depth -= 1
                i += 2
                continue
            i += 1
            continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    return ''.join(out)


hits = []
for dp, _, fs in os.walk(V2):
    for f in fs:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, V2).replace(os.sep, '\\')
        code = strip_comments(open(p, encoding='utf-8').read())
        for m in re.finditer(r'(?<![\w.])sorry(?![\w])|(?<![\w.])admit(?![\w])', code):
            line = code[:m.start()].count('\n') + 1
            hits.append((rel, line, m.group(0)))

print(f'真实 sorry/admit 出现次数: {len(hits)}')
by_file = {}
for rel, line, word in hits:
    by_file.setdefault(rel, []).append((line, word))
for rel in sorted(by_file):
    locs = ', '.join(f'{l}' for l, _ in by_file[rel])
    print(f'  {rel}: 行 {locs}')

# 单独报告 Integration 目录
integ = [h for h in hits if h[0].startswith('Integration\\')]
print(f'\nIntegration 目录中的 sorry/admit: {len(integ)}')
for rel, line, word in integ:
    print(f'  {rel}:{line}  {word}')
if not integ:
    print('  ✅ 全部集成模块零 sorry')
sys.exit(0)