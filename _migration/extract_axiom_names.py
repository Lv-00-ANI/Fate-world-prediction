# -*- coding: utf-8 -*-
"""从 FateV2 源文件提取真实定理全名（剥离注释，避免文档代码块里的假定理）。

用法: python _migration/extract_axiom_names.py [域 ...]
输出: _migration/axiom_names_<域>.txt  （每行一个全限定名）
"""
import os, re, sys

NEW = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
V2 = os.path.join(NEW, 'FateWorld', 'FateV2')


def strip_comments(src: str) -> str:
    """剥离 -- 行注释与 /- -/ 块注释（支持嵌套），保留换行以便行号稳定。"""
    out = []
    i, n = 0, len(src)
    depth = 0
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
            if src[i] == '\n':
                out.append('\n')
            i += 1
            continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    return ''.join(out)


def extract(dom: str):
    d = os.path.join(V2, dom)
    names, seen = [], set()
    for dp, _, fs in os.walk(d):
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dp, f)
            src = strip_comments(open(p, encoding='utf-8').read())
            stack = []
            for line in src.split('\n'):
                m = re.match(r'^\s*namespace\s+(\S+)', line)
                if m:
                    stack.append(m.group(1))
                    continue
                if re.match(r'^\s*end(\s|\s*$)', line) and stack:
                    stack.pop()
                    continue
                m2 = re.match(r'^\s*(?:theorem|lemma)\s+(\S+?)[\s(:]', line)
                if not m2:
                    continue
                # 跳过 private / Protected 标记
                if re.match(r'^\s*private\s', line) or re.match(r'^\s*protected\s', line):
                    continue
                full = '.'.join(stack + [m2.group(1)])
                if full not in seen:
                    seen.add(full)
                    names.append(full)
    return names


def main():
    doms = sys.argv[1:] or ['Core', 'Classical', 'Bridge', 'Meta']
    total = 0
    for dom in doms:
        names = extract(dom)
        out = os.path.join(NEW, '_migration', f'axiom_names_{dom}.txt')
        with open(out, 'w', encoding='utf-8') as fh:
            for n in names:
                fh.write(n + '\n')
        print(f'  {dom:<12} {len(names):>5} 条  -> {os.path.basename(out)}')
        total += len(names)
    print(f'  合计 {total} 条')


if __name__ == '__main__':
    main()
