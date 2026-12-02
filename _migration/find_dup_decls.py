# -*- coding: utf-8 -*-
"""扫描 FateWorld/ 下所有模块，找出**跨模块重名声明**。

## 为什么需要它

`FateWorld.lean`（总入口）导入全部 1827 个模块时，Lean 报：

    import FateWorld.Legacy.BridgeFinal failed,
    environment already contains 'condIndepFin_to_bridge_top'
    from FateWorld.FateV2.Modeling.BridgeFinal

即**两个模块在同一个（通常是根）命名空间声明了同名常量**，
导致「整个库不能汇入一个环境」。

靠反复构建 `FateWorld` 来找，每次只能暴露一个，代价 25–40 分钟。
本脚本用**名称栈**一次算出全部重名。

## 名称栈为什么必须同时跟踪 `namespace` 与 `section`

`section` 不改变声明名（声明仍在所在命名空间内），但它会被 `end` 关闭。
若只跟踪 `namespace`，遇到「`section` … `end`」时就会把 `end` 误当成
关闭命名空间，使后续声明被算到**外层**去 —— 这正是本项目
`Core/InvalidateMixed.lean` 上出现过的错层。

因此本脚本压栈时记录**种类**，`end` 一律弹栈顶。
"""
import os
import re
import sys
import collections

NEW = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.join(NEW, 'FateWorld')

DECL_RE = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)?'
    r'(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+'
    r'([A-Za-z_][\w\'.?!]*)'
)
NS_RE = re.compile(r'^\s*namespace\s+(\S+)')
SEC_RE = re.compile(r'^\s*section(\s+(\S+))?\s*$')
END_RE = re.compile(r'^\s*end(\s+(\S+))?\s*$')


def strip_comments(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith('/-', i):
            depth = 1; i += 2; continue
        if depth > 0:
            if src.startswith('/-', i): depth += 1; i += 2; continue
            if src.startswith('-/', i): depth -= 1; i += 2; continue
            if src[i] == '\n': out.append('\n')
            i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(src[i]); i += 1
    return ''.join(out)


def scan_module(path):
    """返回 [(fullname, kind, lineno)]，fullname 已按命名空间限定。"""
    src = strip_comments(open(path, encoding='utf-8').read())
    stack = []          # [(kind, name)]
    result = []
    for lineno, line in enumerate(src.split('\n'), 1):
        m = NS_RE.match(line)
        if m:
            stack.append(('ns', m.group(1)))
            continue
        m = SEC_RE.match(line)
        if m:
            stack.append(('sec', m.group(2) or ''))
            continue
        m = END_RE.match(line)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL_RE.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            ns = [n for k, n in stack if k == 'ns']
            full = '.'.join(ns + [name])
            result.append((full, kind, lineno))
    return result


def main():
    owners = collections.defaultdict(list)
    for dp, _, fs in os.walk(ROOT):
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dp, f)
            rel = os.path.relpath(p, ROOT)
            for full, kind, lineno in scan_module(p):
                owners[full].append((rel, kind, lineno))

    dups = {k: v for k, v in owners.items() if len(v) >= 2}
    print(f'声明总数（去重前）: {sum(len(v) for v in owners.values())}')
    print(f'不同声明名: {len(owners)}')
    print(f'跨模块重名: {len(dups)}')
    print()
    if not dups:
        print('✅ 无跨模块重名')
        return 0
    for name in sorted(dups):
        occ = dups[name]
        print(f'【{name}】{len(occ)} 处')
        for rel, kind, lineno in occ:
            print(f'    {kind:<10} {rel}:{lineno}')
    return 1


if __name__ == '__main__':
    sys.exit(main())
