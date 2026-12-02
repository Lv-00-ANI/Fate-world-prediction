# -*- coding: utf-8 -*-
"""账实相符审计：把「定理名」与「公理测绘 CSV」连接并逐层核验。

核验项
  ① 全局公理集合必须 ⊆ {propext, Classical.choice, Quot.sound}，且不含 sorryAx
  ② Core（构造性核）的**定理**必须零公理
  ③ Classical（经典外壳）的定理只能用经典三条
  ④ Bridge（账本桥）的公理依赖逐条列出（人工对账）
  ⑤ Core 中「有公理的常量」是否全是非定理（结构体投影 / 自动引理 / 实例）
"""
import csv, collections, os, re

NEW = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
CSV_PATH = os.path.join(NEW, '_inventory', '公理测绘.csv')
V2 = os.path.join(NEW, 'FateWorld', 'FateV2')
CLASSICAL = {'propext', 'Classical.choice', 'Quot.sound'}


def load_map():
    """返回 (name -> axiom list, name -> domain)"""
    axmap, dommap = {}, {}
    for r in csv.DictReader(open(CSV_PATH, encoding='utf-8-sig')):
        name = r['常量名']
        axmap[name] = [x for x in r['公理列表'].split(';') if x]
        dommap[name] = r['模块']
    return axmap, dommap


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


def theorem_shortnames(dom):
    """该域源文件里出现的定理/引理短名集合（剥离注释）。"""
    d = os.path.join(V2, dom)
    short = set()
    if not os.path.isdir(d):
        return short
    for dp, _, fs in os.walk(d):
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            src = strip_comments(open(os.path.join(dp, f), encoding='utf-8').read())
            for line in src.split('\n'):
                m = re.match(r'^\s*(?:theorem|lemma)\s+(\S+?)[\s(:]', line)
                if m:
                    short.add(m.group(1))
    return short


def main():
    axmap, dommap = load_map()
    print(f'公理测绘 CSV：{len(axmap)} 个常量')
    print()

    # ① 全局
    allax = set()
    for v in axmap.values():
        allax |= set(v)
    print('① 全局公理集合:', sorted(allax))
    print(f'   经典三条之外: {sorted(allax - CLASSICAL) or "无 ✅"}')
    print(f'   含 sorryAx: {"是 ❌" if "sorryAx" in allax else "否 ✅"}')
    print()

    # 逐域（用 CSV 的域列，权威口径）
    per = collections.defaultdict(lambda: {'zero': 0, 'ax': 0})
    for name, axs in axmap.items():
        d = dommap[name]
        if axs:
            per[d]['ax'] += 1
        else:
            per[d]['zero'] += 1
    print(f"{'域':<12}{'零公理':>8}{'有公理':>8}{'合计':>8}")
    for d in sorted(per, key=lambda x: -(per[x]['zero'] + per[x]['ax'])):
        v = per[d]
        print(f"{d:<12}{v['zero']:>8}{v['ax']:>8}{v['zero'] + v['ax']:>8}")
    print(f"{'合计':<12}"
          f"{sum(v['zero'] for v in per.values()):>8}"
          f"{sum(v['ax'] for v in per.values()):>8}"
          f"{len(axmap):>8}")
    print()

    # ②③④ 定理级
    print(f"{'域':<12}{'源中定理名':>10}{'CSV命中':>8}{'零公理':>8}{'有公理':>8}   公理")
    detail = {}
    for dom in ['Core', 'Classical', 'Bridge', 'Meta']:
        short = theorem_shortnames(dom)
        hit = zero = 0
        withax = []
        axset = set()
        for name, axs in axmap.items():
            if dommap[name] != dom:
                continue
            if name.split('.')[-1] not in short:
                continue
            hit += 1
            if axs:
                withax.append((name, axs))
                axset |= set(axs)
            else:
                zero += 1
        detail[dom] = (hit, zero, withax)
        print(f"{dom:<12}{len(short):>10}{hit:>8}{zero:>8}{len(withax):>8}   "
              f"{', '.join(sorted(axset)) or '—'}")
    print()

    print('=== 铁律核验 ===')
    hit, zero, withax = detail['Core']
    print(f'② Core 构造性核定理：{zero}/{hit} 零公理 — '
          f'{"✅ 全部零公理" if not withax else f"❌ {len(withax)} 条有公理"}')
    for n, a in withax:
        print(f'     ⚠ {n} -> {a}')

    hit, zero, withax = detail['Classical']
    ok = all(set(a) <= CLASSICAL for _, a in withax)
    print(f'③ Classical 外壳定理：{len(withax)} 条有公理，只用经典三条: '
          f'{"✅" if ok else "❌"}')

    hit, zero, withax = detail['Bridge']
    print(f'④ Bridge 账本桥定理：{zero} 条零公理 / {len(withax)} 条有公理')
    for n, a in withax:
        print(f'     {n} -> {a}')
    print()

    # ⑤ Core 有公理常量是否全为非定理
    print('=== ⑤ Core「有公理常量」是否全为非定理 ===')
    core_short = theorem_shortnames('Core')
    core_ax = [(n, a) for n, a in axmap.items()
               if dommap[n] == 'Core' and a]
    thm = [(n, a) for n, a in core_ax if n.split('.')[-1] in core_short]
    nonthm = [(n, a) for n, a in core_ax if n.split('.')[-1] not in core_short]
    print(f'   Core 有公理常量: {len(core_ax)}')
    print(f'     其中定理: {len(thm)}  {"✅ 无" if not thm else "❌ 见下"}')
    for n, a in thm:
        print(f'       ⚠ {n} -> {a}')
    print(f'     其中非定理（编译产物）: {len(nonthm)}')
    kinds = collections.Counter()
    for n, _ in nonthm:
        last = n.split('.')[-1]
        if last.endswith('.injEq'):
            kinds['结构体 mk.injEq'] += 1
        elif last.endswith('.congr_simp'):
            kinds['congr_simp'] += 1
        elif 'Repr' in last:
            kinds['Repr 实例'] += 1
        elif '_sparseCasesOn' in last or '.match_' in last or '_flat_ctor' in last:
            kinds['方程编译器辅助'] += 1
        else:
            kinds['其他'] += 1
    for k, v in kinds.most_common():
        print(f'       {k}: {v}')
    print('   其他（前 10）：')
    for n, a in [x for x in nonthm
                 if not x[0].split('.')[-1].endswith(('.injEq', '.congr_simp'))
                 and 'Repr' not in x[0]
                 and '_sparseCasesOn' not in x[0]
                 and '.match_' not in x[0]
                 and '_flat_ctor' not in x[0]][:10]:
        print(f'       {a}  {n}')


if __name__ == '__main__':
    main()
