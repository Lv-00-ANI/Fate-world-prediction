import csv, os
ROOT = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
rows = list(csv.DictReader(open(os.path.join(ROOT, '_inventory', '引用图.csv'), encoding='utf-8-sig')))
targets = ['Loop.T1Verify', 'Modeling.KernelQuotientExtra']
for r in rows:
    if r['模块'] in targets:
        print(f"  {r['模块']:<38} {r['状态']:<6} 被import{r['被import']:>3} 被真消费{r['被真消费']:>3}")
# 按域统计
from collections import Counter, defaultdict
doms = defaultdict(Counter)
for r in rows:
    doms[r['域']][r['状态']] += 1
print('\n按域:')
for d in sorted(doms, key=lambda x: -sum(doms[x].values())):
    c = doms[d]; tot = sum(c.values())
    print(f'  {d:<12} 共{tot:>3}  真{c["真消费"]:>3}  假{c["假接线"]:>3}  孤{c["孤立"]:>3}')