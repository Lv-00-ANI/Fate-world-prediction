# -*- coding: utf-8 -*-
"""内容覆盖：用 v3 版本替换 FateV2/Error 的同名模块内容（不移动文件）。

适用：DOC_ONLY 类（定理名集合相同、正文归一化后无差异）——覆盖安全。
规则：
  import: `ProperFit.<Dir>.<Mod>` → `FateWorld.FateV2.<域>.<Mod>`
  namespace: `ProperFit.ErrorN` → `FateV2.ErrorN`（先），其余 `ProperFit` → `FateV2.Error`
  加「覆盖登记」头，UTF-8 无 BOM
用法: python cover_batch.py Mod1 Mod2 ...
"""
import os
import re
import io
import json
import sys

V3 = r'C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit'
FV = os.path.join(r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction', 'FateWorld', 'FateV2', 'Error')
ERROR_DIRS = {'Boundary', 'Bound', 'Composition', 'Sigma', 'Identifiability',
              'Dimension', 'Estimation'}


def find_v3(mod):
    for dp, _, fs in os.walk(V3):
        if mod + '.lean' in fs:
            return os.path.join(dp, mod + '.lean')
    return None


FV_INDEX = json.load(open(os.path.join(
    r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction', '_tmp', 'fv_index.json'),
    encoding='utf-8'))


def rewrite_import(line):
    """import 映射：优先查 FateV2 实际索引（按模块名），查不到才按 v3 目录猜。"""
    m = re.match(r'^import\s+(.+)$', line)
    if not m:
        return line
    full = m.group(1).strip()
    if not full.startswith('ProperFit.'):
        return line
    mod = full.split('.')[-1]
    # 1) 查实际索引
    hits = FV_INDEX.get(mod)
    if hits:
        rel = hits[0][:-5].replace('/', '.')
        return f'import FateWorld.FateV2.{rel}'
    # 2) 索引里没有：按原规则兜底
    parts = full.split('.')
    if len(parts) < 3:
        return 'import FateWorld.FateV2.Error.' + mod
    d = parts[1]
    if d in ERROR_DIRS:
        dom = 'Error'
    elif d == 'Basic':
        dom = 'Error' if mod == 'OptimalFit' else 'Modeling'
    elif d == 'Geometry':
        dom = 'Rules'
    else:
        dom = 'Error'
    return f'import FateWorld.FateV2.{dom}.{mod}'


def main(mods):
    for mod in mods:
        v3p = find_v3(mod)
        if not v3p:
            print(f'  {mod}: v3 源未找到')
            continue
        raw = open(v3p, encoding='utf-8', errors='ignore').read()
        lines = raw.split('\n')
        imps = [l for l in lines if l.strip().startswith('import ')]
        rest = [l for l in lines if not l.strip().startswith('import ')]
        new_imps = [rewrite_import(l) for l in imps]
        body = '\n'.join(rest)
        body = body.replace('ProperFit.ErrorN', 'FateV2.ErrorN')
        body = re.sub(r'\bProperFit\b', 'FateV2.Error', body)

        v3rel = os.path.relpath(v3p, V3).replace(os.sep, '/')
        hdr = (
            '/-!\n'
            '  ## 覆盖登记（自 v3 `ProperFit`）\n'
            f'  - 来源：`误差-拟合过拟合界/lib/ProperFit/{v3rel}`（v3 结构化重构版）\n'
            '  - 动作：**用 v3 版本覆盖本模块内容**（定理名集合相同、正文归一化后无差异，'
            '经 `_migration/classify_cover.py` 判定为 DOC_ONLY）；import 重定向、命名空间重映射\n'
            '  - 状态：待编译验证\n'
            '-/\n'
        )
        content = '\n'.join(new_imps) + ('\n\n' if new_imps else '') + hdr + '\n' + body.lstrip('\n')
        with io.open(os.path.join(FV, mod + '.lean'), 'w', encoding='utf-8', newline='\n') as fh:
            fh.write(content)
        print(f'  {mod}: 已覆盖（{len(content.splitlines())} 行）')


if __name__ == '__main__':
    main(sys.argv[1:])
