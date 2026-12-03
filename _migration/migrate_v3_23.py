# -*- coding: utf-8 -*-
"""把 v3（ProperFit）的 23 个缺失模块迁入 FateV2/Error（扁平落点，暂不建子目录）。

规则：
  1. import 行：`ProperFit.<Dir>.<Mod>` → `FateWorld.FateV2.<域>.<Mod>`
     - Dir ∈ {Boundary,Bound,Composition,Sigma,Identifiability,Dimension,Estimation} → Error
     - Dir == Basic：Mod == OptimalFit → Error；否则 → Modeling
  2. namespace / 全文引用：`ProperFit.ErrorN` → `FateV2.ErrorN`（先做，避免变成 Error.ErrorN）
     其余 `ProperFit` → `FateV2.Error`
  3. 加迁移登记头；UTF-8 无 BOM
"""
import os
import re
import io

NEW = r'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
PF = r'C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit'
DST = os.path.join(NEW, 'FateWorld', 'FateV2', 'Error')

MODULES = [
    'BandComposition', 'BandCompositionGeneral', 'BandCompositionIndexed',
    'BandMinimalHypotheses', 'BandScale', 'BandToleranceSharp',
    'BoundaryStrictBoth', 'CarrierBridge', 'ConstraintMonotone', 'Constructive',
    'Decidability', 'LipschitzTransferGap', 'LipschitzTransferSup', 'MultiClass',
    'ProfileDetermined', 'ResolutionBudget', 'ScaleTheory', 'ScaleTheoryImage',
    'SigmaFromSequence', 'SigmaNotEndpointDetermined', 'Spectrum', 'Stability',
    'UniversalBoundary',
]

ERROR_DIRS = {'Boundary', 'Bound', 'Composition', 'Sigma', 'Identifiability',
              'Dimension', 'Estimation'}


def find_src(mod):
    for dp, _, fs in os.walk(PF):
        if mod + '.lean' in fs:
            return os.path.join(dp, mod + '.lean')
    return None


def rewrite_import(line):
    m = re.match(r'^import\s+(.+)$', line)
    if not m:
        return line
    full = m.group(1).strip()
    if not full.startswith('ProperFit.'):
        return line  # Mathlib 等保持不变
    parts = full.split('.')
    if len(parts) < 3:
        # 形如 ProperFit.X（无目录层）
        return 'import FateWorld.FateV2.Error.' + parts[-1]
    _, d, *rest = parts
    mod = rest[-1]
    if d in ERROR_DIRS:
        dom = 'Error'
    elif d == 'Basic':
        dom = 'Error' if mod == 'OptimalFit' else 'Modeling'
    else:
        dom = 'Error'
    return f'import FateWorld.FateV2.{dom}.{mod}'


def main():
    os.makedirs(DST, exist_ok=True)
    report = []
    for mod in MODULES:
        src_path = find_src(mod)
        if not src_path:
            report.append((mod, 'MISSING', 0))
            continue
        raw = open(src_path, encoding='utf-8', errors='ignore').read()
        lines = raw.split('\n')
        imps = [l for l in lines if l.strip().startswith('import ')]
        rest = [l for l in lines if not l.strip().startswith('import ')]
        new_imps = [rewrite_import(l) for l in imps]

        body = '\n'.join(rest)
        # 特殊前缀先替换
        body = body.replace('ProperFit.ErrorN', 'FateV2.ErrorN')
        # 通用替换（词边界）
        body = re.sub(r'\bProperFit\b', 'FateV2.Error', body)

        v3rel = os.path.relpath(src_path, PF)
        header = (
            '/-!\n'
            '  ## 迁移登记（自 v3 `ProperFit`）\n'
            f'  - 来源：`误差-拟合过拟合界/lib/ProperFit/{v3rel.replace(os.sep, "/")}`（v3 结构化重构版）\n'
            '  - 动作：import 路径重定向；命名空间 `ProperFit.*` → `FateV2.Error.*`'
            '（`ErrorN` → `FateV2.ErrorN` 同级）；正文逐字保留\n'
            '  - 状态：待编译验证\n'
            '-/\n'
        )
        content = '\n'.join(new_imps) + ('\n\n' if new_imps else '') + header + '\n' + body.lstrip('\n')
        dst_path = os.path.join(DST, mod + '.lean')
        with io.open(dst_path, 'w', encoding='utf-8', newline='\n') as fh:
            fh.write(content)
        report.append((mod, 'OK', len(content.split('\n'))))

    for mod, st, n in report:
        print(f'  {mod:<28}{st:<8}{n:>5} 行')


if __name__ == '__main__':
    main()
