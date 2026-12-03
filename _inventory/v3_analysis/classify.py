# -*- coding: utf-8 -*-
"""Classify the 115 FateV2/Error modules into v3's subdirectory scheme.
Emits table + per-dir counts. Run: python _inventory/v3_analysis/classify.py
"""
import os,re,json,sys,collections
sys.stdout.reconfigure(encoding='utf-8')
B=r"C:\Users\xingg\Desktop\命运计划\Fate-world-prediction\FateWorld\FateV2\Error"
A=r"C:\Users\xingg\Desktop\误差-拟合过拟合界\lib\ProperFit"
def title_ns(p):
    t=open(p,encoding='utf-8-sig').read()
    ns=re.findall(r'^\s*namespace\s+([A-Za-z0-9_.]+)',t,re.M)
    m=re.search(r'#\s*([^\n]{2,70})',t)
    th=len(re.findall(r'^\s*(?:(?:private|protected|noncomputable)\s+)*theorem\s',t,re.M))
    return (ns[0] if ns else '(none)'), (m.group(1).strip() if m else ''), th

# ---- classification rules: basename -> (subdir, subgroup, rationale) ----
def classify(b):
    # Basic
    if b in ('OptimalFit',): return ('Basic','','判据最简/拟合最优，对应 v3 Basic/OptimalFit')
    # Boundary: boundary points, existence/uniqueness, verdict spectrum, lower bounds on boundary
    if b in ('FitBoundary','FitBoundaryN','FitBoundaryLowerBound','FitBoundaryLowerBoundConsumer',
             'InfoCompleteness','Decomposition','VerdictFull','VerdictGeneral','VerdictTheory',
             'VerdictUniversal','UnattainedInfeasible','AudUnivLayer2','AudUnivLayer2b',
             'H3LowerBound','H5AdjudicationK','BlockLayerLowerBound','AdjudicationKUnified'):
        return ('Boundary','','边界点/存在唯一性/裁决层谱/边界下界，对应 v3 Boundary/')
    # Composition: profile/criterion/end-to-end composition
    if b in ('AcceptsGeneral','AttrAcceptable','EndToEndError','ErrBandLink','ErrBandLinkConsumer',
             'ErrDefinitions','ErrProfile','ErrProfileFromData','ErrProfileN','ErrorBand',
             'ErrorCriterion','ErrorCriterionImpliesBound','ErrorCriterionUnified','ErrorQuadruple'):
        return ('Composition','','误差剖面/判据/端到端组合，对应 v3 Composition/')
    # Sigma: sigma sources
    if b in ('AICDataPath','EtaMaxFromData','SigmaEstimation','SigmaFromAIC','SigmaFromDomain',
             'SigmaFromInfoGain','SigmaGammaFromData','SigmaLandscape','SigmaProvider','SigmaToVerdict',
             'SigmaUnified','R44SigmaAssembly'):
        return ('Sigma','','σ 的各类来源与收口，对应 v3 Sigma/')
    # Identifiability
    if b in ('Dimensions','ErrorDimUnified','SigmaDataDependence','SigmaFeasible','NoiseIdentifiability','CfNecessity'):
        return ('Identifiability','','可辨识性/维度/反事实必要性，对应 v3 Identifiability/')
    # Estimation
    if b in ('GaussMarkovScalar','GaussMarkovScalarSymm','GaussMarkovVector','ObsEstimationStrongG4Link',
             'ObsEstimationWeakConsumer','ObsErrorRandom','ObsEstSharp','FinCondIndepSymm','EstimateErrorBound'):
        return ('Estimation','','Gauss-Markov/观测估计，对应 v3 Estimation/')
    # Geometry
    if b in ('GridGeometry','TightCells'): return ('Geometry','','网格几何/紧单元，对应 v3 Geometry/')
    # Dimension
    if b in ('ErrorGraph','ErrorMagnitude'): return ('Dimension','','误差图/量级维度，对应 v3 Dimension/')
    # Loop
    if b in ('LoopBound','LoopBoundReal','Layer1NoisyChain','MainLoopSupportBridge','ContinuousEvalQ'):
        return ('Loop','','闭环/主循环支撑/噪声链，对应 v3 Loop/')
    # Bound families
    if b.startswith('ErrorBoundE'): return ('Bound','E','误差界 E 系列（族内细分 Bound/E/）')
    if b.startswith('FirstLayer'): return ('Bound','FirstLayer','第一层误差界（族内细分 Bound/FirstLayer/）')
    if b.startswith('ChainErrorBudget') or b=='ChainBudgetBound':
        return ('Bound','Chain','链式误差预算（族内细分 Bound/Chain/）')
    if b in ('ErrorBound','ErrorBoundChain','ErrorBoundChainConsumer','LipschitzFromFinite',
             'LipschitzTransfer','Loss','MonoConvReal','OptimalityGapTheory','OptimalityPattern',
             'OptimalityThirdInstance','Resolution','ScoreBound','ScoreK','SteadyErrEstimate',
             'SupportBound','BridgeNW','PipelineLipschitz','ShellEscrow'):
        return ('Bound','','上界/评分/Lipschitz/支撑界，对应 v3 Bound/')
    return ('UNCLASSIFIED','','')

rows=[]
for fn in sorted(os.listdir(B)):
    if not fn.endswith('.lean'): continue
    b=fn[:-5]; ns,ti,th=title_ns(os.path.join(B,fn))
    sub,grp,why=classify(b)
    rows.append(dict(file=fn, base=b, sub=sub, grp=grp, ns=ns, th=th, title=ti[:44], why=why))

# diagnostics
c=collections.Counter(r['sub'] for r in rows)
print('total:',len(rows))
for k,v in c.most_common(): print('  %-14s %d'%(k,v))
unc=[r['base'] for r in rows if r['sub']=='UNCLASSIFIED']
print('UNCLASSIFIED:',unc)
th_by=collections.Counter()
for r in rows: th_by[r['sub']]+=r['th']
print('thm by subdir:',dict(th_by),' total thm=',sum(r['th'] for r in rows))
json.dump(rows,open(r'_inventory/v3_analysis/classify.json','w',encoding='utf-8'),ensure_ascii=False,indent=1)
