import re, sys, os
ROOT = os.path.expanduser('~/ext-src/dlqg1')
PFX = 'DirectedDistances.'
imp_re = re.compile(r'^\s*(public\s+|meta\s+)*import(\s+all)?\s+([A-Za-z0-9_.]+)')
def path(m): return os.path.join(ROOT, m.replace('.', '/') + '.lean')
cache = {}
def imports(m):
    if m in cache: return cache[m]
    res = []
    p = path(m)
    if os.path.exists(p):
        in_comment = 0
        with open(p, encoding='utf-8') as f:
            for line in f:
                if line.startswith('/-') and '-/' not in line: in_comment = 1
                if in_comment:
                    if '-/' in line: in_comment = 0
                    continue
                mm = imp_re.match(line)
                if mm:
                    mod = mm.group(3)
                    res.append((mod, 'public' in line.split('import')[0]))
                elif line.strip() and not line.startswith('--') and not line.startswith('/-') and not line.startswith('module') and not line.startswith('prelude'):
                    # imports are only at file head
                    if not line.startswith('import') and not line.startswith('public import'):
                        break
    cache[m] = res
    return res
def closure(mods, public_only=False):
    seen, stack = set(), list(mods)
    while stack:
        m = stack.pop()
        if m in seen or not (m.startswith(PFX) or m == 'DirectedDistances'): continue
        if not os.path.exists(path(m)):
            print('MISSING', m, file=sys.stderr); continue
        seen.add(m)
        for (d, pub) in imports(m):
            if public_only and not pub: continue
            stack.append(d)
    return seen
def lines(s):
    n = 0
    for m in s:
        with open(path(m), encoding='utf-8') as f: n += sum(1 for _ in f)
    return n
def mathlib_count(s):
    ex = set()
    for m in s:
        for d, _ in imports(m):
            if not d.startswith(PFX): ex.add(d)
    return len(ex)
CANDS = {
 'P1 stable-tightness gt1 (ScaledWindowModulusGtOne)': ['DirectedDistances.Probability.ScaledWindowModulusGtOne'],
 'P1b stable-tightness lt1 (ScaledWindowSeparatedCuts)': ['DirectedDistances.Probability.ScaledWindowSeparatedCuts'],
 'P2 skew-stable fdd (SkewedStableProcessFdd)': ['DirectedDistances.Probability.SkewedStableProcessFdd'],
 'P3 J1 window tight+fdd (SkorokhodJ1WindowConvergence)': ['DirectedDistances.Probability.SkorokhodJ1WindowConvergence'],
 'P4 local J1 law criterion (SkorokhodJ1LocalLawCriterionFinal)': ['DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal'],
 'P5 whole-line glue law (WholeLineGlueLaw)': ['DirectedDistances.Probability.WholeLineGlueLaw'],
 'P6 power tail bounds (PowerTailBounds)': ['DirectedDistances.Probability.PowerTailBounds'],
 'P7 heavy-tail maximal (HeavyTailMaximal)': ['DirectedDistances.Probability.HeavyTailMaximal'],
 'T1 Tauberian above-one Paper (Paper.AppendixA.TauberianAboveOne)': ['DirectedDistances.Paper.AppendixA.TauberianAboveOne'],
 'T2 Tauberian Section6 (Paper.Section6.Tauberian)': ['DirectedDistances.Paper.Section6.Tauberian'],
 'T3 Real Tauberian above-one (Paper.AppendixA.RealTauberianAboveOne)': ['DirectedDistances.Paper.AppendixA.RealTauberianAboveOne'],
 'T4 Real Tauberian below-one (Paper.AppendixA.RealTauberianBelowOne)': ['DirectedDistances.Paper.AppendixA.RealTauberianBelowOne'],
 'M1 quiver sdp (DirectedPath.Distance)': ['DirectedDistances.DirectedPath.Distance'],
 'M2 quiver ldp (DirectedPath.LongestDistance)': ['DirectedDistances.DirectedPath.LongestDistance'],
 'M3 DirectedPath.Extremal+Bounded': ['DirectedDistances.DirectedPath.Bounded','DirectedDistances.DirectedPath.Separator'],
 'M4 CombinatorialMap': ['DirectedDistances.PlanarMap.CombinatorialMap'],
 'M5 GeneralPlaneMap (drawing, directed)': ['DirectedDistances.PlanarMap.GeneralPlaneMap'],
 'M6 GeneralEndpointGeodesic': ['DirectedDistances.PlanarMap.GeneralEndpointGeodesic'],
 'M7 D39 local topology V2 provider': ['DirectedDistances.PaperProofs.SourceResults.D39GeometricSourceProviderV2'],
 'M8 RootedLocallyFiniteMap': ['DirectedDistances.PlanarMap.RootedLocallyFiniteMap'],
 'R1 IID code strong Markov (RandomWalk.IIDCodeStrongMarkov)': ['DirectedDistances.RandomWalk.IIDCodeStrongMarkov'],
 'R2 FrontierIndependence': ['DirectedDistances.Probability.FrontierIndependence'],
 'R3 CutIndependence': ['DirectedDistances.Probability.CutIndependence'],
 'R4 IIDHewittSavage': ['DirectedDistances.Probability.IIDHewittSavage'],
 'R5 FiniteAlphabetHoeffding': ['DirectedDistances.Probability.FiniteAlphabetHoeffding'],
 'R6 BackwardIndependenceAssembly': ['DirectedDistances.Probability.BackwardIndependenceAssembly'],
 'R7 IndependenceTwoSided': ['DirectedDistances.Probability.IndependenceTwoSided'],
 'R8 ConditionalLawFromTests': ['DirectedDistances.Probability.ConditionalLawFromTests'],
 'R9 StableCLT (char fun -> stable law)': ['DirectedDistances.Probability.StableCLT'],
 'R10 StrictStableLaws': ['DirectedDistances.Probability.StrictStableLaws'],
 'R11 TwoSidedFluctuation': ['DirectedDistances.Probability.TwoSidedFluctuation'],
 'B1 BrownianPathMeasure4': ['DirectedDistances.Probability.BrownianPathMeasure4'],
 'B2 PitmanBessel3 (Brownian)': ['DirectedDistances.Probability.PitmanBessel3'],
 'B3 IIDWalkFunctionalConvergence (Donsker-like, Fin 3 walk)': ['DirectedDistances.RandomWalk.IIDWalkFunctionalConvergence'],
 'T5 PaperProofs.AppendixA.TauberianAboveOne (no Paper wrapper)': ['DirectedDistances.PaperProofs.AppendixA.TauberianAboveOne'],
 'T6 Tauberian.RealPowerCharacteristic': ['DirectedDistances.Tauberian.RealPowerCharacteristic'],
 'T7 Tauberian.NonnegativeFirstMoment': ['DirectedDistances.Tauberian.NonnegativeFirstMoment'],
 'X1 Recursive.BusemannWindowLimitSDP (template: tight+fdd -> window law)': ['DirectedDistances.Recursive.BusemannWindowLimitSDP'],
 'X2 Paper.Section1.BusemannConvergence (Thm 1.6)': ['DirectedDistances.Paper.Section1.BusemannConvergence'],
 'X3 Probability.StableProcessPathSupport': ['DirectedDistances.Probability.StableProcessPathSupport'],
 'X4 Probability.SkorokhodJ1LocalProjectiveLimit': ['DirectedDistances.Probability.SkorokhodJ1LocalProjectiveLimit'],
 'X5 Probability.ScaledPartialSumWindow': ['DirectedDistances.Probability.ScaledPartialSumWindow'],
 'X6 MomentTightnessContinuous2 (4th-moment tightness C([0,T]))': ['DirectedDistances.Probability.MomentTightnessContinuous2'],
 'X7 ShiftIndependenceInduction+SplitIndependence+DeterminedStationarity2': ['DirectedDistances.Probability.ShiftIndependenceInduction','DirectedDistances.Probability.SplitIndependence','DirectedDistances.Probability.DeterminedStationarity2'],
 'Whole library root': ['DirectedDistances'],
}
UNION = {
 'UNION-A (core: stable FCLT window tools + local J1 + Tauberian above-one + quiver sdp/ldp)': [
   'DirectedDistances.Probability.ScaledWindowModulusGtOne','DirectedDistances.Probability.SkewedStableProcessFdd',
   'DirectedDistances.Probability.SkorokhodJ1WindowConvergence','DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal',
   'DirectedDistances.Probability.WholeLineGlueLaw','DirectedDistances.Probability.PowerTailBounds',
   'DirectedDistances.Paper.AppendixA.TauberianAboveOne','DirectedDistances.DirectedPath.Distance','DirectedDistances.DirectedPath.LongestDistance'],
 'UNION-B (A + generic independence/prob toolbox R3,R4,R5,R6,R7,R8,R10)': [
   'DirectedDistances.Probability.ScaledWindowModulusGtOne','DirectedDistances.Probability.SkewedStableProcessFdd',
   'DirectedDistances.Probability.SkorokhodJ1WindowConvergence','DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal',
   'DirectedDistances.Probability.WholeLineGlueLaw','DirectedDistances.Probability.PowerTailBounds',
   'DirectedDistances.Paper.AppendixA.TauberianAboveOne','DirectedDistances.DirectedPath.Distance','DirectedDistances.DirectedPath.LongestDistance',
   'DirectedDistances.Probability.CutIndependence','DirectedDistances.Probability.IIDHewittSavage','DirectedDistances.Probability.FiniteAlphabetHoeffding',
   'DirectedDistances.Probability.BackwardIndependenceAssembly','DirectedDistances.Probability.IndependenceTwoSided',
   'DirectedDistances.Probability.ConditionalLawFromTests','DirectedDistances.Probability.StrictStableLaws'],
 'UNION-C (B + CombinatorialMap + GeneralPlaneMap + Brownian BrownianPathMeasure4)': [
   'DirectedDistances.Probability.ScaledWindowModulusGtOne','DirectedDistances.Probability.SkewedStableProcessFdd',
   'DirectedDistances.Probability.SkorokhodJ1WindowConvergence','DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal',
   'DirectedDistances.Probability.WholeLineGlueLaw','DirectedDistances.Probability.PowerTailBounds',
   'DirectedDistances.Paper.AppendixA.TauberianAboveOne','DirectedDistances.DirectedPath.Distance','DirectedDistances.DirectedPath.LongestDistance',
   'DirectedDistances.Probability.CutIndependence','DirectedDistances.Probability.IIDHewittSavage','DirectedDistances.Probability.FiniteAlphabetHoeffding',
   'DirectedDistances.Probability.BackwardIndependenceAssembly','DirectedDistances.Probability.IndependenceTwoSided',
   'DirectedDistances.Probability.ConditionalLawFromTests','DirectedDistances.Probability.StrictStableLaws',
   'DirectedDistances.PlanarMap.CombinatorialMap','DirectedDistances.PlanarMap.GeneralPlaneMap','DirectedDistances.Probability.BrownianPathMeasure4'],
}
if __name__ == '__main__':
    total = set()
    for m in ['DirectedDistances']:
        pass
    allmods = closure(['DirectedDistances'])
    print(f'ALL: modules in full closure of root = {len(allmods)}, lines = {lines(allmods)}')
    print(f'{"candidate":75s} {"mods":>5s} {"lines":>8s} {"pubmods":>7s} {"extMathlibMods":>6s}')
    for k, v in list(CANDS.items()) + list(UNION.items()):
        s = closure(v); p = closure(v, True)
        print(f'{k:75s} {len(s):5d} {lines(s):8d} {len(p):7d} {mathlib_count(s):6d}')
