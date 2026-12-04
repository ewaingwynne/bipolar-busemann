import sys, random
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, '.lake/probes/ballDet')
from kmsw import Stage, STEP_E
from glue_oracle import rand_step, lockstep, sigma
def vt(S, d): return S.E[d >> 1][0] if d % 2 == 0 else S.E[d >> 1][1]
def main(seed, trials, tau_max, j_max):
    rng = random.Random(seed); st = {}
    def inc(k): st[k] = st.get(k, 0) + 1
    for _ in range(trials):
        tau = rng.randint(0, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau): T = T.step(rand_step(rng))
        top = [2*e for e in T.UL] + [2*e for e in T.UR] + [2*T.LR[-1]+1]
        vs = [vt(T, d) for d in top]
        if len(set(vs)) != len(vs): inc('FAIL inj')
        else: inc('inj ok')
        sT = sigma(T); nT = 2*len(T.E)
        j = rng.randint(1, j_max); steps = [rand_step(rng) for _ in range(j)]
        for jj in range(j+1):
            S, s, pi = lockstep(T, steps[:jj]); sS = sigma(S)
            for d in range(nT):
                if sS[d] != sT[d]:
                    if d not in top: inc('FAIL Ins notin Top')
                    else: inc('Ins in Top')
    for k in sorted(st): print(k, st[k])
main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
