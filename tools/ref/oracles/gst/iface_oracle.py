import sys, random
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, '.lake/probes/ballDet')
from kmsw import Stage, STEP_E
from glue_oracle import rand_step, lockstep, sigma
def main(seed, trials, tau_max, j_max):
    rng = random.Random(seed); st = {}
    def inc(k): st[k] = st.get(k, 0) + 1
    for _ in range(trials):
        tau = rng.randint(0, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau): T = T.step(rand_step(rng))
        nE = len(T.E); nT = 2*nE
        sT = sigma(T)
        j = rng.randint(1, j_max); steps = [rand_step(rng) for _ in range(j)]
        for jj in range(j+1):
            S, s, pi = lockstep(T, steps[:jj]); sS = sigma(S)
            cp = 0
            while cp < len(T.UL) and cp < len(S.UL) and T.UL[cp] == S.UL[cp]: cp += 1
            k = min(cp, len(T.UL)-1)
            Y = S.UL[k:]
            # r: stubs activated = T.UR edges not in S.UR
            r = sum(1 for e in T.UR if e not in S.UR)
            if list(T.UR[r:]) != [e for e in S.UR if e < nE]: inc('FAIL UR suffix')
            if any(e >= nE for e in S.UR[len(S.UR)-(len(T.UR)-r):]) : inc('FAIL URX')
            for e in Y:
                if e < nE and not (e in T.UL[k:] or e in T.UR[:r]): inc('FAIL Y')
            # flags
            for e in range(nE):
                tm, sm = T.E[e][2], S.E[e][2]
                if e in T.UR[:r]:
                    if not (tm and not sm): inc('FAIL fl1')
                elif tm != sm: inc('FAIL fl2')
            lastLR = T.LR[-1]
            def iface(d):
                e, b = d >> 1, d & 1
                if b == 0 and e in T.UL[k:]: return True
                if b == 0 and e in T.UR[:r+1]: return True
                if b == 1 and r == len(T.UR) and e == lastLR: return True
                return False
            for d in range(nT):
                if sS[d] != sT[d] and not iface(d): inc('FAIL iface')
            img = {2*f for f in pi.values()} | {2*f+1 for f in pi.values()}
            for w, f in pi.items():
                if f < nE and not (f in T.UL[k:] or f in T.UR[:r]): inc('FAIL shared')
            # (d) classification of corner darts
            for d in range(nT):
                if sS[d] != sT[d]:
                    e, b = d >> 1, d & 1
                    kind = 'fwdUL' if (b == 0 and e in T.UL) else ('fwdUR' if b == 0 else 'bwdLR')
                    inc(('corner', kind, 'shared' if d in img else 'oldonly'))
            inc('checked')
    for k in sorted(st, key=str): print(k, st[k])
main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
