import sys, random
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, '.lake/probes/ballDet')
from kmsw import Stage, STEP_E, perm_cycles
from glue_oracle import rand_step, lockstep, sigma

def vt(S, d):
    return S.E[d >> 1][0] if d % 2 == 0 else S.E[d >> 1][1]

def outer_kind(T, d):
    e, b = d >> 1, d & 1
    if b == 0 and e in T.UL: return 'fwdUL'
    if b == 0 and e in T.UR: return 'fwdUR'
    if b == 1 and e in T.LR: return 'bwdLR'
    if b == 1 and e in T.LL: return 'bwdLL'
    return None

def main(seed, trials, tau_max, j_max):
    rng = random.Random(seed)
    stats = {}
    def inc(k): stats[k] = stats.get(k, 0) + 1
    for _ in range(trials):
        tau = rng.randint(1, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau): T = T.step(rand_step(rng))
        j = rng.randint(1, j_max)
        steps = [rand_step(rng) for _ in range(j)]
        nT = 2 * len(T.E)
        sT = sigma(T)
        outerT = set()
        for e in T.UL: outerT.add(2*e)
        for e in T.UR: outerT.add(2*e)
        for e in T.LR: outerT.add(2*e+1)
        for e in T.LL: outerT.add(2*e+1)
        for jj in range(0, j + 1):
            S, s, pi = lockstep(T, steps[:jj])
            sS = sigma(S)
            ins = [d for d in range(nT) if sS[d] != sT[d]]
            img = {2*f for f in pi.values()} | {2*f+1 for f in pi.values()}
            blk = {}
            for d in ins:
                b = []; x = sS[d]
                while x >= nT:
                    b.append(x); x = sS[x]
                assert x == sT[d], ('chain', d)
                blk[d] = b
            # (b)
            for d in ins:
                if d not in outerT: inc('FAIL(b)')
            byv = {}
            for d in ins: byv.setdefault(vt(S, d), []).append(d)
            for v, ds in byv.items():
                if len(ds) > 1: inc('FAIL(a)')
            # (3)
            upper = [2*e for e in S.UL]
            qh = 2*S.UR[0] if S.UR else 2*S.LR[-1]+1
            upper.append(qh)
            for c in upper:
                v = vt(S, c)
                for d in byv.get(v, []):
                    if not (c == d or c in blk[d]): inc('FAIL(3)')
                    else: inc('ok3')
            # kinds
            for d in ins:
                k = outer_kind(T, d)
                inc(('kind', k, 'shared' if d in img else 'oldonly'))
            # is Ins dart's vertex: east tip?
            tip = T.E[T.UL[-1]][1]
            for d in ins:
                if vt(S, d) == tip:
                    inc(('tip', outer_kind(T, d), 'shared' if d in img else 'oldonly'))
    for k in sorted(stats, key=str): print(k, stats[k])
if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
