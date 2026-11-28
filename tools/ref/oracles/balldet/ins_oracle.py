import sys, random
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, '.lake/probes/ballDet')
from kmsw import Stage, STEP_E, perm_cycles
from glue_oracle import rand_step, lockstep, sigma

def vertex_of_dart(S):
    # vertex id of dart d: tail for even, head for odd
    return [S.E[d >> 1][0] if d % 2 == 0 else S.E[d >> 1][1] for d in range(2 * len(S.E))]

def ins_set(T, S):
    sT = sigma(T); sS = sigma(S)
    return {d for d in range(2 * len(T.E)) if sS[d] != sT[d]}

def main(seed, trials, tau_max, j_max):
    rng = random.Random(seed)
    multi = 0; notshared = 0; tot = 0
    for _ in range(trials):
        tau = rng.randint(1, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau):
            T = T.step(rand_step(rng))
        j = rng.randint(1, j_max)
        steps = [rand_step(rng) for _ in range(j)]
        S, s, pi = lockstep(T, steps)
        vt = vertex_of_dart(S)
        I = ins_set(T, S)
        byv = {}
        for d in I:
            byv.setdefault(vt[d], []).append(d)
        for v, ds in byv.items():
            tot += 1
            if len(ds) > 1:
                multi += 1
        img = {2 * f for f in pi.values()} | {2 * f + 1 for f in pi.values()}
        for d in I:
            if d not in img:
                notshared += 1
    print('vertices with insertions', tot, 'with >1 insertion corner', multi, 'insertion darts not pi-image', notshared)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
