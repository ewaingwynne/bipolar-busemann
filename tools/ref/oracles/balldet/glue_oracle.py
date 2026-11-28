import sys, random, re
sys.path.insert(0, 'tools/ref')
import kmsw
from kmsw import Stage, STEP_E, perm_cycles

def rand_step(rng):
    if rng.random() < 0.45:
        return STEP_E
    return (-rng.randint(0, 3), rng.randint(0, 2))

def lockstep(T, steps):
    """run S = T + steps and s = init + steps, computing pi (edge map of s -> S)."""
    S = T
    s = Stage.initial(0, True)
    pi = {0: T.UL[-1]}
    for st in steps:
        # s-side data before step
        if st == STEP_E:
            if s.UR:
                es = s.UR[0]
                eS = S.UR[0]            # must be in case (a) too (UR(S) = pi(UR s) ++ Q)
                pi[es] = eS
            else:
                es = len(s.E)
                eS = S.UR[0] if S.UR else len(S.E)
                pi[es] = eS
        else:
            x, y = -st[0], st[1]
            ks = len(s.UL); sUs = min(ks - 1, x); ms = x - sUs
            kS = len(S.UL); sUS = min(kS - 1, x); mS = x - sUS
            consumed_s = s.UL[ks - 1 - sUs:]
            consumed_S = S.UL[kS - 1 - sUS:]
            nE_s = len(s.E); nE_S = len(S.E)
            nedges_s = [nE_s + i for i in range(ms)]
            nedges_S = [nE_S + i for i in range(mS)]
            rs = nedges_s + list(consumed_s)
            rS = nedges_S + list(consumed_S)
            assert len(rs) == len(rS) == x + 1
            for a, b in zip(rs, rS):
                pi[a] = b
            lam_s = nE_s + ms; lam_S = nE_S + mS
            ls = [lam_s] + [lam_s + 1 + i for i in range(y)]
            lS = [lam_S] + [lam_S + 1 + i for i in range(y)]
            for a, b in zip(ls, lS):
                pi[a] = b
        s = s.step(st); S = S.step(st)
    return S, s, pi

def classify(T, S, s, pi):
    nT = 2 * len(T.E)
    Nimg = set()
    for e, f in pi.items():
        Nimg.add(2 * f); Nimg.add(2 * f + 1)
    D = 2 * len(S.E)
    assert len(set(pi.values())) == len(pi)
    lab = {}
    for d in range(D):
        o = d < nT; n = d in Nimg
        lab[d] = 'c' if (o and n) else ('a' if o else ('b' if n else '?'))
    return lab

def sigma(S):
    inv = [0] * len(S.phi)
    for d, p in enumerate(S.phi):
        inv[p] = d
    return [inv[d] ^ 1 for d in range(len(S.phi))]

def main(seed, trials, tau_max, j_max):
    rng = random.Random(seed)
    stats = {}
    bad = 0
    for _ in range(trials):
        tau = rng.randint(1, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau):
            T = T.step(rand_step(rng))
        j = rng.randint(1, j_max)
        steps = [rand_step(rng) for _ in range(j)]
        S, s, pi = lockstep(T, steps)
        lab = classify(T, S, s, pi)
        if '?' in lab.values():
            print('UNCOVERED darts', T.E, steps); bad += 1; continue
        sig = sigma(S)
        for cyc in perm_cycles(sig):
            word = ''.join(lab[d] for d in cyc)
            # cyclic compress runs of a/b (shared c are separators of kind c)
            # count maximal cyclic runs of 'a', and of 'b'
            w = word
            def runs(ch):
                n = len(w)
                if ch not in w: return 0
                if all(c == ch for c in w): return 1
                r = 0
                for i in range(n):
                    if w[i] == ch and w[i-1] != ch:
                        r += 1
                return r
            comp = re.sub(r'(.)\1+', r'\1', w)
            # canonical cyclic rotation
            cands = [comp[i:]+comp[:i] for i in range(len(comp))]
            stats['W:'+min(cands)] = stats.get('W:'+min(cands),0)+1
            key = (runs('a'), runs('b'), w.count('c'))
            stats[key] = stats.get(key, 0) + 1
            # transitions a->b, b->a
            for i in range(len(w)):
                p, q = w[i], w[(i+1) % len(w)]
                if p == 'a' and q == 'b':
                    stats['a->b'] = stats.get('a->b', 0) + 1
                if p == 'b' and q == 'a':
                    stats['b->a'] = stats.get('b->a', 0) + 1
    print('uncovered cases', bad)
    for k in sorted(stats, key=str):
        print(k, stats[k])

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))

def parity_test(seed, trials, tau_max, j_max):
    rng = random.Random(seed)
    cnt = {}
    for _ in range(trials):
        tau = rng.randint(1, tau_max)
        T = Stage.initial(0, True)
        for _ in range(tau):
            T = T.step(rand_step(rng))
        j = rng.randint(1, j_max)
        steps = [rand_step(rng) for _ in range(j)]
        S, s, pi = lockstep(T, steps)
        lab = classify(T, S, s, pi)
        sig = sigma(S)
        for d in range(2 * len(S.E)):
            if lab[d] == 'c':
                nxt = lab[sig[d]]
                key = ('parity', d % 2, 'sigma->', nxt)
                cnt[key] = cnt.get(key, 0) + 1
            if lab[d] == 'a':
                key = ('a-> ', lab[sig[d]], 'nxt-edge-missing-in-T', None)
            if lab[d] == 'b':
                pass
    for k in sorted(cnt, key=str):
        print(k, cnt[k])
