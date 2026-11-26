#!/usr/bin/env python3
"""Map-side and walk-side checks for Section 3 of the paper (quadrant map), audit S3.

Imports the KMSW reference model `kmsw.py` (Stage) and the step laws of `walksim.py`; edits neither.
Run:  python3 -I tools/ref/quadrant.py <check> [args]      (checks: lemma38, bead, renewal, firstbead_mc, selftest [--full])

lemma38  : Lemma 3.8 on finite horizons.  For random walks with L >= 0 up to time N and every 1 <= n <= N:
           lambda_n^- is on the upper-left boundary of M_{0,N}, on its lower-right boundary, and differs from lambda_j^- (j<n)
           <=> A_n and L(j) >= L(n) for n <= j <= N.  When it holds (n>0): step n is (1,-1), M_{0,n-1} has no missing edges, its sink is
           lambda_n^-, and its vertices/edges are exactly those on directed paths from the source to lambda_n^- in M_{0,N}
           (second statement of Lemma 3.8).
bead     : first-bead criterion.  For every walk with L >= 0 of length m (= T-1): [R(m) = min R and no n in [1,m] with A_n and
           L >= L(n) on [n,m]]  <=>  [M_{0,m} has no missing edges and its left and right boundary paths meet only in source and sink],
           i.e. M_{0,m} is a bead (Def 3.13).
renewal  : exact DP.  f_T := sum over criterion-satisfying walks of length T-1 of nu(w) nu(1,-1)  (Lemma 3.14, (3.11)+(3.14) summed over beads
           with #E = T), u_n := P[A_n, L>=0 on [0,n]] (= P^[A_n cap B_n], design Step 1).  Checks the renewal equation u_n = sum_k f_k u_{n-k}
           (Lemma 4.9 / Prop 3.3) and sum_T f_T <= 1.
firstbead_mc : Monte Carlo of the h-transformed chain: P^[first cut time = T] = E^[1{A_T, no earlier candidate}/U(L^_T)] vs f_T.
"""
import os
import random
import sys
import math
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kmsw  # noqa: E402
from kmsw import Stage, STEP_E, steps_upto  # noqa: E402


def vertices_of(stage, path):
    E = stage.E
    vs = [E[e][0] for e in path] + [E[path[-1]][1]]
    return vs


def lam_minus(stage, n):
    return stage.E[stage.lam[n]][0]


def random_L_nonneg_walk(rng, N, alphabet, pE=0.4):
    steps, L = [], 0
    for _ in range(N):
        while True:
            s = STEP_E if rng.random() < pE else rng.choice(alphabet)
            if L + s[0] >= 0:
                break
        steps.append(s)
        L += s[0]
    return steps


def lemma38_check(num=3000, N=14, maxc=2, seed=1):
    rng = random.Random(seed)
    alphabet = steps_upto(maxc)
    stats = defaultdict(int)
    for _ in range(num):
        steps = random_L_nonneg_walk(rng, N, alphabet)
        stages = kmsw.run_walk_stages(steps, track=False)
        L, R = kmsw.walk_coords(steps)
        SN = stages[N]
        ULv = set(vertices_of(SN, SN.UL))
        LRv = set(vertices_of(SN, SN.LR))
        lm = [lam_minus(SN, j) for j in range(N + 1)]
        for n in range(1, N + 1):
            An = all(R[n] <= R[j] - 1 for j in range(n))
            Bn = all(L[j] >= L[n] for j in range(n, N + 1))
            cut = (lm[n] in ULv) and (lm[n] in LRv) and all(lm[j] != lm[n] for j in range(n))
            stats['pairs'] += 1
            if cut != (An and Bn):
                stats['MISMATCH'] += 1
                if stats['MISMATCH'] < 3:
                    print('MISMATCH', steps, n, cut, An, Bn)
            if cut:
                stats['cut vertices'] += 1
                S = stages[n - 1]
                ok = steps[n - 1] == STEP_E and not S.UR and not S.LL and not S.missing_edges()
                ok = ok and S.E[S.UL[-1]][1] == lm[n] and S.E[S.LR[-1]][1] == lm[n]
                # vertices/edges of M_{0,n-1} = those between source and lambda_n^- in M_{0,N} (non-missing edges only)
                edges = [(e, r[0], r[1]) for e, r in enumerate(SN.E) if not r[2] and r[4] is not None]
                src = lm[0]
                fwd, bwd = {src}, {lm[n]}
                changed = True
                while changed:
                    changed = False
                    for e, t, h in edges:
                        if t in fwd and h not in fwd:
                            fwd.add(h); changed = True
                        if h in bwd and t not in bwd:
                            bwd.add(t); changed = True
                between = fwd & bwd
                Sv = {v for e, r in enumerate(S.E) for v in (r[0], r[1])}
                Se = {e for e, r in enumerate(S.E) if not r[2]}
                Be = {e for e, t, h in edges if t in between and h in between}
                ok = ok and between == Sv and Se == Be
                stats['second statement ok' if ok else 'SECOND STATEMENT FAILS'] += 1
    return dict(stats)


def crit_walk(L, R, m):
    """A bead walk of length m: R(m) = min R and no n in [1,m] with A_n and L >= L(n) on [n,m]."""
    if R[m] != min(R[:m + 1]):
        return False
    for n in range(1, m + 1):
        if all(R[n] <= R[j] - 1 for j in range(n)) and all(L[j] >= L[n] for j in range(n, m + 1)):
            return False
    return True


def bead_map(stage):
    if stage.missing_edges():
        return False
    UL, LR = vertices_of(stage, stage.UL), vertices_of(stage, stage.LR)
    if UL[0] != LR[0] or UL[-1] != LR[-1]:
        return False
    return set(UL) & set(LR) == {UL[0], UL[-1]}


def bead_check(maxc=1, mmax=7):
    alphabet = steps_upto(maxc)
    stats = defaultdict(int)

    def rec(steps, L, R, stage):
        m = len(steps)
        crit = crit_walk(L, R, m)
        bead = bead_map(stage)
        stats['walks'] += 1
        if crit != bead:
            stats['MISMATCH'] += 1
            if stats['MISMATCH'] < 3:
                print('MISMATCH', steps, crit, bead)
        if crit:
            stats['beads (walks of length m)'] += 1
            stats['faces=#non-edge steps'] += (len(stage.faces) == sum(1 for s in steps if s != STEP_E))
        if m == mmax:
            return
        for s in alphabet:
            if L[-1] + s[0] < 0:
                continue
            rec(steps + [s], L + [L[-1] + s[0]], R + [R[-1] + s[1]], stage.step(s))
    rec([], [0], [0], Stage.initial(0, False))
    return dict(stats)


def first_bead_and_u(nu, nu1, Tmax):
    """Exact DP.  Returns (f[1..Tmax], u[0..Tmax]).  State (L, r=R-min R, alive record levels) with weight prod nu (L>=0 enforced)."""
    f = [0.0] * (Tmax + 1)
    u = [0.0] * (Tmax + 1)
    u[0] = 1.0
    states = {(0, 0, frozenset()): 1.0}
    f[1] = nu1 * states[(0, 0, frozenset())]
    for m in range(1, Tmax):
        new = defaultdict(float)
        for (L, r, alive), w in states.items():
            for (a, b), p in nu.items():
                L2 = L + a
                if L2 < 0:
                    continue
                r2 = r + b
                al = frozenset(x for x in alive if x <= L2)
                if r2 < 0:                       # strict new running minimum of R: time m is an A-time
                    u[m] += w * p
                    r2 = 0
                    al = al | {L2}
                new[(L2, r2, al)] += w * p
        states = new
        # first bead has T-1 = m steps: criterion r=0 and no alive record level, then the closing step (1,-1)
        f[m + 1] = nu1 * sum(w for (L, r, al), w in states.items() if r == 0 and not al)
    # u[Tmax]: one more transition
    uT = 0.0
    for (L, r, alive), w in states.items():
        for (a, b), p in nu.items():
            if L + a >= 0 and r + b < 0:
                uT += w * p
    u[Tmax] = uT
    return f, u


def renewal_check(lawname='A', Tmax=60):
    import walksim
    law = walksim.Law(lawname)
    nu = dict(law.items)
    f, u = first_bead_and_u(nu, law.nu1, Tmax)
    dev = 0.0
    for n in range(1, Tmax + 1):
        rhs = sum(f[k] * u[n - k] for k in range(1, n + 1))
        dev = max(dev, abs(u[n] - rhs))
    print(f'law {lawname}: Tmax={Tmax}  sum_T f_T = {sum(f[1:]):.6f} (<=1)  f_1..f_5 = {[round(x, 5) for x in f[1:6]]}  '
          f'u_1..u_5 = {[round(x, 5) for x in u[1:6]]}  max_n |u_n - sum_k f_k u_(n-k)| = {dev:.2e}')
    print(f'   block sums sum_(n in (T/2,T]) u_n: {[round(sum(u[T // 2 + 1:T + 1]), 3) for T in (8, 16, 32, 64) if T <= Tmax]}')
    return dev, sum(f[1:])


def firstbead_mc(lawname='F', Tmax=6, M=200000, seed=5):
    import walksim
    law = walksim.Law(lawname)
    U = walksim.Uarr(law, 4000)
    step = walksim.hhat_sampler(law, U)
    nu = dict(law.items)
    f, _ = first_bead_and_u(nu, law.nu1, Tmax)
    rng = random.Random(seed)
    acc = [0.0] * (Tmax + 1)
    acc2 = [0.0] * (Tmax + 1)
    for _ in range(M):
        x = 0
        L, R = [0], [0]
        vals = [0.0] * (Tmax + 1)
        cand = []      # alive record levels
        for t in range(1, Tmax + 1):
            a, b = step(rng, x)
            x += a
            L.append(x)
            R.append(R[-1] + b)
            cand = [c for c in cand if c <= x]
            isA = all(R[t] <= R[j] - 1 for j in range(t))
            if isA:
                cand.append(x)
            if isA and cand == [x]:      # only itself alive: no earlier candidate
                vals[t] = 1.0 / U[x]
        for t in range(1, Tmax + 1):
            acc[t] += vals[t]
            acc2[t] += vals[t] ** 2
    print(f'law {lawname}: M={M}; T: MC mean (s.e.) vs exact f_T')
    worst = 0.0
    for t in range(1, Tmax + 1):
        mean = acc[t] / M
        se = math.sqrt(max(acc2[t] / M - mean ** 2, 0.0) / M)
        worst = max(worst, abs(mean - f[t]) / max(se, 1e-12))
        print(f'  T={t}: {mean:.5f} ({se:.5f})   f_T={f[t]:.5f}')
    print(f'   worst deviation in standard errors: {worst:.2f}')
    return worst


def selftest(argv=()):
    full = '--full' in argv
    ok = True
    st = lemma38_check(1500 if not full else 20000, 12, 2)
    print('lemma38:', st)
    ok &= st.get('MISMATCH', 0) == 0 and st.get('SECOND STATEMENT FAILS', 0) == 0 and st.get('cut vertices', 0) > 100
    st = bead_check(1, 6 if not full else 8)
    print('bead:', st)
    ok &= st.get('MISMATCH', 0) == 0 and st['faces=#non-edge steps'] == st['beads (walks of length m)']
    for nm in ('A', 'F', 'C') if not full else ('A', 'B', 'C', 'E', 'F'):
        dev, tot = renewal_check(nm, 16 if not full else 26)
        ok &= dev < 1e-12 and tot <= 1.0 + 1e-12
    w = firstbead_mc('F', 5, 30000 if not full else 400000)
    ok &= w < 5.0
    print('quadrant selftest', 'PASSED' if ok else 'FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'selftest'
    if cmd == 'selftest':
        sys.exit(selftest(sys.argv[2:]))
    elif cmd == 'lemma38':
        print(lemma38_check(*(int(x) for x in sys.argv[2:])))
    elif cmd == 'bead':
        print(bead_check(*(int(x) for x in sys.argv[2:])))
    elif cmd == 'renewal':
        renewal_check(*(sys.argv[2:3] or ['A']), *(int(x) for x in sys.argv[3:]))
    elif cmd == 'firstbead_mc':
        firstbead_mc(*(sys.argv[2:3] or ['F']), *(int(x) for x in sys.argv[3:]))
    else:
        print(__doc__)
