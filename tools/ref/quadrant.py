#!/usr/bin/env python3
"""Map-side and walk-side checks for Sections 3 and 4 of the paper (quadrant map), audits S3 and S4.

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
lemma43  : (S4) Lemma 4.3 on windows: x_{-k} first used at the ladder time T_k; x_k first used when R first hits -k, lambda_{tau_k} = LR[k].
lhat     : (S4) exact: the Markov chain (position, floor) of Lemma 4.13 has path law nu_L(path) U(l_n) = law of L^ under P^ (law statement of Prop 4.1).
duality  : (S4) termwise reversal identity inside (4.14).
lemma413 : (S4) Lemma 4.13 on windows: (4.7), Properties 1-4, (4.8)-(4.10), and M^_{0,infty} = KMSW(Z^) with Z^ of (4.9), compared as rotation systems.
indep    : (S4) Monte Carlo independence of local statistics of M^ and M^' (first statement of Prop 4.1).
bead_iv  : (S4) Thm 1.7(iv): single-face beads d(a,b), X(1) = b-1-max/min(a,b).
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


# ---------------------------------------------------------------------------------------------
# Audit S4: Section 4 on finite windows  (lemma43, lhat, duality, lemma413, indep, bead_iv)
# ---------------------------------------------------------------------------------------------
def random_walk_steps(rng, law, n):
    return [law.sample(rng) for _ in range(n)]


class Window:
    """Stage of M_{0,N} (with rotation system) for a step list, plus the helpers of audit S4.

    A vertex is *final* if it is not on the upper-left or upper-right boundary: only vertices on UL (as tails of
    new edges) or UR can gain incident edges later, so every edge at a final vertex is already present.
    Missing UR edges are real edges of M_{0,infty} (every UR edge is activated later) and are used as edges in
    reachability and in rotation; missing LL edges are edges of M_{-infty,infty} only (used in rotation).
    """

    def __init__(self, steps):
        self.steps = steps
        self.N = len(steps)
        self.L, self.R = kmsw.walk_coords(steps)
        self.st = kmsw.run_walk(steps, track=True)
        st = self.st
        self.E = st.E
        D = 2 * len(st.E)
        inv = [0] * D
        for d, p in enumerate(st.phi):
            inv[p] = d
        self.sigma = [inv[d] ^ 1 for d in range(D)]
        self.base = [st.E[d >> 1][0] if d % 2 == 0 else st.E[d >> 1][1] for d in range(D)]
        self.rot = {}
        seen = [False] * D
        for d in range(D):
            if not seen[d]:
                cyc, x = [], d
                while not seen[x]:
                    seen[x] = True
                    cyc.append(x)
                    x = self.sigma[x]
                self.rot[self.base[d]] = cyc          # ccw order of darts based at the vertex
        self.UR = set(st.UR)
        self.LLs = set(st.LL)
        self.nonfinal = set()
        for e in list(st.UL) + list(st.UR):
            self.nonfinal.add(self.E[e][0])
            self.nonfinal.add(self.E[e][1])
        self.x0 = self.E[st.lam[0]][0]

    def is_real_out(self, d):          # an out-dart of an edge of M_{0,infty}
        return d % 2 == 0 and (d >> 1) not in self.LLs

    def present(self, e):              # edge of M_{0,infty} visible in the window (non-missing or UR)
        return e not in self.LLs and (not self.E[e][2] or e in self.UR)

    def reach(self):
        out = {}
        for e, r in enumerate(self.E):
            if self.present(e):
                out.setdefault(r[0], []).append(r[1])
        seen, stack = {self.x0}, [self.x0]
        while stack:
            v = stack.pop()
            for w in out.get(v, ()):
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return seen

    def leftmost_out(self, v):
        cyc = self.rot[v]
        cands = [d for i, d in enumerate(cyc) if self.is_real_out(d) and cyc[(i + 1) % len(cyc)] % 2 == 1]
        return cands

    def beta0(self):
        """Certified prefix of the leftmost directed path from x0: (vertices, edges, truncated?)."""
        vs, es = [self.x0], []
        v = self.x0
        while True:
            if v in self.nonfinal:
                return vs, es, True
            c = self.leftmost_out(v)
            if len(c) != 1:
                return vs, es, True
            e = c[0] >> 1
            es.append(e)
            v = self.E[e][1]
            vs.append(v)


def stopping_times(L, R, N):
    """N_k^R, N_k^L of (4.7) inside [0,N]: lists NR (k=1..), NL (k=1..) (NR[0]=0)."""
    NR, NL = [0], []
    while True:
        a = NR[-1]
        nl = next((n for n in range(a + 1, N + 1) if L[n] <= L[a] - 1), None)
        if nl is None:
            break
        NL.append(nl)
        thr = R[nl - 1] - 1
        nr = next((n for n in range(nl + 1, N + 1) if R[n] == thr), None)
        if nr is None:
            break
        NR.append(nr)
    return NR, NL


def lemma43_check(num=300, N=120, law='C', seed=11):
    """Lemma 4.3 on windows: x_{-k} = k-th vertex west of x_0 on LL with an outgoing edge, first time it is a tail = T_k;
    x_k = tail of LR[k], first time it is a tail = eta_k = inf{n: R(n) = -k}, and lambda_{tau_k} = LR[k] (= beta_0^R(k))."""
    import walksim
    lw = walksim.Law(law)
    rng = random.Random(seed)
    stats = defaultdict(int)
    for _ in range(num):
        steps = random_walk_steps(rng, lw, N)
        W = Window(steps)
        st, E = W.st, W.E
        first_tail = {}
        for j, e in enumerate(st.lam):
            first_tail.setdefault(E[e][0], j)
        # west side
        LLv = [E[e][0] for e in st.LL] + [W.x0]            # west to east, last = x0
        has_out = {E[e][0] for e in range(len(E)) if not E[e][2]}
        west = [v for v in reversed(LLv[:-1]) if v in has_out]
        T, h, cur = [], 0, 0
        for n in range(1, N + 1):
            if W.L[n] < cur:
                cur = W.L[n]
                T.append(n)
        stats['west vertices'] += len(west)
        ok = len(west) == len(T) and all(first_tail.get(v) == t for v, t in zip(west, T))
        stats['west ok' if ok else 'WEST MISMATCH'] += 1
        # east side
        for k in range(1, len(st.LR)):
            e = st.LR[k]
            x = E[e][0]
            eta = next((n for n in range(N + 1) if W.R[n] == -k), None)
            good = eta is not None and first_tail.get(x) == eta and st.lam[eta] == e
            stats['east ok' if good else 'EAST MISMATCH'] += 1
    return dict(stats)


def lhat_check(lawname='C', n=7):
    """Exact check of the law statement of Prop 4.1 on the first coordinate: the Markov chain (v, b) of Lemma 4.13
    (i.i.d. nu_L steps; a step landing below the floor b is replaced by +1 and the floor becomes the new position)
    has, on every nonnegative path, probability nu_L(path) U(l_n) (U(0)=1), i.e. the h-transform law P^."""
    import walksim
    lw = walksim.Law(lawname)
    pa = dict(lw.pa)
    Ux = walksim.Uarr(lw, 12 * n + 20)
    cur = {((0,), 0): 1.0}                  # (path, floor) -> prob
    for _ in range(n):
        nxt = defaultdict(float)
        for (path, b), p in cur.items():
            v = path[-1]
            for a, q in pa.items():
                w = v + a
                if w < b:                   # drop below the floor: replaced by +1, new floor = new position
                    key = (path + (v + 1,), v + 1)
                else:
                    key = (path + (w,), b)
                nxt[key] += p * q
        cur = nxt
    agg = defaultdict(float)
    for (path, b), p in cur.items():
        agg[path] += p
    dev, tot = 0.0, 0.0
    for path, p in agg.items():
        pr = 1.0
        for i in range(1, len(path)):
            pr *= pa.get(path[i] - path[i - 1], 0.0)
        pred = pr * Ux[path[-1]]
        dev = max(dev, abs(p - pred))
        tot += pred
    # paths with a negative value or unreachable step have chain mass 0 and h-transform mass nu(path)*U: check support
    return dev, tot, len(agg)


def duality_check(lawname='C', x=3, J=9):
    """Termwise reversal in (4.14):  P[L(j) < L(n) for 0<=n<j, L(j) >= -x] = P[L(n) < 0 for 1<=n<=j, L(j) >= -x]."""
    import walksim
    lw = walksim.Law(lawname)
    pa = dict(lw.pa)
    dev = 0.0
    A = {(0, 0, False): 1.0}         # (L, running min, strict new minimum at the current time)
    B = {0: 1.0}                     # L, restricted to L<0 after time 0
    for j in range(1, J + 1):
        A2, B2 = defaultdict(float), defaultdict(float)
        for (l, m, _), p in A.items():
            for a, q in pa.items():
                A2[(l + a, min(m, l + a), l + a < m)] += p * q
        for l, p in B.items():
            for a, q in pa.items():
                if l + a < 0:
                    B2[l + a] += p * q
        A, B = A2, B2
        lhs = sum(p for (l, m, f), p in A.items() if f and l >= -x)
        rhs = sum(p for l, p in B.items() if l >= -x)
        dev = max(dev, abs(lhs - rhs))
    return dev


def _vertex_rot_restricted(W, v, keep):
    """ccw cyclic sequence of (edge id, forward?) at vertex v, restricted to edges in `keep`."""
    return [(d >> 1, d % 2 == 0) for d in W.rot[v] if (d >> 1) in keep]


def _cyc_equal(a, b):
    if len(a) != len(b):
        return False
    if not a:
        return True
    n = len(a)
    return any(all(a[(i + s) % n] == b[i] for i in range(n)) for s in range(n)) if b else False


def lemma413_check(num=100, N=140, law='C', seed=21):
    """Lemma 4.13 on windows of length N (certified where the vertices involved are final, see Window).
    Checks, for every complete excursion pair k with N_k^L <= N:
      (a) lambda_j, N_k^R <= j <= N_k^L - 1, has a tail reachable from x_0 (i.e. lies in M^_{0,infty}, by Lemma 4.2);
          lambda_j, N_k^L <= j <= N_{k+1}^R - 1, has an unreachable tail (lies in M^'_{0,infty} minus beta_0);
      (b) the step at N_{k+1}^R is (1,-1) and lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L - 1};
      (c) Property 2: the upper-left boundary of M_{N_k^R, N_k^L - 1} is part of beta_0 and has L(N_k^L-1)-L(N_k^R)+1 edges;
          and lambda^+_{N_k^L-1} lies on beta_0;
      (d) the map built (finite KMSW) from the concatenation (4.9) is, on its non-missing edges and with the
          identification  i-th edge <-> lambda_{j_i},  the sub-map of M_{0,N} spanned by those edges (same vertices,
          same ccw cyclic order at every vertex).
    Mismatches are counted only when the data are certified; 'uncertain' counts the rest."""
    import walksim
    lw = walksim.Law(law)
    rng = random.Random(seed)
    s = defaultdict(int)
    for _ in range(num):
        steps = random_walk_steps(rng, lw, N)
        W = Window(steps)
        st, E, L, R = W.st, W.E, W.L, W.R
        NR, NL = stopping_times(L, R, N)
        reach = W.reach()
        bv, be, trunc = W.beta0()
        bset, bvset = set(be), set(bv)
        tail = lambda j: E[st.lam[j]][0]
        head = lambda j: E[st.lam[j]][1]
        s['windows'] += 1
        s['excursion pairs'] += len(NL)
        in_hat = {}                                   # j -> True (in M^), False (in M^'), None uncertain
        for j in range(N + 1):
            t = tail(j)
            if t in reach:
                in_hat[j] = True
            else:
                in_hat[j] = False if t not in W.nonfinal else None
        # (a), (b), (c)
        hat_times = []
        for k in range(1, len(NL) + 1):
            nr, nl = NR[k - 1], NL[k - 1]
            for j in range(nr, nl):
                hat_times.append(j)
                v = in_hat[j]
                s['(a) hat ok' if v else ('(a) uncertain' if v is None else '(a) MISMATCH')] += 1
            if k < len(NR):
                nrn = NR[k]
                for j in range(nl, nrn):
                    v = in_hat[j]
                    s["(a) prime ok" if v is False else ('(a) uncertain' if v is None else '(a) MISMATCH')] += 1
                if steps[nrn - 1] != (1, -1):
                    s['(b) MISMATCH step'] += 1
                else:
                    s['(b) step ok'] += 1
                if tail(nrn) != head(nl - 1):
                    s['(b) MISMATCH vertex'] += 1
                else:
                    s['(b) vertex ok'] += 1
                    # lies on beta_0 ?
                    if tail(nrn) in bvset:
                        s['(c) vertex on beta0'] += 1
                    elif trunc:
                        s['(c) uncertain'] += 1
                    else:
                        s['(c) MISMATCH vertex off beta0'] += 1
            # Property 2
            sub = kmsw.run_walk(steps[nr:nl - 1], track=False, t0=nr)
            ul = [sub.E[e][4] for e in sub.UL]
            if len(ul) != L[nl - 1] - L[nr] + 1:
                s['(c) MISMATCH length'] += 1
            else:
                s['(c) length ok'] += 1
            okp, unc = True, False
            for jj in ul:
                e = st.lam[jj]
                if e in bset:
                    continue
                tv = E[e][0]
                if tv in bvset and tv != bv[-1]:
                    okp = False
                else:
                    unc = True
            s['(c) UL in beta0' if okp and not unc else ('(c) UL uncertain' if okp else '(c) MISMATCH UL not in beta0')] += 1
        # (d) concatenated walk and the sub-map
        if NL:
            K = len(NL)
            zh, idx = list(steps[0:NL[0] - 1]), list(range(0, NL[0]))
            for k in range(2, K + 1):
                zh += steps[NR[k - 1] - 1:NL[k - 1] - 1]
                idx += list(range(NR[k - 1], NL[k - 1]))
            # the excursion k >= 2 consists of the steps N_k^R .. N_k^L - 1 (Z(.+N_k^R-1)-Z(N_k^R-1) on [0, N_k^L-N_k^R])
            hs = kmsw.run_walk(zh, track=True)
            if len(hs.lam) != len(idx):
                s['(d) MISMATCH length'] += 1
                continue
            if any(in_hat[j] is None for j in idx):
                s['(d) uncertain'] += 1
                continue
            keep = {st.lam[j] for j in idx}
            hW = Window.__new__(Window)
            hW.st, hW.E = hs, hs.E
            D = 2 * len(hs.E)
            inv = [0] * D
            for d, p in enumerate(hs.phi):
                inv[p] = d
            sg = [inv[d] ^ 1 for d in range(D)]
            hbase = [hs.E[d >> 1][0] if d % 2 == 0 else hs.E[d >> 1][1] for d in range(D)]
            hrot, seen = {}, [False] * D
            for d in range(D):
                if not seen[d]:
                    cyc, x = [], d
                    while not seen[x]:
                        seen[x] = True
                        cyc.append(x)
                        x = sg[x]
                    hrot[hbase[d]] = cyc
            vmap, ok = {}, True
            for i, j in enumerate(idx):
                eh, eg = hs.lam[i], st.lam[j]
                for a, b in ((hs.E[eh][0], E[eg][0]), (hs.E[eh][1], E[eg][1])):
                    if vmap.setdefault(a, b) != b:
                        ok = False
            ok = ok and len(set(vmap.values())) == len(vmap)
            emap = {hs.lam[i]: st.lam[j] for i, j in enumerate(idx)}
            if ok:
                for v, w in vmap.items():
                    ca = [(emap[d >> 1], d % 2 == 0) for d in hrot[v] if (d >> 1) in emap]
                    cb = _vertex_rot_restricted(W, w, keep)
                    if not _cyc_equal(ca, cb):
                        ok = False
                        break
            s['(d) M^ = KMSW(Z^) ok' if ok else '(d) MISMATCH submap'] += 1
            s['(d) edges compared'] += len(idx)
    return dict(s)


def indep_check(num=3000, N=110, law='C', seed=5):
    """Monte Carlo test of the independence in Prop 4.1 (n = 0): A = number of outgoing edges of x_0 (a function of M^),
    B = number of incoming edges at y_1 lying to the left of beta_0(1) (a function of M^').  Also A2 = outgoing edges of x_1
    (in M^).  Chi-square statistics against the product of the marginals (certified samples only)."""
    import walksim
    lw = walksim.Law(law)
    rng = random.Random(seed)
    tabs = {'A,B': defaultdict(int), 'A2,B': defaultdict(int)}
    used = 0
    for _ in range(num):
        steps = random_walk_steps(rng, lw, N)
        W = Window(steps)
        bv, be, trunc = W.beta0()
        if len(be) < 1 or W.x0 in W.nonfinal:
            continue
        y1 = bv[1]
        x1 = W.E[W.st.lam[0]][1]
        if y1 in W.nonfinal or x1 in W.nonfinal:
            continue
        A = len([d for d in W.rot[W.x0] if W.is_real_out(d)])
        A2 = len([d for d in W.rot[x1] if W.is_real_out(d)])
        cyc = W.rot[y1]
        rev = (be[0] << 1) | 1                      # dart at y_1 pointing back along beta_0(1)
        i = cyc.index(rev)
        B = 0
        j = (i - 1) % len(cyc)                      # clockwise = left side of the incoming edge
        while cyc[j] % 2 == 1 and j != i and (cyc[j] >> 1) not in W.LLs:
            B += 1
            j = (j - 1) % len(cyc)
        used += 1
        cap = lambda v: min(v, 3)
        tabs['A,B'][(cap(A), cap(B))] += 1
        tabs['A2,B'][(cap(A2), cap(B))] += 1
    out = {'used': used}
    for name, t in tabs.items():
        rows = sorted({a for a, b in t})
        cols = sorted({b for a, b in t})
        n = sum(t.values())
        rs = {a: sum(t[(a, b)] for b in cols) for a in rows}
        cs = {b: sum(t[(a, b)] for a in rows) for b in cols}
        chi, dof = 0.0, 0
        for a in rows:
            for b in cols:
                ex = rs[a] * cs[b] / n
                if ex >= 5:
                    chi += (t[(a, b)] - ex) ** 2 / ex
                    dof += 1
        dof = max(dof - (len(rows) + len(cols) - 1), 1)
        out[name] = (round(chi, 2), dof, {k: v for k, v in sorted(t.items())})
    return out


def bead_iv_check(amax=5):
    """Thm 1.7(iv): the single-face bead d(a,b) (left boundary a, right boundary b), KMSW walk (1,-1)^(b-1), (-(b-1), a-1),
    (1,-1)^(a-1).  Check it is a bead with #E = a+b, one face of type (a,b), and that
    LDP(x1,s)-LDP(x0,s) = b-1-max(a,b),  SDP(x1,s)-SDP(x0,s) = b-1-min(a,b)  (s = sink); the signs asserted in the proof."""
    res = defaultdict(int)
    for a in range(1, amax + 1):
        for b in range(1, amax + 1):
            steps = [kmsw.STEP_E] * (b - 1) + [(-(b - 1), a - 1)] + [kmsw.STEP_E] * (a - 1)
            L, R = kmsw.walk_coords(steps)
            stage = kmsw.run_walk(steps, track=True)
            E = stage.E
            ok = crit_walk(L, R, len(steps)) and bead_map(stage) and len(E) == a + b
            ok = ok and len(stage.faces) == 1 and stage.faces[0][1:3] == (b - 1, a - 1)
            ok = ok and len(stage.UL) == a and len(stage.LR) == b
            x0, x1 = E[stage.lam[0]][0], E[stage.lam[0]][1]
            sink = E[stage.UL[-1]][1]
            succ = defaultdict(list)
            for e in E:
                succ[e[0]].append(e[1])
            order = []
            seen = set()

            def topo(v):
                if v in seen:
                    return
                seen.add(v)
                for w in succ[v]:
                    topo(w)
                order.append(v)
            topo(x0)

            def dist(src, f):
                best = {sink: 0}
                for v in order:                          # reverse topological: successors first
                    if v == sink:
                        continue
                    c = [best[w] + 1 for w in succ[v] if w in best]
                    if c:
                        best[v] = f(c)
                return best.get(src)
            ldp = dist(x1, max) - dist(x0, max)
            sdp = dist(x1, min) - dist(x0, min)
            ok = ok and ldp == b - 1 - max(a, b) and sdp == b - 1 - min(a, b)
            res['ok' if ok else 'FAIL (%d,%d)' % (a, b)] += 1
            if a > b:
                res['LDP: a>b gives X(1)<-1'] += ldp < -1
            if b > a:
                res['SDP: b>a gives X(1)>-1'] += sdp > -1
            if a == b == 1:
                res['a=b=1 gives X(1)=-1'] += ldp == -1 and sdp == -1
    return dict(res)


def selftest(argv=()):
    full = '--full' in argv or '--s4' in argv
    s4only = '--s4' in argv                  # only the Section 4 checks, at full size (the S3 checks of --full are slow)
    ok = True
    if not s4only:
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
    for nm in ('A', 'C', 'E', 'F') if full else ('C',):
        d, tot, npaths = lhat_check(nm, 8 if full else 6)
        print(f'lhat {nm}: max path deviation {d:.2e} over {npaths} paths (sum of nu_L(p)U(l_n) = {tot:.6f})')
        ok &= d < 1e-12
        dd = duality_check(nm, 3, 10 if full else 8)
        print(f'duality {nm}: {dd:.2e}')
        ok &= dd < 1e-12
        st = lemma43_check(600 if full else 60, 100 if full else 80, nm)
        print(f'lemma43 {nm}:', st)
        ok &= not any('MISMATCH' in k for k in st) and st.get('west ok', 0) > 0
        st = lemma413_check(500 if full else 15, 150 if full else 110, nm)
        print(f'lemma413 {nm}:', st)
        ok &= not any('MISMATCH' in k for k in st) and st.get('(d) M^ = KMSW(Z^) ok', 0) > 0
    st = bead_iv_check(7 if full else 4)
    print('bead_iv:', st)
    ok &= not any(k.startswith('FAIL') for k in st)
    if full:
        st = indep_check(8000, 300, 'E', 3)
        print('indep E:', {k: (v[:2] if isinstance(v, tuple) else v) for k, v in st.items()})
        ok &= all(v[0] < 30 for k, v in st.items() if isinstance(v, tuple))      # chi-square, <= 6 dof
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
    elif cmd == 'lemma43':
        print(lemma43_check(*(int(x) if x.isdigit() else x for x in sys.argv[2:])))
    elif cmd == 'lhat':
        print(lhat_check(*(int(x) if x.isdigit() else x for x in sys.argv[2:])))
    elif cmd == 'duality':
        print(duality_check(*(int(x) if x.isdigit() else x for x in sys.argv[2:])))
    elif cmd == 'lemma413':
        print(lemma413_check(*(int(x) if x.isdigit() else x for x in sys.argv[2:])))
    elif cmd == 'indep':
        print(indep_check(*(int(x) if x.isdigit() else x for x in sys.argv[2:])))
    elif cmd == 'bead_iv':
        print(bead_iv_check(*(int(x) for x in sys.argv[2:])))
    elif cmd == 'firstbead_mc':
        firstbead_mc(*(sys.argv[2:3] or ['F']), *(int(x) for x in sys.argv[3:]))
    else:
        print(__doc__)
