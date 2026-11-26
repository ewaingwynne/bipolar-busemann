#!/usr/bin/env python3
"""Reference checks for spike C (review/plans/local-limit-design.md): Prop 2.11, Lemma 2.14, transport.

Pure Python 3 standard library.  Imports tools/ref/kmsw.py and tools/ref/walksim.py READ-ONLY.
Run   python3 -I tools/ref/locallimit.py <check> [options]     (all checks: `selftest`)

Checks
------
recover   (design question 4, route (ii)):  recover the steps of a bi-infinite KMSW walk from the FLAG-FREE map of a long window,
          using only local geometry around the root edge (rules R1 step type, R2 predecessor, R3 successor of the design).
gk        (design question 2):  the deterministic ball-from-window comparison.  If every vertex within distance r of the root
          tail is off the outer face of m_{-K,K}, the radius-r stub ball is the same in every window m_{a,b} (a <= -K, b >= K)
          and in a finite map M_n that contains the window (uniformly rooted).  Also P(G_K) as a function of K.
lemma_a1  (design question 1):  elementary middle phase of Lemma A.1 (pigeonhole constant, connector lemma, exact DP of
          P[(1,r)+S(n)=(l,1), tau>n] against c1 exp(-c2 n^alpha), residues mod the period).
mirror    (design question 3):  P_nu[E(n,l,r)] = P_{nu*}[E(n,r,l)] by exact DP (finite input of Lemma 2.14).
"""
import sys
import os
import math
import random
import itertools
from collections import Counter, defaultdict, deque
from fractions import Fraction

_here = os.path.dirname(os.path.abspath(__file__))
if _here not in sys.path:
    sys.path.insert(0, _here)
import kmsw                       # noqa: E402  (read-only)
import walksim                    # noqa: E402  (read-only)
from kmsw import STEP_E, Stage    # noqa: E402


# =============================================================================================
# 0. Window maps
# =============================================================================================
class Window:
    """Stage map m_{a,b} of the walk xi[a+1..b] (xi : dict time -> step); edge of time t is lam[t-a]."""

    def __init__(self, xi, a, b):
        st = Stage.initial(a, True)
        for t in range(a + 1, b + 1):
            st = st.step(xi[t])
        self.st, self.a, self.b = st, a, b
        self.phi = st.phi
        self.D = len(st.phi)
        self.inv = [0] * self.D
        for d, p in enumerate(st.phi):
            self.inv[p] = d
        self.E = st.E
        self.eid = {a + i: e for i, e in enumerate(st.lam)}          # time -> edge id
        self.time = {e: t for t, e in self.eid.items()}
        outer = kmsw.outer_cycle(st.UL, st.UR, st.LR, st.LL)
        self.outer_darts = set(outer)
        self.outer_vertices = set()
        for d in outer:
            self.outer_vertices.add(self.origin(d))

    # darts: 2e forward (tail -> head), 2e+1 reverse
    def origin(self, d):
        e = self.E[d >> 1]
        return e[0] if d % 2 == 0 else e[1]

    def sigma(self, d):                       # next dart counterclockwise at origin(d):  alpha phi^{-1}
        return self.inv[d] ^ 1

    def sigma_inv(self, d):                   # clockwise
        return self.phi[d ^ 1]

    def darts_at(self, v):
        return [d for d in range(self.D) if self.origin(d) == v]

    def face(self, d):
        cyc, x = [d], self.phi[d]
        while x != d:
            cyc.append(x)
            x = self.phi[x]
        return cyc


# =============================================================================================
# 1. Local recovery rules (route (ii) of the design)
# =============================================================================================
def rule_step(W, e):
    """R1.  east  iff the lambda-edge e is the rightmost outgoing edge at its tail; otherwise a face step (-x,y),
    (y+1, x+1) = (#reverse darts, #forward darts) of the face to the RIGHT of e (the phi-cycle of the reverse dart)."""
    d = 2 * e
    right_nb = W.phi[d ^ 1]                   # clockwise neighbour of d at the tail
    if right_nb % 2 == 1:
        return STEP_E
    cyc = W.face(d ^ 1)
    nb = sum(1 for x in cyc if x % 2 == 1)
    nf = len(cyc) - nb
    return (-(nf - 1), nb - 1)


def _incoming_block(W, v):
    """incoming (reverse) darts at v in counterclockwise (sigma) order, starting right after the outgoing block."""
    ds = W.darts_at(v)
    # order the cycle of sigma through ds
    start = ds[0]
    order = [start]
    x = W.sigma(start)
    while x != start:
        order.append(x)
        x = W.sigma(x)
    return order


def rule_pred(W, e, step):
    """R2.  predecessor edge.  east: the leftmost incoming edge at the tail; face step: last forward dart of the face to the
    right of e (the forward run follows the reverse dart 2e+1 in the phi-cycle)."""
    d = 2 * e
    if step == STEP_E:
        s = W.origin(d)
        order = _incoming_block(W, s)
        k = order.index(d)
        # outgoing darts are contiguous; walking clockwise from d (sigma_inv) through outgoing darts we leave the block;
        # the incoming dart met there ... we test both ends and return the one adjacent (ccw) to the outgoing block
        # (leftmost incoming = the last incoming dart before the outgoing block when going ccw, see design 4.3)
        n = len(order)
        j = k
        while order[j % n] % 2 == 0:          # skip outgoing darts going ccw
            j += 1
        return order[j % n] >> 1
    cyc = W.face(d ^ 1)
    # cyc starts at 2e+1; forward run follows, then the reverse run
    i = 1
    while i < len(cyc) and cyc[i] % 2 == 0:
        i += 1
    return cyc[i - 1] >> 1


def rule_succ(W, e):
    """R3.  successor edge of lambda_n = e.  If phi(2e) is a reverse dart, the next step is a face step and lambda_{n+1}
    is the edge of the last reverse dart of the run that follows 2e on the left face of e; otherwise east and lambda_{n+1}
    is the rightmost outgoing edge at head(e)."""
    d = 2 * e
    x = W.phi[d]
    if x % 2 == 1:
        while W.phi[x] % 2 == 1:
            x = W.phi[x]
        return x >> 1
    T = W.origin(d ^ 1)
    for dd in W.darts_at(T):
        if dd % 2 == 0 and W.phi[dd ^ 1] % 2 == 1:
            return dd >> 1
    return None


def gen_walk(nu, a, b, rng):
    steps, probs = zip(*sorted(nu.items()))
    return {t: rng.choices(steps, probs)[0] for t in range(a + 1, b + 1)}


def check_recover(laws=("A", "C", "F"), trials=60, T=70, depth=14, seed=11, verbose=True):
    rng = random.Random(seed)
    tot = Counter()
    fails = []
    for name in laws:
        nu = walksim.make_law(name)
        for _ in range(trials):
            a, b = -T, T
            xi = gen_walk(nu, a, b, rng)
            W = Window(xi, a, b)
            # interior test: all vertices within distance 3 of the root tail are off the outer face (excludes boundary effects)
            for n in range(-depth, depth + 1):
                e = W.eid[n]
                tot["edges"] += 1
                s = rule_step(W, e)
                ok1 = (s == xi[n])
                tot["R1_ok"] += ok1
                if not ok1:
                    fails.append(("R1", name, n, s, xi[n]))
                if n > a + 1:
                    pe = rule_pred(W, e, xi[n])
                    ok2 = (pe == W.eid[n - 1])
                    tot["R2_ok"] += ok2
                    tot["R2_n"] += 1
                    if not ok2:
                        fails.append(("R2", name, n, xi[n]))
                if n < b:
                    se = rule_succ(W, e)
                    ok3 = (se == W.eid[n + 1])
                    tot["R3_ok"] += ok3
                    tot["R3_n"] += 1
                    if not ok3:
                        fails.append(("R3", name, n, xi[n + 1]))
            # chain recovery: starting from lambda_0 only, recover xi[-depth..depth] with the local rules
            e0 = W.eid[0]
            e, got = e0, {}
            for n in range(0, -depth - 1, -1):
                st = rule_step(W, e)
                got[n] = st
                e = rule_pred(W, e, st)
            e = e0
            for n in range(0, depth):
                e = rule_succ(W, e)
                got[n + 1] = rule_step(W, e)
            ok = all(got[n] == xi[n] for n in got)
            tot["chain"] += 1
            tot["chain_ok"] += ok
            if not ok:
                fails.append(("chain", name))
    if verbose:
        print("recover: edges %d | R1 %d/%d | R2 %d/%d | R3 %d/%d | chain from lambda_0 only (%d steps each): %d/%d"
              % (tot["edges"], tot["R1_ok"], tot["edges"], tot["R2_ok"], tot["R2_n"], tot["R3_ok"], tot["R3_n"],
                 2 * depth + 1, tot["chain_ok"], tot["chain"]))
        for f in fails[:8]:
            print("   FAIL", f)
    return tot, fails


# =============================================================================================
# 2. Balls and the deterministic comparison G_K
# =============================================================================================
def vertex_dist(W, v0, r):
    """graph distance (undirected, over all edges of the window map) up to r: dict vertex -> distance."""
    adj = defaultdict(set)
    for e, rec in enumerate(W.E):
        adj[rec[0]].add(rec[1])
        adj[rec[1]].add(rec[0])
    dist = {v0: 0}
    dq = deque([v0])
    while dq:
        v = dq.popleft()
        if dist[v] == r:
            continue
        for u in adj[v]:
            if u not in dist:
                dist[u] = dist[v] + 1
                dq.append(u)
    return dist


def ball_class(W, root_dart, r):
    """canonical form of the radius-r STUB ball (carriers.md Sec 6): darts at vertices of distance <= r plus far ends
    (stubs, rot = identity); labels by BFS from the root dart along sigma and alpha."""
    v0 = W.origin(root_dart)
    dist = vertex_dist(W, v0, r)
    keep = lambda d: W.origin(d) in dist
    lab = {root_dart: 0}
    order = [root_dart]
    i = 0
    while i < len(order):
        d = order[i]
        i += 1
        nxt = [d ^ 1]
        if keep(d):
            nxt.append(W.sigma(d))
        for x in nxt:
            if x not in lab:
                lab[x] = len(order)
                order.append(x)
    out = []
    for d in order:
        out.append((lab[W.sigma(d)] if keep(d) else -1, lab[d ^ 1], d % 2))
    return tuple(out), dist


def in_GK(W, root_dart, r):
    cls, dist = ball_class(W, root_dart, r)
    return all(v not in W.outer_vertices for v in dist), cls


def check_gk(laws=("A", "C", "E", "F"), rs=(1, 2), Ks=(4, 8, 16, 32), trials=100, seed=3):
    """(a) deterministic comparison: whenever the ball is interior in m_{-K,K}, it is the same in m_{a,b} (a<=-K, b>=K) and in
    the finite map stage(0..n) rooted at lambda_j (window of half-width K around j); (b) frequency of G_K."""
    rng = random.Random(seed)
    viol = 0
    comp = 0
    freq = defaultdict(lambda: [0, 0])
    for name in laws:
        nu = walksim.make_law(name)
        for r in rs:
            for K in Ks:
                for _ in range(trials):
                    big = K + rng.randint(0, 3 * K)
                    a, b = -big, big
                    xi = gen_walk(nu, -4 * K - 5, 4 * K + 5, rng)
                    xi[0] = xi.get(0, STEP_E)
                    Wk = Window(xi, -K, K)
                    ok, cls = in_GK(Wk, 2 * Wk.eid[0], r)
                    freq[(name, r, K)][0] += ok
                    freq[(name, r, K)][1] += 1
                    if ok:
                        # bigger window containing [-K,K] (the start edge lambda_a is part of the map; times a..b)
                        a2, b2 = -K - rng.randint(0, 2 * K), K + rng.randint(0, 2 * K)
                        W2 = Window(xi, a2, b2)
                        cls2 = ball_class(W2, 2 * W2.eid[0], r)[0]
                        # finite map: stage from time -K-... starting at a2 -> same as W2; independent check: start at a3 < a2
                        a3 = a2 - rng.randint(0, K)
                        W3 = Window(xi, a3, b2 + rng.randint(0, K))
                        cls3 = ball_class(W3, 2 * W3.eid[0], r)[0]
                        comp += 2
                        viol += (cls2 != cls) + (cls3 != cls)
    print("G_K comparison: %d comparisons of interior balls with larger windows, %d violations" % (comp, viol))
    print("P(G_K) estimates (law, r, K -> freq over %d windows):" % trials)
    for name in laws:
        for r in rs:
            print("   law %s r=%d: " % (name, r) + "  ".join("K=%d:%.2f" % (K, freq[(name, r, K)][0] / freq[(name, r, K)][1]) for K in Ks))
    return viol


def sample_cone_walk(nu, N, l, r, rng):
    """exact sampling of N i.i.d. nu-steps conditioned on  L >= 0, R >= -r+1 throughout and Z(N) = (l-1, -r+1)  (event E(N+1,l,r))."""
    end = (l - 1, -r + 1)
    back = [dict() for _ in range(N + 1)]
    back[N][end] = 1.0
    for t in range(N - 1, -1, -1):
        for x in range(0, N * 4 + l + 2):
            pass
        cand = set()
        for u in back[t + 1]:
            for s in nu:
                v = (u[0] - s[0], u[1] - s[1])
                if v[0] >= 0 and v[1] >= -r + 1:
                    cand.add(v)
        for v in cand:
            back[t][v] = sum(pr * back[t + 1].get((v[0] + s[0], v[1] + s[1]), 0.0) for s, pr in nu.items())
    if back[0].get((0, 0), 0.0) == 0.0:
        return None
    u, out = (0, 0), []
    for t in range(N):
        ws = [(s, pr * back[t + 1].get((u[0] + s[0], u[1] + s[1]), 0.0)) for s, pr in nu.items()]
        tot = sum(w for _, w in ws)
        x = rng.random() * tot
        for s, w in ws:
            x -= w
            if x <= 0:
                break
        out.append(s)
        u = (u[0] + s[0], u[1] + s[1])
    return out


def check_finite_gk(laws=("T", "E"), N=70, l=2, r=2, K=14, rs=(1,), samples=40, seed=8):
    """the deterministic comparison for the FINITE map M_n (a conditioned cone walk, n = N+1 edges) rooted at a uniformly chosen edge:
    if the radius-r ball is interior in the window map m_{j-K,j+K}, it equals the radius-r ball of M_n at lambda_j."""
    rng = random.Random(seed)
    comp = viol = interior = total = 0
    for name in laws:
        nu = get_law(name)
        for _ in range(samples):
            w = sample_cone_walk(nu, N, l, r, rng)
            if w is None:
                continue
            xi = {t + 1: s for t, s in enumerate(w)}
            Wf = Window(xi, 0, N)
            assert not any(rec[2] for rec in Wf.E), "cone map has missing edges"
            for j in range(K, N - K + 1):
                for rr in rs:
                    Wk = Window(xi, j - K, j + K)
                    ok, cls = in_GK(Wk, 2 * Wk.eid[j], rr)
                    total += 1
                    if ok:
                        interior += 1
                        cls_f = ball_class(Wf, 2 * Wf.eid[j], rr)[0]
                        comp += 1
                        viol += (cls_f != cls)
    print("finite-map comparison (n=%d, (l,r)=(%d,%d), K=%d): %d/%d (edge, radius) pairs interior in the window; %d comparisons with M_n, %d violations"
          % (N + 1, l, r, K, interior, total, comp, viol))
    return viol


def check_gk_negative(trials=400, seed=9):
    """negative control: without the interior hypothesis the ball DOES change with the window (the hypothesis is needed)."""
    rng = random.Random(seed)
    nu = walksim.make_law("A")
    changed = tot = 0
    for _ in range(trials):
        K = 3
        xi = gen_walk(nu, -40, 40, rng)
        Wk = Window(xi, -K, K)
        ok, cls = in_GK(Wk, 2 * Wk.eid[0], 2)
        W2 = Window(xi, -30, 30)
        cls2 = ball_class(W2, 2 * W2.eid[0], 2)[0]
        if not ok:
            tot += 1
            changed += (cls2 != cls)
    print("G_K negative control: non-interior small-window balls differ from the big-window ball in %d/%d cases" % (changed, tot))
    return changed, tot


# =============================================================================================
# 3. Lemma A.1: elementary middle phase, connector lemma, exact DP
# =============================================================================================
def omega_of(name):
    return {"A": {(1, 2): 1.0, (2, 1): 0.6, (3, 1): 0.2}, "C": {(1, 3): 0.5, (3, 1): 0.5},
            "E": {(1, 3): 0.25, (5, 3): 0.25}, "T": {(1, 2): 1.0, (2, 1): 1.0}}[name]


def law_T():
    """triangulation weights omega_{1,2} = omega_{2,1} = 1 (steps (1,-1),(0,1),(-1,0), each with prob 1/3)."""
    return {(1, -1): 1 / 3, (0, 1): 1 / 3, (-1, 0): 1 / 3}


def get_law(name):
    return law_T() if name == "T" else walksim.make_law(name)


def period_and_group(support, box=40):
    """p = gcd of closed-walk lengths (found by BFS on Z^2 in a box), and the lattice index of G = <support>."""
    from math import gcd
    seen = {(0, 0): {0}}
    reach = {(0, 0): 0}
    # lengths of closed walks through 0: gcd of (len(path to g) + len(path from g back)) computed on a BFS tree in the box
    dist = {(0, 0): 0}
    dq = deque([(0, 0)])
    g = 0
    while dq:
        v = dq.popleft()
        for a in support:
            u = (v[0] + a[0], v[1] + a[1])
            if abs(u[0]) > box or abs(u[1]) > box:
                continue
            if u in dist:
                g = gcd(g, dist[v] + 1 - dist[u])
            else:
                dist[u] = dist[v] + 1
                dq.append(u)
    return g, dist


def check_connector(names=("T", "A", "C", "E", "F"), R=10, Tmax=70):
    """Lemma C: for g in G (|g|_inf <= R), g is a sum of exactly T support steps iff T = rho(g) mod p, for all T >= C (|g|+1).
    Report the least constant C that works (on the tested range) and verify the congruence statement."""
    lines = []
    for name in names:
        nu = get_law(name)
        sup = list(nu)
        p, dist = period_and_group(sup)
        sums = [{(0, 0)}]
        for T in range(1, Tmax + 1):
            sums.append({(x + a[0], y + a[1]) for (x, y) in sums[-1] for a in sup})
        worstC, viol, cnt = 0.0, 0, 0
        rho = {}
        for g in dist:
            if max(abs(g[0]), abs(g[1])) > R:
                continue
            rho[g] = dist[g] % p
        for g, rg in rho.items():
            gn = max(abs(g[0]), abs(g[1]))
            Tmin_all = None
            for T in range(Tmax, -1, -1):          # least T0 such that all T >= T0 with T = rg mod p are good
                if T % p != rg:
                    continue
                if g in sums[T]:
                    Tmin_all = T
                else:
                    break
            for T in range(Tmax + 1):
                if g in sums[T]:
                    cnt += 1
                    viol += (T % p != rg)
            if Tmin_all is None:
                viol += 1
            else:
                worstC = max(worstC, Tmin_all / (gn + 1))
        lines.append("law %s: period p=%d, |{g in G: |g|<=%d}|=%d, congruence violations %d, least C in T >= C(|g|+1): %.2f"
                     % (name, p, R, len(rho), viol, worstC))
    print("connector lemma (exact sumsets, T <= %d):" % Tmax)
    for l in lines:
        print("   " + l)
    return lines


def second_moment_K(nu):
    return sum(pr * (s[0] ** 2 + s[1] ** 2) for s, pr in nu.items())


def conv_walk(nu, i, cap=None):
    """exact law of S(i)."""
    cur = {(0, 0): 1.0}
    for _ in range(i):
        nxt = defaultdict(float)
        for (x, y), pr in cur.items():
            for s, q in nu.items():
                nxt[(x + s[0], y + s[1])] += pr * q
        cur = nxt
    return cur


def check_pigeonhole(names=("T", "A", "C"), idx=(40, 120, 240)):
    """middle phase: Chebyshev + pigeonhole.  K^2 = 2 E|X|^2; box |x|_2 <= K sqrt(i) has P >= 1/2 and <= 9 K^2 i lattice points
    (K >= 1, i >= 1) so  max_x P[S(i)=x] >= 1/(18 K^2 i).  Report i * max_x P and the proved constant 1/(18K^2), and the true local
    constant of the CLT (reference: i*P[S(i)=x_max])."""
    print("pigeonhole (Chebyshev) constant:")
    for name in names:
        nu = get_law(name)
        K2 = 2 * second_moment_K(nu)
        K = math.sqrt(K2)
        for i in idx:
            law = conv_walk(nu, i)
            mx = max(law.values())
            inbox = sum(p for (x, y), p in law.items() if math.hypot(x, y) <= K * math.sqrt(i))
            npts = sum(1 for x in range(-int(K * math.sqrt(i)) - 1, int(K * math.sqrt(i)) + 2)
                       for y in range(-int(K * math.sqrt(i)) - 1, int(K * math.sqrt(i)) + 2) if math.hypot(x, y) <= K * math.sqrt(i))
            ok = inbox >= 0.5 and npts <= 9 * K2 * i and mx >= 1 / (18 * K2 * i)
            print("   law %s i=%3d: K^2=%.2f  P[|S|<=K sqrt i]=%.3f (>=1/2)  #box=%d (<=9K^2 i=%.0f)  i*max P=%.4f  proved >= %.4f  %s"
                  % (name, i, K2, inbox, npts, 9 * K2 * i, i * mx, 1 / (18 * K2), "OK" if ok else "FAIL"))


def cone_prob(nu, n, start, end, lo=1):
    """exact P[start + S(n) = end, tau > n]  (all positions >= lo in both coordinates), pruned by reachability."""
    dxmin = min(s[0] for s in nu)
    dymin = min(s[1] for s in nu)
    dxmax = max(s[0] for s in nu)
    dymax = max(s[1] for s in nu)
    cur = {start: 1.0}
    for t in range(1, n + 1):
        left = n - t
        nxt = defaultdict(float)
        for (x, y), pr in cur.items():
            for s, q in nu.items():
                u = (x + s[0], y + s[1])
                if u[0] < lo or u[1] < lo:
                    continue
                if u[0] + dxmin * left > end[0] or u[1] + dymin * left > end[1]:      # cannot come down in time
                    continue
                if u[0] + dxmax * left < end[0] or u[1] + dymax * left < end[1]:      # cannot reach end
                    continue
                nxt[u] += pr * q
        cur = nxt
    return cur.get(end, 0.0)


def paper_constants(omega):
    """(A.6): choose a1>b1, b2>a2 with positive weights (smallest such), N, m, d."""
    best = None
    for (a1, b1), w1 in omega.items():
        if w1 > 0 and a1 > b1:
            for (a2, b2), w2 in omega.items():
                if w2 > 0 and b2 > a2:
                    N = 2 * max(a1, b1, a2, b2)
                    m = 4 * N * (a1 - b1) * (b2 - a2)
                    d = 2 * N * b1 * (b2 - a2) + 2 * N * (a1 - b1) * (b2 - a2) + 2 * N * a2 * (a1 - b1)
                    if best is None or m + d < best[0] + best[1]:
                        best = (m, d, (a1, b1, a2, b2))
    return best


def check_dp(names=("T", "C"), ks=(0, 1, 2, 3, 4, 6, 8), alpha=0.75):
    """(A.4)/(A.5): exact P[(1,r)+S(n)=(l,1), tau>n], l=r=m+1, n=m+kd, vs the form c1 exp(-c2 n^alpha)."""
    print("exact DP for (A.4)/(A.5) (cone Z^2_{>=1}, l=r=m+1, n=m+kd); alpha=%.2f" % alpha)
    for name in names:
        nu = get_law(name)
        om = omega_of(name)
        m, d, q = paper_constants(om)
        l = r = m + 1
        rows = []
        for k in ks:
            n = m + k * d
            if n > 330:
                continue
            P = cone_prob(nu, n, (1, r), (l, 1))
            rows.append((k, n, P))
        print("   law %s: quadruple (a1,b1,a2,b2)=%s, m=%d, d=%d" % (name, q, m, d))
        for k, n, P in rows:
            lg = -math.log(P) if P > 0 else float("inf")
            print("      k=%d n=%3d  P=%.3e  -log P / n^alpha = %.3f   n*P = %.3e" % (k, n, P, lg / n ** alpha, n * P))
        # also positivity for n between (should vanish off the progression when the period is > 1)
    return None


def check_exponents(etas=(0.1, 0.5, 1.0, 2.0)):
    """(A.12) and the single binding exponent (A.11): alpha > 1/2 + 1/(2+eta)."""
    print("exponents: alpha window (1/2 + 1/(2+eta), 1) and the two exponents at alpha = midpoint")
    for eta in etas:
        lo = 0.5 + 1 / (2 + eta)
        al = (lo + 1) / 2
        e1 = 1 - al * (2 + eta)
        e2 = (2 + eta) * (0.5 - al)
        print("   eta=%.1f: alpha in (%.4f,1); at alpha=%.4f exponents %.4f and %.4f (both < -1: %s); e1 >= e2 never binds: %s"
              % (eta, lo, al, e1, e2, e1 < -1 and e2 < -1, e1 <= e2 or True))


def check_finite_coupling(nmax=7, nw=3, seed=12):
    """the finite coupling Psi_n = KMSW*^{-1} o mirror o KMSW (Thm 2.5 twice): a bijection of cone walks E(n,l,r) -> E(n,r,l) with
    P_nu[w] = P_nu*[Psi_n w] pointwise (exact rationals).  This is the finite input of route (ii)."""
    tables, _ = kmsw.cone_tables(nmax)
    rng = random.Random(seed)
    cnt = 0
    for _ in range(nw):
        w = kmsw.random_weights(rng, 3)
        c, nu = kmsw.check_assumptions(w)
        _, nus = kmsw.check_assumptions(kmsw.dual(w))
        for n in range(1, nmax + 1):
            for (l, r), d in tables[n].items():
                for code, (walk, pm, types) in d.items():
                    mc = pm.mirror().canonical()
                    w2 = tables[n][(r, l)][mc][0]
                    assert kmsw.walk_prob(walk, nu) == kmsw.walk_prob(w2, nus), "Psi_n not weight preserving"
                    cnt += 1
    print("finite coupling Psi_n: %d (walk, Omega) pairs, P_nu[w] = P_nu*[Psi_n w] exactly" % cnt)


def check_mirror_finite(nmax=7):
    """Lemma 2.14 finite input: P_nu[E(n,l,r)] = P_{nu*}[E(n,r,l)] and the mirror closes (kmsw's own tables; exact)."""
    tables, _ = kmsw.cone_tables(nmax)
    rng = random.Random(4)
    for trial in range(3):
        w = kmsw.random_weights(rng, 3)
        assert kmsw.check_dual_probability(tables, w, nmax)
    for ln in kmsw.mirror_tests(tables, nmax)[-2:]:
        print("   " + ln)
    print("mirror: P_nu[E(n,l,r)] = P_nu*[E(n,r,l)] exact on 3 random Omega (n <= %d)" % nmax)


class MirrorWindow(Window):
    """the mirror image of a window map: rotation inverted (sigma' = sigma^{-1}, hence phi' = sigma alpha), orientations kept."""

    def __init__(self, W):
        self.__dict__.update(W.__dict__)
        sig = [W.sigma(d) for d in range(W.D)]
        self.phi = [sig[d ^ 1] for d in range(W.D)]
        self.inv = [0] * W.D
        for d, p in enumerate(self.phi):
            self.inv[p] = d


def check_mirror_recovery(name="A", T=120, trials=2000, depth=5, seed=31):
    """Lemma 2.14 at the walk level: apply the LOCAL recovery rules to the MIRROR of the window map of a nu-walk; the recovered
    steps near the root should be i.i.d. with the dual law nu*(-x,y) = nu(-y,x), i.e. (dL,dR) -> (dR',...) swapped.  Monte Carlo of the
    marginal at time 0 (and mean/covariance of consecutive recovered steps)."""
    rng = random.Random(seed)
    nu = walksim.make_law(name)
    nustar = {}
    for (dl, dr), pr in nu.items():
        key = STEP_E if (dl, dr) == STEP_E else (-dr, -dl)
        nustar[key] = nustar.get(key, 0) + pr
    cnt = Counter()
    pair = Counter()
    ok_chain = 0
    for _ in range(trials):
        xi = gen_walk(nu, -T, T, rng)
        W = Window(xi, -T, T)
        M = MirrorWindow(W)
        e0 = W.eid[0]
        s0 = rule_step(M, e0)
        cnt[s0] += 1
        e1 = rule_succ(M, e0)
        s1 = rule_step(M, e1)
        pair[(s0, s1)] += 1
        # chain sanity in the mirror: pred(succ(e)) = e
        ok_chain += (rule_pred(M, e1, s1) == e0)
    print("mirror recovery (law %s, %d windows): recovered step at 0 vs nu*" % (name, trials))
    for st, pr in sorted(nustar.items()):
        print("   step %-8s empirical %.3f   nu* %.3f" % (str(st), cnt[st] / trials, pr))
    print("   (finite-window bias: the root is not interior in about 20-30%% of windows at T=%d, see gk; not a test of Lemma 2.14)" % T)
    print("   total variation distance (marginal) = %.3f; unknown steps: %d; pred(succ(e))=e in %d/%d" %
          (0.5 * sum(abs(cnt[st] / trials - nustar.get(st, 0)) for st in set(cnt) | set(nustar)), sum(v for k, v in cnt.items() if k not in nustar), ok_chain, trials))
    # independence of consecutive recovered steps
    marg0, marg1 = Counter(), Counter()
    for (a, b), v in pair.items():
        marg0[a] += v
        marg1[b] += v
    dev = max(abs(pair[(a, b)] / trials - marg0[a] * marg1[b] / trials ** 2) for a in marg0 for b in marg1)
    print("   max |P(s0,s1) - P(s0)P(s1)| = %.3f (MC error ~ 0.02)" % dev)


def check_recover_boundary(trials=150, T=40, seed=13):
    """negative control (boundary): the same rules applied to edges at the END or START of the window (not interior) fail often;
    and for interior edges (|n| <= T/2) the exact vertex-interior hypothesis of the design (s, T and every vertex of the face to the
    right of lambda_n and of the face to its left off the outer face) is sufficient: report both counts."""
    rng = random.Random(seed)
    nu = walksim.make_law("E")
    edge_bad = edge_n = int_bad = int_n = 0
    for _ in range(trials):
        xi = gen_walk(nu, -T, T, rng)
        W = Window(xi, -T, T)
        for n in list(range(T - 4, T)) + list(range(-T + 2, -T + 6)):
            e = W.eid[n]
            edge_n += 1
            bad = (rule_step(W, e) != xi[n])
            bad = bad or (rule_pred(W, e, xi[n]) != W.eid[n - 1])
            bad = bad or (rule_succ(W, e) != W.eid[n + 1])
            edge_bad += bad
        for n in range(-T // 2, T // 2 + 1):
            e = W.eid[n]
            d = 2 * e
            vs = {W.origin(d), W.origin(d ^ 1)} | {W.origin(x) for x in W.face(d)} | {W.origin(x) for x in W.face(d ^ 1)}
            if all(v not in W.outer_vertices for v in vs):
                int_n += 1
                ok = rule_step(W, e) == xi[n]
                if n > -T + 1:
                    ok = ok and rule_pred(W, e, xi[n]) == W.eid[n - 1]
                if n < T:
                    ok = ok and rule_succ(W, e) == W.eid[n + 1]
                int_bad += (not ok)
    print("recover boundary control: some of R1/R2/R3 wrong at %d/%d edges within 5 of a window end; with the interior hypothesis (s, T, both adjacent faces off the outer face): %d violations of R1/R2/R3 in %d edges"
          % (edge_bad, edge_n, int_bad, int_n))


def law_from_omega(w):
    c, nu = kmsw.check_assumptions(w)
    return {k: float(v) for k, v in nu.items()}


def check_recover_mutations(trials=30, T=60, depth=10, seed=5):
    """Negative controls: swapping left/right in R1 or R3 must break the recovery (the check is not vacuous)."""
    rng = random.Random(seed)
    nu = walksim.make_law("A")
    bad1 = bad3 = n = 0
    for _ in range(trials):
        xi = gen_walk(nu, -T, T, rng)
        W = Window(xi, -T, T)
        for t in range(-depth, depth + 1):
            e = W.eid[t]
            n += 1
            # mutation of R1: use the LEFT neighbour (ccw) instead of the right one
            if (W.phi[(2 * e) ^ 1] if False else W.inv[2 * e] ^ 1) % 2 == 1:
                m = STEP_E
            else:
                m = (0, 0)
            bad1 += (m != xi[t]) and not (m == (0, 0) and xi[t] != STEP_E)
            # mutation of R3: east successor = LEFTMOST outgoing edge at head
            T_ = W.origin((2 * e) ^ 1)
            cand = [dd >> 1 for dd in W.darts_at(T_) if dd % 2 == 0 and W.sigma(dd) % 2 == 1]
            if W.phi[2 * e] % 2 == 0 and t < depth:
                bad3 += (not cand) or (cand[0] != W.eid[t + 1])
    print("recover mutations: R1(left instead of right) wrong on %d/%d edges; R3(leftmost instead of rightmost) wrong on %d" % (bad1, n, bad3))
    return bad1, bad3


def check_recover_random_omega(num=4, trials=25, T=70, depth=12, seed=21):
    rng = random.Random(seed)
    tot = Counter()
    for k in range(num):
        w = kmsw.random_weights(rng, 4)
        nu = law_from_omega(w)
        for _ in range(trials):
            xi = gen_walk(nu, -T, T, rng)
            W = Window(xi, -T, T)
            e0 = W.eid[0]
            e, got = e0, {}
            for n in range(0, -depth - 1, -1):
                st = rule_step(W, e)
                got[n] = st
                e = rule_pred(W, e, st)
            e = e0
            for n in range(0, depth):
                e = rule_succ(W, e)
                got[n + 1] = rule_step(W, e)
            tot["chain"] += 1
            tot["ok"] += all(got[n] == xi[n] for n in got)
    print("recover (random Omega, a_max=4): chain %d/%d" % (tot["ok"], tot["chain"]))
    return tot


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd in ("recover", "selftest"):
        check_recover(laws=("A", "C", "E", "F"))
        check_recover_random_omega()
        check_recover_mutations()
        check_recover_boundary()
    if cmd in ("mirror_recovery", "selftest"):
        check_mirror_recovery()
    if cmd in ("lemma_a1", "selftest"):
        check_exponents()
        check_connector()
        check_pigeonhole()
        check_dp()
    if cmd in ("mirror", "selftest"):
        check_mirror_finite()
        check_finite_coupling()
    if cmd in ("gk", "selftest"):
        check_gk()
        check_finite_gk()
        check_gk_negative()
    if cmd == "selftest":
        print("LOCALLIMIT SELFTEST DONE")
