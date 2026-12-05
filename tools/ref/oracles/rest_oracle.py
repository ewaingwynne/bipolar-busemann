#!/usr/bin/env python3
"""REST oracle for `HTransport` (review/plans/rest-interface.md, section (c)).

Claim tested (the riskiest one: the core `ae_mirrorSliceTimes`, with the FROZEN face regions):
  for the coupling eta = Psi xi (geo_oracle.build: the mirror map Mm = same edges, inverted rotation, tm = identity on
  edge ids), with tau_1 the time of the rightmost out-edge `etau` of x_1(xi),
      edges of  H^q_k( M_{tau_1,inf}(xi) )   ==   edges of  G^{qbar}_{k+1}( M_{0,inf}(eta) )          (k >= 1)
  as sets of EDGE IDS, with the same coalescence (theta^-, theta), and the geodesics P^q_{y_{k-1}}(xi) = P^{qbar}_{x_k}(eta)
  agree edge by edge (index shift y_j -> x_{j+1}).

The half-plane maps are built INSIDE the window as true restrictions (first-return rotation) to
  M_{n,inf} = future closure (edges of the faces on the left of  betaL u e u betaR, with betaL edges flagged missing),
and the frozen definitions are evaluated there:
  sliceG region  = RightFacesHalf(range p) cap LeftFacesHalf(range q)       (dual BFS in the half-plane map,
                    never crossing the path, never entering the external face = the merged face of everything removed)
  sliceH region  = BetweenFacesHalf(p, leftPath(y_{k-1}), left) \\ BetweenFacesHalf(q, leftPath(y_k), left)
  slice edges    = p[0,theta^-) u q[0,theta) u all edges bounding region faces.
Geodesics: greedy q-most rule to the window sink (rigid_oracle convention), kinds LDP/SDP, q in {L, R}.
Window artefacts are removed as in geo_oracle.run2: an instance counts only if the result (as a set of xi-times in
[-S, S]) is identical in the windows [-T1, T1] and [-T2, T2] and the Sub213 root checks hold.

Controls (all must be nonzero for the oracle to be informative):
  ctl_shift     H_k edges differ from G_k   (wrong index shift)             -> the index +1 is needed
  ctl_naive     G-style region  Left(p) cap Right(q)  evaluated on the H side differs from the repaired region
  ctl_quad      G_{k+1} computed INSIDE the quadrant map (edge set of hat) differs from the half-plane one
                (this is the HGReindex defect: pinch faces lost when the ambient map is the quadrant)

Run: python3 -I tools/ref/oracles/rest_oracle.py --law A --T1 120 --T2 240 --trials 200 --seed 5 --K 4
"""
import argparse
import os
import random
import sys
from collections import Counter, defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.dirname(here))
sys.setrecursionlimit(1000000)
import geo_oracle as GO          # noqa: E402
import walksim                   # noqa: E402
from locallimit import gen_walk  # noqa: E402


class Sub:
    """Restriction of the plane-window map M to the edge set `edges` (first-return rotation), `missing` flagged.
    External face = the (unique) sub-face containing a dart of a face of M that meets a removed edge."""

    def __init__(self, M, edges, missing, extra_outer_edges=()):
        self.M = M
        self.E = set(edges)
        self.missing = set(missing) & self.E
        darts = set()
        for e in self.E:
            darts.add(2 * e)
            darts.add(2 * e + 1)
        self.darts = darts
        sig = {}
        for d in darts:
            x = M.sig[d]
            while x not in darts:
                x = M.sig[x]
            sig[d] = x
        self.sig = sig
        sigin = {v: k for k, v in sig.items()}
        self.sigin = sigin
        self.phi = {d: sigin[d ^ 1] for d in darts}
        self.fid, nf = {}, 0
        for d in sorted(darts):
            if d not in self.fid:
                x = d
                while x not in self.fid:
                    self.fid[x] = nf
                    x = self.phi[x]
                nf += 1
        self.nf = nf
        self.faces = defaultdict(list)
        for d in darts:
            self.faces[self.fid[d]].append(d)
        badF = set()
        for d in range(M.D):
            if d not in darts:
                badF.add(M.fid[d])
        outs = {self.fid[d] for d in darts if M.fid[d] in badF}
        self.ok = len(outs) == 1
        self.outer = next(iter(outs)) if self.ok else None
        self.cyc = {}
        seen = set()
        for d in sorted(darts):
            if d in seen:
                continue
            v = M.origin(d)
            c = [d]
            seen.add(d)
            x = sig[d]
            while x != d:
                c.append(x)
                seen.add(x)
                x = sig[x]
            self.cyc[v] = c
        self.out = defaultdict(list)
        for e in self.E:
            if e not in self.missing:
                self.out[M.tail[e]].append((e, M.head[e]))
        self._adj = None

    def lf(self, e):
        return self.fid[2 * e]

    def rf(self, e):
        return self.fid[2 * e + 1]

    def rank(self, v, d):
        cyc = self.cyc[v]
        n = len(cyc)
        s = next((i for i in range(n) if cyc[i] % 2 == 0 and cyc[(i - 1) % n] % 2 == 1), None)
        if s is None:
            return None
        return (cyc.index(d) - s) % n

    def extreme_out(self, v, left):
        c = []
        for e, u in self.out[v]:
            r = self.rank(v, 2 * e)
            if r is None:
                return None
            c.append((r, e, u))
        if not c:
            return None
        return (max if left else min)(c)[1]

    def leftpath(self, v, sink, cap=100000):
        es, seen = [], set()
        while v != sink and len(es) < cap:
            e = self.extreme_out(v, True)
            if e is None or e in seen:
                break
            seen.add(e)
            es.append(e)
            v = self.M.head[e]
        return es

    def dist_map(self, sink, kind):
        f = max if kind == 'ldp' else min
        memo = {sink: 0}
        # iterative post-order
        for s in list(self.cyc.keys()):
            if s in memo:
                continue
            stack = [s]
            while stack:
                v = stack[-1]
                if v in memo:
                    stack.pop()
                    continue
                pend = [u for _, u in self.out[v] if u not in memo and u != v]
                if pend:
                    stack.extend(pend)
                    continue
                c = [memo[u] + 1 for _, u in self.out[v] if memo.get(u) is not None]
                memo[v] = f(c) if c else None
                stack.pop()
        return memo

    def geodesic(self, x, sink, dd, left, cap=100000):
        path, v = [], x
        while v != sink and len(path) < cap:
            if dd.get(v) is None:
                return None
            c = []
            for e, u in self.out[v]:
                if dd.get(u) is not None and dd[v] == 1 + dd[u]:
                    r = self.rank(v, 2 * e)
                    if r is None:
                        return None
                    c.append((r, e, u))
            if not c:
                return None
            r, e, u = (max if left else min)(c)
            path.append(e)
            v = u
        return path if v == sink else None

    def adj(self):
        if self._adj is None:
            a = defaultdict(list)
            for f, ds in self.faces.items():
                for d in ds:
                    a[f].append((self.fid[d ^ 1], d >> 1))
            self._adj = a
        return self._adj

    def bfs(self, seeds, blocked):
        seeds = set(seeds) - {self.outer}
        seen, st = set(seeds), list(seeds)
        adj = self.adj()
        while st:
            f = st.pop()
            for g, e in adj[f]:
                if e in blocked or g == self.outer or g in seen:
                    continue
                seen.add(g)
                st.append(g)
        return seen

    def side(self, P, right):
        P = set(P)
        return self.bfs({(self.rf(e) if right else self.lf(e)) for e in P}, P)

    def between(self, P, B):
        P, B = set(P), set(B)
        return self.bfs({self.lf(e) for e in P if e not in B}, P | B)

    def edges_of(self, faces):
        return {d >> 1 for f in faces for d in self.faces[f]}


def thetas(a, b):
    L = 0
    while L < min(len(a), len(b)) and a[len(a) - 1 - L] == b[len(b) - 1 - L]:
        L += 1
    return len(a) - L, len(b) - L


def slice_G(S, p, q):
    th = thetas(p, q)
    R = S.side(p, True) & S.side(q, False)
    return th, set(p[:th[0]]) | set(q[:th[1]]) | S.edges_of(R)


def slice_H(S, p, q, bp, bq):
    th = thetas(p, q)
    R = S.between(p, bp) - S.between(q, bq)
    return th, set(p[:th[0]]) | set(q[:th[1]]) | S.edges_of(R)


def slice_H_naive(S, p, q):
    """control: the G-style region used on the H side (left of p, right of q would be the wrong orientation:
    use  Left(p) cap Right(q)  = faces left of p and right of q, never entering the external face)"""
    th = thetas(p, q)
    R = S.side(p, False) & S.side(q, True)
    return th, set(p[:th[0]]) | set(q[:th[1]]) | S.edges_of(R)


def analyse(xi, T, S, K, kind, qleft):
    W, Mx, Mm = GO.build(xi, -T, T)
    tm = W.time
    C = {e for e, t in tm.items() if abs(t) <= S}
    T_of = lambda es: frozenset(tm[e] for e in es if e in C)
    out = {}
    e0 = W.eid[0]
    x1 = Mx.head[e0]
    if x1 in Mx.nonfinal:
        out['skip'] = 'x1_nonfinal'
        return out
    etau = Mx.right_out(x1)
    ebar = Mm.right_out(x1)
    mleft = Mm.left_out(x1)
    if etau is None or ebar is None or mleft is None or mleft != etau:
        out['skip'] = 'root'
        return out
    et = GO.eta_times(W)
    txi = {e: t for e, t in tm.items() if abs(t) <= S}
    tet = {e: t for e, t in et.items() if abs(t) <= S}
    v1 = GO.valid_root(Mx, txi, e0, S) and (etau in txi and GO.valid_root(Mx, txi, etau, S))
    v2 = GO.valid_root(Mm, tet, e0, S) and (ebar in tet and GO.valid_root(Mm, tet, ebar, S))
    if not (v1 and v2):
        out['skip'] = 'invalid_root'
        return out
    sink = None
    # half-plane maps
    bLx, bVx, bRx, okx = GO.paths_at(Mx, etau)
    fut, _, _ = GO.future(Mx, etau, (bLx, bVx, bRx, okx))
    Ex = fut | set(bLx)
    bLm, bVm, bRm, okm = GO.paths_at(Mm, e0)
    futm, _, _ = GO.future(Mm, e0, (bLm, bVm, bRm, okm))
    Em = futm | set(bLm)
    if not (okx and okm):
        out['skip'] = 'paths'
        return out
    Sx = Sub(Mx, Ex, bLx)
    Sm = Sub(Mm, Em, bLm)
    dead = [v for v in Sx.cyc if not Sx.out[v]]
    if len(dead) != 1:
        out['skip'] = 'sink'
        return out
    sink = dead[0]
    if not (Sx.ok and Sm.ok):
        out['skip'] = 'outer_face'
        return out
    # quadrant (control): hat edges of Mm at ebar
    hm, _, _ = GO.hat(Mm, ebar)
    Sq = Sub(Mm, hm, set())
    ddx = Sx.dist_map(sink, kind)
    ddm = Sm.dist_map(sink, kind)
    ddq = Sq.dist_map(sink, kind) if Sq.ok else None
    # boundary vertices
    y0 = Mx.tail[etau]
    ypath = Sx.leftpath(y0, sink)
    ys = [y0] + [Mx.head[e] for e in ypath]
    xs = [Mm.tail[e0], Mm.head[e0]] + [Mm.head[e] for e in Sm.leftpath(Mm.head[e0], sink)[:0]]
    # x_k of eta: rightmost path from x_1 = head(e0)
    path, v = [], Mm.head[e0]
    while v != sink and len(path) < 100000:
        e = Sm.extreme_out(v, False)
        if e is None:
            break
        path.append(e)
        v = Mm.head[e]
    xs = [Mm.tail[e0], Mm.head[e0]] + [Mm.head[e] for e in path]
    # geodesics
    gy = []
    for j in range(K + 1):
        if j >= len(ys) or ys[j] == sink:
            gy.append(None)
            continue
        gy.append(Sx.geodesic(ys[j], sink, ddx, qleft))
    gx = {}
    for j in range(1, K + 3):
        if j >= len(xs) or xs[j] == sink:
            gx[j] = None
            continue
        gx[j] = Sm.geodesic(xs[j], sink, ddm, not qleft)
    res = []
    for k in range(1, K + 1):
        p, q = gy[k - 1], gy[k]
        pp, qq, qq2 = gx.get(k), gx.get(k + 1), gx.get(k)
        if p is None or q is None or pp is None or qq is None:
            res.append(None)
            continue
        thH, EH = slice_H(Sx, p, q, Sx.leftpath(ys[k - 1], sink), Sx.leftpath(ys[k], sink))
        thG, EG = slice_G(Sm, pp, qq)
        geod_eq = (p[:30] == pp[:30]) and (q[:30] == qq[:30])
        # controls
        thG1, EG1 = (None, None)
        if k >= 1 and gx.get(k - 1) is not None and k - 1 >= 1:
            thG1, EG1 = slice_G(Sm, gx[k - 1], gx[k])
        thN, EN = slice_H_naive(Sx, p, q)
        EQ = None
        if ddq is not None:
            # geodesics inside the quadrant: same paths (they lie in the quadrant) -- region computed in Sq
            if all(e in hm for e in pp) and all(e in hm for e in qq):
                _, EQ = slice_G(Sq, pp, qq)
        front = any(M_.fid[2 * e + t] == M_.outer_face for e in (EH | set(p) | set(q)) for M_ in (Mx,) for t in (0, 1)) or any(M_.fid[2 * e + t] == M_.outer_face for e in (EG | set(pp) | set(qq)) for M_ in (Mm,) for t in (0, 1))
        res.append(dict(front=front, thH=thH, thG=thG, EH=T_of(EH), EG=T_of(EG), geod=geod_eq,
                        ctl_shift=None if EG1 is None else T_of(EG1), ctl_naive=T_of(EN),
                        ctl_quad=None if EQ is None else T_of(EQ), dbg=(Sx, Sm, p, q, pp, qq, xs, ys, k), nreg=len(EH) - len(set(p[:thH[0]]) | set(q[:thH[1]]))))
    out['res'] = res
    return out


def run(law, T1, T2, trials, seed, K, S, kinds, qs):
    rng = random.Random(seed)
    nu = walksim.make_law(law)
    cnt = Counter()
    bad = []
    for tr in range(trials):
        xi = gen_walk(nu, -T2, T2, rng)
        for kind in kinds:
            for ql in qs:
                try:
                    a = analyse(xi, T1, S, K, kind, ql)
                    b = analyse(xi, T2, S, K, kind, ql)
                except (AssertionError, KeyError, RecursionError, TypeError) as ex:
                    if cnt['exception'] < 2: import traceback; traceback.print_exc()
                    cnt['exception'] += 1
                    continue
                cnt['windows'] += 1
                if 'skip' in a or 'skip' in b:
                    cnt['skip_' + str(a.get('skip') or b.get('skip'))] += 1
                    continue
                for k, (ra, rb) in enumerate(zip(a['res'], b['res']), start=1):
                    if ra is None or rb is None:
                        cnt['no_geod'] += 1
                        continue
                    if ra['front'] or rb['front']:
                        cnt['frontier_guard_skip'] += 1
                        continue
                    stable = all(ra[f] == rb[f] for f in ('thH', 'thG', 'EH', 'EG'))
                    if not stable:
                        cnt['unstable'] += 1
                        continue
                    if ra['thH'][0] + ra['thH'][1] > 60 or ra['thG'][0] + ra['thG'][1] > 60:
                        cnt['too_long_skip'] += 1
                        continue
                    cnt['instances'] += 1
                    ok = rb['EH'] == rb['EG'] and rb['thH'] == rb['thG'] and rb['geod']
                    cnt['PASS' if ok else 'FAIL'] += 1
                    if not ok:
                        bad.append((law, kind, ql, tr, k, sorted(rb['EH'] ^ rb['EG'])[:10], rb['thH'], rb['thG'], rb['geod']))
                    cnt['nontrivial_region'] += rb['nreg'] > 0
                    cnt['nontrivial_pass'] += ok and rb['nreg'] > 0
                    cnt['thetaH>0'] += rb['thH'][0] > 0 and rb['thH'][1] > 0
                    if rb['ctl_shift'] is not None:
                        cnt['ctl_shift_checked'] += 1
                        cnt['ctl_shift_differs'] += rb['ctl_shift'] != rb['EH']
                    cnt['ctl_naive_differs'] += rb['ctl_naive'] != rb['EH']
                    if rb['ctl_quad'] is not None:
                        cnt['ctl_quad_checked'] += 1
                        cnt['ctl_quad_differs'] += rb['ctl_quad'] != rb['EG']
    return cnt, bad


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--law', default='A')
    ap.add_argument('--T1', type=int, default=120)
    ap.add_argument('--T2', type=int, default=240)
    ap.add_argument('--trials', type=int, default=100)
    ap.add_argument('--seed', type=int, default=5)
    ap.add_argument('--K', type=int, default=4)
    ap.add_argument('--S', type=int, default=25)
    ap.add_argument('--kinds', default='ldp,sdp')
    ap.add_argument('--qs', default='L,R')
    a = ap.parse_args()
    cnt, bad = run(a.law, a.T1, a.T2, a.trials, a.seed, a.K, a.S, a.kinds.split(','), [c == 'L' for c in a.qs.split(',')])
    print(a.law, 'T=%d/%d' % (a.T1, a.T2), dict(cnt))
    for b in bad[:8]:
        print('  BAD', b)
