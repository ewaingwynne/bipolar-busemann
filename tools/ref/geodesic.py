#!/usr/bin/env python3
"""Reference checks for Sections 2.2-2.3 and Appendix A of Borga-Gwynne-Wang (S2 audit).

Pure Python 3 standard library; builds on tools/ref/kmsw.py (the finite KMSW model).
Run:   python3 -I tools/ref/geodesic.py selftest [--full] [--nmax K]
       (also run, with smaller parameters, from `python3 -I tools/ref/kmsw.py selftest`)

Contents
--------
(b) Lemma 2.19 (and Def 2.16, Lemma 2.18 inputs): for every bipolar map with <= N edges (all of M_{l,r}, from the
    KMSW cone tables) and XDP in {LDP, SDP}, side in {leftmost, rightmost}:
      * the geodesic of Def 2.16 is computed from the region definition ("every XDP geodesic lies weakly to the
        right of P", right region = closed union of the faces on the right of P) and compared with an
        independent local rule (greedy leftmost geodesic edge at each vertex);
      * the map is cut along P; the two pieces are checked to lie in the classes M^L_{l,h}, M^R_{h,r};
      * the pieces are glued back (identification of the right boundary of m^L with the left boundary of m^R)
        and the result must be isomorphic to m (Phi o Phi^{-1} = id);
      * conversely every pair (m^L, m^R) of the classes with s(m^L)+s(m^R)-h <= N is glued, the result is
        checked to be in M^h_{l,r} with P as its leftmost geodesic, and the number of glued maps is compared with
        the number of maps of M_{l,r} of XDP distance h (Phi is a bijection);
      * (2.19), (2.20), (2.21) are checked with exact rationals for random weights.
(a) Lemma 2.18 / (2.14)-(2.18): exact dynamic programme over the walk (e.g. S(N) steps) giving
    P[E(r), tau_r = s, L(tau_r) = l] and comparing it with sum_{m in M_{s,l,r}} c^s prod omega^f; interval for C_r.
(c) Lemma A.1: the deterministic step sequences (A.6)-(A.9).
(d) Lemma 2.13 / Remark 2.10 on finite windows, and the identification embedding m_{n,j} -> m_{n',j} (n' < n).
(e) E-cand-2: P[E(n,l,r)] -> 0 numerically (so c1 exp(-c2 n^{-alpha}) cannot be a lower bound).
"""
import os
import sys
import random
from fractions import Fraction
from collections import Counter, defaultdict

_here = os.path.dirname(os.path.abspath(__file__))
if _here not in sys.path:               # `python3 -I` removes the script directory from sys.path
    sys.path.insert(0, _here)
import kmsw                              # noqa: E402
from kmsw import PMap, perm_cycles, STEP_E   # noqa: E402

EL, ER = -1, -2          # the two halves of the external face (left of the geodesic / right of it)


# ---------------------------------------------------------------------------------------------
# Map information
# ---------------------------------------------------------------------------------------------
class Info:
    """Derived data of a bipolar map given as a PMap with fwd[d] == (d even).  Edge e has darts 2e (tail->head)
    and 2e+1.  UL / LR are the left / right boundary paths, listed from the source to the sink."""

    def __init__(self, pm):
        self.pm = pm
        D = pm.D()
        self.D = D
        self.ne = D // 2
        phi = pm.phi
        inv = [0] * D
        for d, p in enumerate(phi):
            inv[p] = d
        self.inv = inv
        self.sigma = [inv[d] ^ 1 for d in range(D)]
        self.vcyc = perm_cycles(self.sigma)
        self.vid = [0] * D
        for i, c in enumerate(self.vcyc):
            for d in c:
                self.vid[d] = i
        self.nv = len(self.vcyc)
        ne = self.ne
        self.tail = [self.vid[2 * e] for e in range(ne)]
        self.head = [self.vid[2 * e + 1] for e in range(ne)]
        # external cycle
        d0 = min(pm.outer)
        cyc = [d0]
        d = phi[d0]
        while d != d0:
            cyc.append(d)
            d = phi[d]
        assert set(cyc) == set(pm.outer), "outer set is not one phi-cycle"
        n = len(cyc)
        starts = [i for i in range(n) if cyc[i] % 2 == 0 and cyc[i - 1] % 2 == 1]
        assert len(starts) == 1, "external cycle is not (forward run)(backward run)"
        cyc = cyc[starts[0]:] + cyc[:starts[0]]
        k = 0
        while k < n and cyc[k] % 2 == 0:
            k += 1
        assert all(c % 2 == 1 for c in cyc[k:])
        self.ext = cyc
        self.UL = [d >> 1 for d in cyc[:k]]
        self.LR = [d >> 1 for d in reversed(cyc[k:])]
        self.ext_bwd = cyc[k:]              # backward darts, in cycle order (sink -> source)
        self.source = self.tail[self.UL[0]]
        self.sink = self.head[self.UL[-1]]
        assert self.source == self.tail[self.LR[0]] and self.sink == self.head[self.LR[-1]]
        self.out = defaultdict(list)
        self.inc = defaultdict(list)
        for e in range(ne):
            self.out[self.tail[e]].append(e)
            self.inc[self.head[e]].append(e)
        # face nodes: inner faces by cycle index, the external face split into EL (forward darts) / ER
        self.node = [0] * D
        fcs = perm_cycles(phi)
        self.nfaces = len(fcs)
        for i, c in enumerate(fcs):
            for d in c:
                self.node[d] = i
        for d in pm.outer:
            self.node[d] = EL if d % 2 == 0 else ER
        self._topo = None

    # Euler characteristic and acyclicity
    def euler(self):
        return self.nv - self.ne + self.nfaces

    def topo(self):
        if self._topo is None:
            indeg = [0] * self.nv
            for e in range(self.ne):
                indeg[self.head[e]] += 1
            stack = [v for v in range(self.nv) if indeg[v] == 0]
            order = []
            while stack:
                v = stack.pop()
                order.append(v)
                for e in self.out[v]:
                    w = self.head[e]
                    indeg[w] -= 1
                    if indeg[w] == 0:
                        stack.append(w)
            assert len(order) == self.nv, "directed cycle"
            self._topo = order
        return self._topo

    def check_bipolar(self):
        assert self.euler() == 2, "Euler characteristic"
        order = self.topo()
        srcs = [v for v in range(self.nv) if not self.inc[v]]
        snks = [v for v in range(self.nv) if not self.out[v]]
        assert srcs == [self.source] and snks == [self.sink], "not bipolar / poles off the external face"
        return True

    # -- XDP -------------------------------------------------------------------------------------
    def xdp(self, kind):
        """Return (h, Ds, Dt, geodesics) for kind in {'LDP','SDP'}; geodesics = tuple of edge tuples."""
        order = self.topo()
        pick = max if kind == "LDP" else min
        Ds = {self.source: 0}
        for v in order:
            if v in Ds:
                for e in self.out[v]:
                    w = self.head[e]
                    Ds[w] = Ds[v] + 1 if w not in Ds else pick(Ds[w], Ds[v] + 1)
        Dt = {self.sink: 0}
        for v in reversed(order):
            if v in Dt:
                for e in self.inc[v]:
                    u = self.tail[e]
                    Dt[u] = Dt[v] + 1 if u not in Dt else pick(Dt[u], Dt[v] + 1)
        h = Ds[self.sink]
        assert Dt[self.source] == h
        geods = []

        def dfs(v, path):
            if v == self.sink:
                geods.append(tuple(path))
                return
            for e in self.out[v]:
                w = self.head[e]
                if Ds[w] == Ds[v] + 1 and Ds[v] + 1 + Dt[w] == h:
                    path.append(e)
                    dfs(w, path)
                    path.pop()
        dfs(self.source, [])
        return h, Ds, Dt, tuple(geods)

    # -- rotation order of outgoing edges at a vertex, rightmost first --------------------------------
    def out_right_to_left(self, v):
        c = self.vcyc[v]
        n = len(c)
        outd = {d for d in c if d % 2 == 0}
        if not outd:
            return []
        if len(outd) == n:                    # the source: the gap is the external face
            start = 2 * self.LR[0]
            assert start in outd
        else:
            starts = [d for d in outd if self.inv_sigma(d) not in outd]
            assert len(starts) == 1, "outgoing darts not contiguous at a vertex"
            start = starts[0]
        res = [start >> 1]
        d = self.sigma[start]
        while d in outd and (d >> 1) != res[0]:
            res.append(d >> 1)
            d = self.sigma[d]
        assert len(res) == len(outd)
        return res                            # sigma moves to the left neighbour

    def inv_sigma(self, d):
        return self.pm.phi[d ^ 1]


# ---------------------------------------------------------------------------------------------
# Regions left / right of a path, leftmost geodesic by region definition and by greedy rule
# ---------------------------------------------------------------------------------------------
def classify(info, P):
    """Faces on the left / right of the directed path P (a source-to-sink path): returns (Lnodes, Rnodes)."""
    Pset = set(P)
    adj = defaultdict(list)
    for e in range(info.ne):
        if e in Pset:
            continue
        a, b = info.node[2 * e], info.node[2 * e + 1]
        adj[a].append(b)
        adj[b].append(a)

    def bfs(seeds):
        seen = set(seeds)
        stack = list(seeds)
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen
    Ln = bfs({info.node[2 * e] for e in P} | {EL})
    Rn = bfs({info.node[2 * e + 1] for e in P} | {ER})
    allnodes = set(range(info.nfaces)) | {EL, ER}
    # the external face cycle has an index in range(nfaces) that is not used as a node
    used = {info.node[d] for d in range(info.D)}
    assert not (Ln & Rn), "a face is on both sides of P"
    assert (Ln | Rn) == used, "a face is on neither side of P"
    return Ln, Rn


def region_edges(info, P, nodes):
    Pset = set(P)
    return {e for e in range(info.ne)
            if e in Pset or info.node[2 * e] in nodes or info.node[2 * e + 1] in nodes}


def extreme_geodesic_region(info, geods, side):
    """P such that every geodesic lies weakly to the right (side='left': P is leftmost) / left (side='right')
    of P, i.e. inside the closed region of faces on that side.  Returns the list of all such P."""
    res = []
    for P in geods:
        Ln, Rn = classify(info, P)
        reg = region_edges(info, P, Rn if side == "left" else Ln)
        if all(set(Q) <= reg for Q in geods):
            res.append(P)
    return res


def extreme_geodesic_greedy(info, kind, side):
    """Independent local rule: from the source, always take the leftmost (rightmost) outgoing edge that lies on
    some XDP geodesic."""
    h, Ds, Dt, geods = info.xdp(kind)
    v = info.source
    path = []
    while v != info.sink:
        order = info.out_right_to_left(v)           # rightmost -> leftmost
        good = [e for e in order if Ds.get(info.head[e]) == Ds[v] + 1 and Ds[v] + 1 + Dt[info.head[e]] == h]
        e = good[-1] if side == "left" else good[0]
        path.append(e)
        v = info.head[e]
    return tuple(path)


# ---------------------------------------------------------------------------------------------
# Cutting and gluing
# ---------------------------------------------------------------------------------------------
def _relabel(pm_phi_fn, kept, outer_cycle):
    """Build a PMap on the edges `kept` (sorted list) given phi for inner darts and the new outer cycle."""
    idx = {e: i for i, e in enumerate(kept)}
    D = 2 * len(kept)
    phi = [None] * D
    for e in kept:
        for d in (2 * e, 2 * e + 1):
            if d in pm_phi_fn:
                phi[2 * idx[e] + (d & 1)] = 2 * idx[pm_phi_fn[d] >> 1] + (pm_phi_fn[d] & 1)
    n = len(outer_cycle)
    for i, d in enumerate(outer_cycle):
        nxt = outer_cycle[(i + 1) % n]
        a = 2 * idx[d >> 1] + (d & 1)
        assert phi[a] is None, "dart assigned twice"
        phi[a] = 2 * idx[nxt >> 1] + (nxt & 1)
    assert all(x is not None for x in phi), "dart not assigned"
    outer = [2 * idx[d >> 1] + (d & 1) for d in outer_cycle]
    return PMap(phi, [d % 2 == 0 for d in range(D)], outer)


def cut(info, P):
    """Cut the bipolar map along its source-to-sink path P: returns (mL, mR) as PMaps."""
    Ln, Rn = classify(info, P)
    phi = info.pm.phi
    node = info.node
    Pset = set(P)
    ne = info.ne
    keptL = sorted(Pset | {e for e in range(ne) if node[2 * e] in Ln or node[2 * e + 1] in Ln})
    keptR = sorted(Pset | {e for e in range(ne) if node[2 * e] in Rn or node[2 * e + 1] in Rn})
    # left piece: inner left faces keep phi; outer cycle = forward UL darts, then backward darts of P reversed
    phiL = {}
    for e in keptL:
        for d in (2 * e, 2 * e + 1):
            if node[d] in Ln and node[d] != EL:
                phiL[d] = phi[d]
    outL = [2 * e for e in info.UL] + [2 * e + 1 for e in reversed(P)]
    mL = _relabel(phiL, keptL, outL)
    phiR = {}
    for e in keptR:
        for d in (2 * e, 2 * e + 1):
            if node[d] in Rn and node[d] != ER:
                phiR[d] = phi[d]
    outR = [2 * e for e in P] + list(info.ext_bwd)
    mR = _relabel(phiR, keptR, outR)
    return mL, mR


def glue(mL, mR):
    """Identify the right boundary of mL with the left boundary of mR (edge by edge, orientations respected)."""
    iL, iR = Info(mL), Info(mR)
    PL, PR = iL.LR, iR.UL
    assert len(PL) == len(PR), "boundary lengths differ"
    neL, neR = iL.ne, iR.ne
    emap = {}
    for a, b in zip(PR, PL):
        emap[a] = b
    nxt = neL
    for e in range(neR):
        if e not in emap:
            emap[e] = nxt
            nxt += 1
    ne = nxt

    def mapd(d):
        return 2 * emap[d >> 1] + (d & 1)
    phi = [None] * (2 * ne)
    for d in range(2 * neL):
        if d not in mL.outer:
            assert phi[d] is None
            phi[d] = mL.phi[d]
    for d in range(2 * neR):
        if d not in mR.outer:
            nd = mapd(d)
            assert phi[nd] is None, "dart assigned twice in glue"
            phi[nd] = mapd(mR.phi[d])
    cyc = [2 * e for e in iL.UL] + [mapd(d) for d in iR.ext_bwd]
    n = len(cyc)
    for i, d in enumerate(cyc):
        assert phi[d] is None, "outer dart assigned twice in glue"
        phi[d] = cyc[(i + 1) % n]
    assert all(x is not None for x in phi), "dart not assigned in glue"
    return PMap(phi, [d % 2 == 0 for d in range(2 * ne)], cyc)


def size_and_faces(pm):
    return pm.D() // 2, pm.face_types()


# ---------------------------------------------------------------------------------------------
# Lemma 2.19: exhaustive check on all maps with <= N edges
# ---------------------------------------------------------------------------------------------
def collect_maps(tables, N):
    out = []
    for n in range(1, N + 1):
        for (l, r), d in sorted(tables[n].items()):
            for code, (walk, pm, types) in d.items():
                out.append((n, l, r, code, pm, types))
    return out


def lemma219_check(tables, N, kind, side, weights=(), verbose=False):
    """Returns a stats dict; raises AssertionError on any violation."""
    stats = Counter()
    maps = collect_maps(tables, N)
    index = {}                     # canonical code -> (n, l, r)
    for (n, l, r, code, pm, types) in maps:
        index[code] = (n, l, r)
    ML = defaultdict(lambda: defaultdict(list))     # h -> size -> [(l, pm, types)]   (class of m^L)
    MR = defaultdict(lambda: defaultdict(list))
    Mh = Counter()                                  # (l, r, h) -> number of maps with XDP distance h
    for (n, l, r, code, pm, types) in maps:
        info = Info(pm)
        info.check_bipolar()
        h, Ds, Dt, geods = info.xdp(kind)
        stats["maps"] += 1
        Mh[(l, r, h)] += 1
        # --- Def 2.16: unique extreme geodesic by the region definition; compare with the greedy rule
        cand = extreme_geodesic_region(info, geods, side)
        assert len(cand) == 1, "number of %smost geodesics by region definition: %d" % (side, len(cand))
        P = cand[0]
        assert extreme_geodesic_greedy(info, kind, side) == P, "greedy rule and region definition disagree"
        stats["geodesic-unique"] += 1
        # --- cut
        mL, mR = cut(info, P)
        iL, iR = Info(mL), Info(mR)
        iL.check_bipolar()
        iR.check_bipolar()
        assert len(iL.UL) == l and len(iL.LR) == h, "m^L boundary lengths"
        assert len(iR.UL) == h and len(iR.LR) == r, "m^R boundary lengths"
        hL, _, _, gL = iL.xdp(kind)
        hR, _, _, gR = iR.xdp(kind)
        assert hL == h and hR == h, "XDP distance of the pieces"
        if side == "left":
            assert gL == (tuple(iL.LR),), "right boundary of m^L is not the unique geodesic"
            assert tuple(iR.UL) in gR, "left boundary of m^R is not a geodesic"
        else:
            assert tuple(iL.LR) in gL, "right boundary of m^L is not a geodesic"
            assert gR == (tuple(iR.UL),), "left boundary of m^R is not the unique geodesic"
        stats["pieces-in-classes"] += 1
        # --- (2.19), (2.20)
        sL, fL = size_and_faces(mL)
        sR, fR = size_and_faces(mR)
        assert n == sL + sR - h, "(2.19)"
        assert types == fL + fR, "(2.20)"
        stats["2.19-2.20"] += 1
        for (c, om) in weights:
            lhs = c ** n
            for ab, f in types.items():
                lhs *= om.get(ab, Fraction(0)) ** f
            rhs = c ** (-h)
            for (s_, f_) in ((sL, fL), (sR, fR)):
                t = c ** s_
                for ab, f in f_.items():
                    t *= om.get(ab, Fraction(0)) ** f
                rhs *= t
            assert lhs == rhs, "(2.21) weight identity"
            stats["2.21"] += 1
        # --- glue back
        g = glue(mL, mR)
        Info(g).check_bipolar()
        assert g.canonical() == code, "glue(cut(m)) is not isomorphic to m"
        stats["glue-cut=id"] += 1
        # --- register the pieces (they are maps of the tables) in the classes
        cl = mL.canonical()
        cr = mR.canonical()
        assert cl in index and cr in index, "a piece is not a bipolar map of the tables"
        assert index[cl][1:] == (l, h) and index[cr][1:] == (h, r)
    # --- classes of the pieces, from all maps of the tables (not only those arising as pieces)
    for (n, l, r, code, pm, types) in maps:
        info = Info(pm)
        h, Ds, Dt, geods = info.xdp(kind)
        if side == "left":
            if r == h and geods == (tuple(info.LR),):          # M^L_{l,r}: right boundary unique geodesic
                ML[r][n].append((l, pm, types))
            if l == h and tuple(info.UL) in geods:             # M^R_{l,r}: left boundary a geodesic
                MR[l][n].append((r, pm, types))
        else:
            if r == h and tuple(info.LR) in geods:             # right boundary a geodesic
                ML[r][n].append((l, pm, types))
            if l == h and geods == (tuple(info.UL),):          # left boundary the unique geodesic
                MR[l][n].append((r, pm, types))
    # --- Phi on all pairs with s(m^L)+s(m^R)-h <= N  is a bijection onto M^h_{l,r}, s <= N
    produced = Counter()
    seen = set()
    for h in ML:
        if h not in MR:
            continue
        for sL, Ls in ML[h].items():
            for sR, Rs in MR[h].items():
                if sL + sR - h > N:
                    continue
                for (l, pmL, tyL) in Ls:
                    for (r, pmR, tyR) in Rs:
                        g = glue(pmL, pmR)
                        gi = Info(g)
                        gi.check_bipolar()
                        code = g.canonical()
                        assert code in index and index[code][0] == sL + sR - h and index[code][1:] == (l, r), \
                            "glued map is not in M_{l,r} with the right size"
                        assert code not in seen, "Phi not injective"
                        seen.add(code)
                        hh, _, _, geods = gi.xdp(kind)
                        assert hh == h, "glued map has XDP distance != h"
                        cand = extreme_geodesic_region(gi, geods, side)
                        assert len(cand) == 1
                        mL2, mR2 = cut(gi, cand[0])
                        assert mL2.canonical() == pmL.canonical() and mR2.canonical() == pmR.canonical(), \
                            "cut(glue(mL, mR)) != (mL, mR): the extreme geodesic of the glued map is not the glue line"
                        produced[(l, r, h)] += 1
                        stats["pairs"] += 1
    assert produced == Mh, "Phi is not onto M^h_{l,r}: %r vs %r" % (
        {k: v for k, v in (produced - Mh).items()}, {k: v for k, v in (Mh - produced).items()})
    stats["classes"] = sum(1 for _ in Mh)
    return stats


# ---------------------------------------------------------------------------------------------
# Lemma 2.18: dynamic programme over the walk
# ---------------------------------------------------------------------------------------------
def lemma218_dp(w, r, T):
    """Exact evolution of the walk Z=(L,R), Z(0)=(0,0), steps with law nu (from Omega `w`), killed when L<0,
    absorbed with success at the first time R=-r.  Returns (succ, alive, fail) where succ[(s, l)] =
    P[tau_r = s, E(r), L(tau_r) = l] for s <= T, alive = mass still running after T steps, fail = mass killed
    by L<0 up to time T."""
    c = 1 / (1 + sum(w.values()))
    steps = [(STEP_E, c)] + [((-(b - 1), a - 1), c * v) for (a, b), v in w.items() if v != 0]
    cur = {(0, 0): Fraction(1)}
    succ = Counter()
    fail = Fraction(0)
    for t in range(1, T + 1):
        nxt = defaultdict(Fraction)
        for (L, R), p in cur.items():
            for (dl, dr), q in steps:
                L2, R2 = L + dl, R + dr
                if L2 < 0:
                    fail += p * q
                elif R2 == -r:
                    assert (dl, dr) == STEP_E
                    succ[(t, L2)] += p * q
                else:
                    nxt[(L2, R2)] += p * q
        cur = nxt
    alive = sum(cur.values(), Fraction(0))
    return succ, alive, fail


def lemma218_check(tables, w, r, nmax, T):
    c = 1 / (1 + sum(w.values()))
    succ, alive, fail = lemma218_dp(w, r, T)
    for s in range(1, nmax + 1):
        by_l = defaultdict(Fraction)
        for (l, rr), d in tables[s].items():
            if rr != r:
                continue
            for code, (walk, pm, types) in d.items():
                t = c ** s
                for ab, f in types.items():
                    t *= w.get(ab, Fraction(0)) ** f
                by_l[l] += t
        dp_l = {l: v for (ss, l), v in succ.items() if ss == s}
        assert {k: v for k, v in by_l.items() if v != 0} == {k: v for k, v in dp_l.items() if v != 0}, \
            "Lemma 2.18 numerators differ at s=%d, r=%d" % (s, r)
    total = sum(succ.values(), Fraction(0))
    # C_r = P[E(r)] lies in [total, total + alive]; fail >0 gives C_r <= 1 - fail < 1
    assert total > 0 and fail > 0 and total + alive + fail == 1
    return float(total), float(total + alive), float(fail)


# ---------------------------------------------------------------------------------------------
# P[E(n,l,r)] numerically (E-cand-2) -- floats
# ---------------------------------------------------------------------------------------------
def prob_E_series(w, l, r, nmax):
    """P[E(n,l,r)] for n = 1..nmax (floats) for the walk with weights w: walk of n-1 steps in [0,inf) x [-r+1,inf)
    ending at (l-1,-r+1)."""
    c = 1.0 / (1.0 + float(sum(w.values())))
    steps = [(STEP_E, c)] + [((-(b - 1), a - 1), c * float(v)) for (a, b), v in w.items() if v != 0]
    cur = {(0, r - 1): 1.0}              # shifted R' = R + r - 1 >= 0
    res = {}
    for n in range(1, nmax + 1):
        res[n] = cur.get((l - 1, 0), 0.0)
        nxt = defaultdict(float)
        for (L, R), p in cur.items():
            for (dl, dr), q in steps:
                L2, R2 = L + dl, R + dr
                if L2 >= 0 and R2 >= 0:
                    nxt[(L2, R2)] += p * q
        cur = nxt
    return res


# ---------------------------------------------------------------------------------------------
# Lemma A.1
# ---------------------------------------------------------------------------------------------
def a1_constants(a1, b1, a2, b2):
    assert a1 > b1 >= 1 and b2 > a2 >= 1
    N = 2 * max(a1, b1, a2, b2)
    m = 4 * N * (a1 - b1) * (b2 - a2)
    d = 2 * N * b1 * (b2 - a2) + 2 * N * (a1 - b1) * (b2 - a2) + 2 * N * a2 * (a1 - b1)
    return N, m, d


def _holds(k, m, d, al):
    """True iff k >= floor((m+kd)^al) for rational al = p/q (integer arithmetic): (k+1)^q > (m+kd)^p."""
    p, q = al.numerator, al.denominator
    return (k + 1) ** q > (m + k * d) ** p


def lemma_a1_check(a1, b1, a2, b2, kmax, alpha, nmax_alpha=40):
    """Check (A.4) for k = 0..kmax and the five-part strategy for (A.5), with step 3 realised by repeating the
    strategy (2).  Returns a dict of verified facts."""
    N, m, d = a1_constants(a1, b1, a2, b2)
    ell = r = m + 1
    A = [(1, -1)] * (b1 - 1) + [(-(b1 - 1), a1 - 1)]
    B = [(-(b2 - 1), a2 - 1)] + [(1, -1)] * (a2 - 1)
    assert len(A) == b1 and len(B) == a2
    assert (sum(s[0] for s in A), sum(s[1] for s in A)) == (0, a1 - b1)
    assert (sum(s[0] for s in B), sum(s[1] for s in B)) == (a2 - b2, 0)
    X = 2 * N * (a1 - b1) * (b2 - a2)
    assert m == 2 * X and m % 4 == 0 and m >= 8
    loop = A * (2 * N * (b2 - a2)) + [(1, -1)] * X + B * (2 * N * (a1 - b1))
    assert len(loop) == d and (sum(s[0] for s in loop), sum(s[1] for s in loop)) == (0, 0)

    def run(start, seq):
        x, y = start
        lo = (x, y)
        for dx, dy in seq:
            x, y = x + dx, y + dy
            lo = (min(lo[0], x), min(lo[1], y))
        return (x, y), lo
    res = {"N": N, "m": m, "d": d}
    # (A.4)
    for k in range(kmax + 1):
        seq = [(1, -1)] * X + loop * k + [(1, -1)] * X
        assert len(seq) == m + k * d
        end, lo = run((1, r), seq)
        assert end == (ell, 1) and lo[0] >= 1 and lo[1] >= 1, "(A.4) fails for k=%d" % k
    # (A.5)-strategy for explicit pairs (k, q) with q <= k (q plays the role of [n^alpha])
    q_ok = []
    for q in (0, 1, 2, 3, 5):
        for k in (q, q + 1, q + 7):
            n = m + k * d
            s1 = [(1, -1)] * X
            s2 = A * (2 * N * (b2 - a2) * q) + [(1, -1)] * (N * (a1 - b1) * (b2 - a2) * q)
            s3 = loop * (k - q)
            s4 = [(1, -1)] * (N * (a1 - b1) * (b2 - a2) * q) + B * (2 * N * (a1 - b1) * q)
            s5 = [(1, -1)] * X
            assert len(s2) == q * (2 * N * b1 * (b2 - a2) + N * (a1 - b1) * (b2 - a2)), "(A.7)"
            assert len(s4) == q * (N * (a1 - b1) * (b2 - a2) + 2 * N * a2 * (a1 - b1)), "(A.9)"
            assert len(s3) == n - m - q * d
            pos, lo = run((1, r), s1)
            assert pos == (m // 2 + 1, m // 2 + 1)
            pos, lo2 = run(pos, s2)
            assert pos == (m // 2 + 1 + q * (m // 4), m // 2 + 1 + q * (m // 4)), "(A.8)"
            z = pos
            pos3, lo3 = run(pos, s3)
            assert pos3 == z, "step 3 does not return to z"
            pos4, lo4 = run(z, s4)
            assert pos4 == (m // 2 + 1, m // 2 + 1), "step 4 does not land at (m/2+1, m/2+1)"
            endp, lo5 = run(pos4, s5)
            assert endp == (ell, 1)
            for lw in (lo, lo2, lo3, lo4, lo5):
                assert lw[0] >= 1 and lw[1] >= 1, "walk leaves Z^2_{>=1}"
            assert len(s1) + len(s2) + len(s3) + len(s4) + len(s5) == n
            # the random part (step 3) only needs room 2q: distance of z to the boundary
            assert min(z) - 1 >= 2 * q or q == 0
            q_ok.append((k, n, q))
    # smallest k with k >= [n^alpha], n = m + k d, for the given alpha (exact integer arithmetic on rational alpha)
    from fractions import Fraction as _F
    al = _F(alpha).limit_denominator(1000)
    lo_k, hi_k = 0, 1
    while not _holds(hi_k, m, d, al):
        hi_k *= 2
    lo_k = hi_k // 2
    while lo_k < hi_k:
        mid = (lo_k + hi_k) // 2
        if _holds(mid, m, d, al):
            hi_k = mid
        else:
            lo_k = mid + 1
    res["k_threshold"] = hi_k
    res["strategy_cases"] = len(q_ok)
    res["first_case"] = q_ok[0] if q_ok else None
    return res


def exponent_check(etas=(0.01, 0.1, 0.5, 1.0, 2.0, 5.0)):
    """(A.12): for alpha > 1/2 + 1/(2+eta) both exponents are < -1; for alpha just below the threshold the second fails."""
    out = []
    for eta in etas:
        a0 = 0.5 + 1.0 / (2 + eta)
        for dalpha, expect in ((+1e-6, True), (-1e-6, False)):
            al = a0 + dalpha
            e1 = 1 - al * (2 + eta)
            e2 = (2 + eta) * (0.5 - al)
            assert (e1 < -1 and e2 < -1) == expect, (eta, al, e1, e2)
        assert a0 < 1
        # the first inequality of (A.12) is implied by the second one
        assert 1 - a0 * (2 + eta) <= -1 + 1e-12
        out.append((eta, a0))
    return out


def period_check(w, imax=60):
    """Return the set of i <= imax such that the walk with support supp(nu) can return to (0,0) in exactly i steps."""
    supp = [STEP_E] + [(-(b - 1), a - 1) for (a, b), v in w.items() if v != 0]
    reach = {(0, 0)}
    ret = []
    for i in range(1, imax + 1):
        reach = {(x + dx, y + dy) for (x, y) in reach for (dx, dy) in supp}
        if (0, 0) in reach:
            ret.append(i)
        # prune: keep only points that can still return within the remaining time? (not needed for tiny supports)
    return ret


# ---------------------------------------------------------------------------------------------
# Lemma 2.13 / Remark 2.10 on finite windows and the identification embedding
# ---------------------------------------------------------------------------------------------
def face_boundaries(st):
    """For a final stage with phi: dict t -> (right boundary edges west->east, left boundary edges source->sink)."""
    phi = st.phi
    out = {}
    for (t, x, y, lam_e) in st.faces:
        d0 = 2 * lam_e + 1
        cyc = [d0]
        d = phi[d0]
        while d != d0:
            cyc.append(d)
            d = phi[d]
        n = len(cyc)
        starts = [i for i in range(n) if cyc[i] % 2 == 0 and cyc[i - 1] % 2 == 1]
        assert len(starts) == 1
        cyc = cyc[starts[0]:] + cyc[:starts[0]]
        k = 0
        while k < n and cyc[k] % 2 == 0:
            k += 1
        rb = [d >> 1 for d in cyc[:k]]
        lb = [d >> 1 for d in reversed(cyc[k:])]
        out[t] = (rb, lb, lam_e)
    return out


EMB_STATS = Counter()


def embedding_check(steps, n_small, n_big, T):
    """Walk steps: dict time -> step for times n_big+1..T.  Small run starts at n_small (initial edge lambda_{n_small}),
    big run starts at n_big < n_small.  Builds the identification psi: E(m_{n_small,T}) -> E(m_{n_big,T}) from the
    boundaries of the faces f_t (same face in both maps) and checks that it is a well defined, injective embedding
    that maps lambda_t to lambda_t, preserves tails/heads and the incidence structure."""
    small = kmsw.Stage.initial(n_small, True)
    big = kmsw.Stage.initial(n_big, True)
    for t in range(n_big + 1, T + 1):
        big = big.step(steps[t])
        if t > n_small:
            small = small.step(steps[t])
    fb_s = face_boundaries(small)
    fb_b = face_boundaries(big)
    psi = {}

    def setpsi(a, b):
        assert psi.setdefault(a, b) == b, "psi not well defined"
    lam_b = {r[4]: e for e, r in enumerate(big.E) if r[4] is not None}
    lam_s = {r[4]: e for e, r in enumerate(small.E) if r[4] is not None}
    setpsi(lam_s[n_small], lam_b[n_small])
    for t in range(n_small + 1, T + 1):
        if steps[t] == STEP_E:
            setpsi(lam_s[t], lam_b[t])
    for t, (rbs, lbs, ls) in fb_s.items():
        rbb, lbb, lb_ = fb_b[t]
        assert len(rbs) == len(rbb) and len(lbs) == len(lbb)
        for a, b in zip(rbs, rbb):
            setpsi(a, b)
        for a, b in zip(lbs, lbb):
            setpsi(a, b)
    assert set(psi) == set(range(len(small.E))), "psi not total"
    assert len(set(psi.values())) == len(psi), "psi not injective"
    vmap = {}
    for e, (tl, hd, mis, ml, tl_) in enumerate(small.E):
        tb, hb, misb, mlb, tlb = big.E[psi[e]]
        assert vmap.setdefault(tl, tb) == tb and vmap.setdefault(hd, hb) == hb, "vertex map not well defined"
        if tl_ is not None:
            assert not misb and tlb == tl_, "lambda_t not mapped to lambda_t"
        if not mis:
            assert not misb, "non-missing edge mapped to a missing edge"
    assert len(set(vmap.values())) == len(vmap), "vertex map not injective (vertices merged)"
    # UR boundary of the small map is a prefix of the big one (as edges), LR of small is a prefix of LR of big
    assert [psi[e] for e in small.UR] == list(big.UR[:len(small.UR)]), "UR identification"
    # LR of the small map is NOT contained in LR of the big one (lambda_n may be an upper-right edge of the big map);
    # its image is a directed path of the big map from the image of the source of m_{n,T}
    img = [psi[e] for e in small.LR]
    assert all(big.E[a][1] == big.E[b][0] for a, b in zip(img, img[1:])), "image of LR is not a path"
    # every missing edge of the small map is identified with: a missing UR edge of the big map, a non-missing edge
    # lambda_s with s < n_small (an upper-left edge of m_{n_big,n_small}), or a missing LL edge of the big map
    urb, llb = set(big.UR), set(big.LL)
    for e, (tl, hd, mis, ml, tl_) in enumerate(small.E):
        if mis:
            b = psi[e]
            ok_ = (b in urb) or (b in llb) or (not big.E[b][2] and big.E[b][4] < n_small)
            assert ok_, "a missing edge of the small map is identified with an unexpected edge of the big map"
            EMB_STATS["UR->UR" if b in urb else ("LL->LL" if b in llb else "LL->non-missing lambda_s (s<n)")] += 1
    return psi, small, big


def window_check(steps, n, T0, T1, K):
    """Lemma 2.13 on the finite window [T0, T1] (T0 < n < T1): the first K edges of the leftmost directed path
    ending at lambda_n^- and of the rightmost directed path starting at lambda_n^+ in the big map m_{T0,T1}
    (as long as they stay at interior vertices) are the last edges of UL(m_{T0,n}) minus lambda_n and the edges
    of LR(m_{n,T1}) after lambda_n respectively.  Returns (#checked left, #checked right)."""
    big_stages = {}
    st = kmsw.Stage.initial(T0, True)
    big_stages[T0] = st
    for t in range(T0 + 1, T1 + 1):
        st = st.step(steps[t])
        big_stages[t] = st
    big = big_stages[T1]
    mid = big_stages[n]
    info = kmsw_full_info(big)
    lam = {r[4]: e for e, r in enumerate(big.E) if r[4] is not None}
    e_n = lam[n]
    # edges UL(m_{T0,n}) are edges of the same run (same ids)
    UL_mid = list(mid.UL)
    assert UL_mid[-1] == e_n
    # leftmost incoming path ending at lambda_n^-: greedy backwards along "leftmost incoming edge"
    nl = 0
    v = info["tail"][e_n]
    expect = UL_mid[:-1][::-1]
    for k in range(K):
        if k >= len(expect) or info["boundary_vertex"][v]:
            break
        inc = info["left_to_right_in"](v)
        got = inc[0]
        assert got == expect[k], "leftmost incoming edge differs from UL(m_{T0,n}) at k=%d" % k
        v = info["tail"][got]
        nl += 1
    # rightmost outgoing path starting at lambda_n^+ : equals the edges of LR(m_{n,T1}) after lambda_n
    mn = kmsw.run_walk([steps[t] for t in range(n + 1, T1 + 1)], True, n)
    LR_small_lams = [mn.E[e][4] for e in mn.LR]
    assert LR_small_lams[0] == n
    expect_t = LR_small_lams[1:]
    nr = 0
    v = info["head"][e_n]
    UR_mid = list(mid.UR)
    for k in range(K):
        if k >= len(expect_t) or info["boundary_vertex"][v]:
            break
        outs = info["right_to_left_out"](v)
        got = outs[0]
        assert big.E[got][4] == expect_t[k], "rightmost outgoing edge differs from LR(m_{n,T1}) at k=%d" % k
        if k < len(UR_mid):
            assert got == UR_mid[k], "rightmost outgoing edge differs from UR(m_{T0,n}) at k=%d" % k
        v = info["head"][got]
        nr += 1
    # (2.11), first claim, finite form: the position-wise identification of LL(m_{n,T1}) with the edges of UL(m_{T0,n})
    psi, small, _big = embedding_check(steps, n, T0, T1)
    LLs = list(small.LL)
    for k in range(min(len(LLs), len(UL_mid) - 1)):
        assert psi[LLs[-1 - k]] == UL_mid[-2 - k], "LL(m_{n,T1}) is not identified with UL(m_{T0,n}) at position %d" % k
    return nl, nr


def kmsw_full_info(st):
    """Rotation helpers on the full map (all edges, missing edges included) of a stage."""
    pm = PMap.from_stage(st)
    inf = Info.__new__(Info)
    D = pm.D()
    phi = pm.phi
    inv = [0] * D
    for d, p in enumerate(phi):
        inv[p] = d
    sigma = [inv[d] ^ 1 for d in range(D)]
    vcyc = perm_cycles(sigma)
    vid = [0] * D
    for i, c in enumerate(vcyc):
        for d in c:
            vid[d] = i
    ne = D // 2
    tail = [vid[2 * e] for e in range(ne)]
    head = [vid[2 * e + 1] for e in range(ne)]
    outer_v = {vid[d] for d in pm.outer}
    boundary_vertex = defaultdict(bool)
    for v in outer_v:
        boundary_vertex[v] = True

    def block(v, want_even):
        """darts of parity at v in the order obtained by following sigma (to the left), starting after a dart of the
        other parity (so the list runs from right to left); only valid at interior vertices."""
        c = vcyc[v]
        sel = {d for d in c if (d % 2 == 0) == want_even}
        starts = [d for d in sel if phi[d ^ 1] not in sel]
        assert len(starts) == 1, "darts of one orientation not contiguous at an interior vertex"
        res = [starts[0]]
        d = sigma[starts[0]]
        while d in sel:
            res.append(d)
            d = sigma[d]
        assert len(res) == len(sel)
        return res

    def right_to_left_out(v):
        return [d >> 1 for d in block(v, True)]                    # rightmost first

    def left_to_right_in(v):
        # incoming darts are the odd darts 2e+1 at v; sigma moves counterclockwise, the travel direction of an
        # incoming edge is opposite to its outward dart, so the clockwise-most dart is the leftmost edge
        return [d >> 1 for d in block(v, False)]                   # block[0] is the clockwise-most = leftmost
    return {"tail": tail, "head": head, "boundary_vertex": boundary_vertex,
            "right_to_left_out": right_to_left_out, "left_to_right_in": left_to_right_in}


def sink_source_frequency(w, T, trials, seed):
    """Fraction of random windows [-T,T] in which lambda_0^+ has no non-missing outgoing edge (resp. lambda_0^- no
    non-missing incoming edge) in m_{-T,T}.  Tends to 0 as T grows if the infinite map has no sink and no source."""
    rng = random.Random(seed)
    c = 1 / (1 + sum(w.values()))
    steps = [(STEP_E, c)] + [((-(b - 1), a - 1), c * v) for (a, b), v in w.items() if v != 0]
    vals = [x for x, _ in steps]
    ps = [float(p) for _, p in steps]
    nout = nin = 0
    for _ in range(trials):
        st = kmsw.Stage.initial(-T, False)
        for t in range(-T + 1, T + 1):
            st = st.step(rng.choices(vals, ps)[0])
        e0r = [e for e, r in enumerate(st.E) if r[4] == 0][0]
        head, tail = st.E[e0r][1], st.E[e0r][0]
        nout += not any((not r[2]) and r[0] == head for r in st.E)
        nin += not any((not r[2]) and r[1] == tail for r in st.E)
    return nout / trials, nin / trials


# ---------------------------------------------------------------------------------------------
# selftest
# ---------------------------------------------------------------------------------------------
def run_checks(tables, nmax, full=False, report=None, jobs=8, emit=print):
    """Run the S2 checks.  `tables` are the cone tables of kmsw (n <= nmax)."""
    ok = True

    def rep(cond, msg):
        nonlocal ok
        emit(("PASS  " if cond else "FAIL  ") + msg)
        ok = ok and cond
        if report:
            report(cond, msg)

    rng = random.Random(2027)
    wts = []
    for _ in range(3 if not full else 8):
        w = kmsw.random_weights(rng)
        c, nu = kmsw.check_assumptions(w)
        wts.append((c, w))
    tri = {(2, 1): Fraction(1), (1, 2): Fraction(1)}
    c3, _ = kmsw.check_assumptions(tri)
    wts.append((c3, tri))

    emit("\n== (S2-b) Lemma 2.19: cut along the leftmost/rightmost XDP geodesic, Phi bijection, (2.19)-(2.21)")
    N = nmax if full else min(nmax, 6)
    for kind in ("LDP", "SDP"):
        for side in ("left", "right"):
            try:
                st = lemma219_check(tables, N, kind, side, weights=wts)
                rep(True, "%s, %smost: all %d maps with <= %d edges (every M_{l,r}): geodesic unique (region def == greedy), "
                          "pieces in M^L_{l,h} / M^R_{h,r}, glue(cut)=id, %d pairs glued = bijection onto M^h_{l,r}, "
                          "(2.19)(2.20) and (2.21) exact for %d weights (%d identity checks)"
                    % (kind, side, st["maps"], N, st["pairs"], len(wts), st["2.21"]))
            except AssertionError as ex:
                rep(False, "%s, %smost, N=%d: %s" % (kind, side, N, ex))

    emit("\n== (S2-a) Lemma 2.18 / (2.14)-(2.18): exact DP versus sum over M_{s,l,r}")
    for (name, w) in (("triangulations", tri), ("random #0", wts[0][1]), ("random #1", wts[1][1])):
        for r in (1, 2, 3):
            T = 14 if (full or name == "triangulations") else 10
            try:
                lo, hi, fail = lemma218_check(tables, w, r, min(nmax, T), T)
                rep(True, "%s, r=%d: DP numerators = sum_{m in M_{s,l,r}} c^s prod omega^f for all s <= %d, all l (exact); "
                          "T=%d: C_r in [%.6f, %.6f], P[killed by L<0] >= %.6f so C_r < 1"
                    % (name, r, min(nmax, T), T, lo, hi, fail))
            except AssertionError as ex:
                rep(False, "%s r=%d: %s" % (name, r, ex))

    emit("\n== (S2-c) Lemma A.1")
    cases = [(2, 1, 1, 2), (3, 1, 1, 2), (2, 1, 2, 3), (4, 2, 2, 5), (3, 2, 1, 3), (5, 1, 4, 5), (2, 1, 1, 6)]
    for (a1, b1, a2, b2) in cases:
        try:
            r1 = lemma_a1_check(a1, b1, a2, b2, 12 if not full else 60, 0.9)
            rep(True, "(a1,b1,a2,b2)=%s: N=%d, m=%d, d=%d; (A.4) for k<=%d; strategy 1-5, (A.7)-(A.9), landing points (A.8), "
                      "for %d pairs (k,q=[n^alpha]<=k); alpha=0.9 needs k>=[n^alpha] only from k=%d on"
                % ((a1, b1, a2, b2), r1["N"], r1["m"], r1["d"], 12 if not full else 60, r1["strategy_cases"], r1["k_threshold"]))
        except AssertionError as ex:
            rep(False, "(a1,b1,a2,b2)=%s: %s" % ((a1, b1, a2, b2), ex))
    ec = exponent_check()
    rep(True, "(A.12) holds exactly for alpha > 1/2 + 1/(2+eta) (thresholds %s); the first inequality is implied by the second"
        % [(e, round(a, 4)) for e, a in ec])
    per = period_check(tri, 60)
    N_, m_, d_ = a1_constants(2, 1, 1, 2)
    rep(all(i % 3 == 0 for i in per) and d_ % 3 == 0,
        "triangulation weights: return times to (0,0) are exactly the multiples of 3 up to 60 (%s...), d=%d is a multiple of the period"
        % (per[:4], d_))

    emit("\n== (S2-e) E-cand-2: P[E(n,l,r)] for triangulation weights")
    ser = prob_E_series(tri, 3, 3, 120)
    pos = [(n, p) for n, p in ser.items() if p > 0]
    rep(len(pos) > 5 and pos[-1][1] < 1e-5 and pos[-1][1] < 1e-3 * pos[3][1] and all(p >= 0 for _, p in pos),
        "P[E(n,3,3)] -> 0 polynomially : n=%d: %.3e, n=%d: %.3e, n=%d: %.3e (P(n) n^4 = %.0f, %.0f); "
        "c1 exp(-c2 n^{-alpha}) would stay >= c1 e^{-c2} > 0"
        % (pos[3][0], pos[3][1], pos[len(pos) // 2][0], pos[len(pos) // 2][1], pos[-1][0], pos[-1][1],
           pos[len(pos) // 2][1] * pos[len(pos) // 2][0] ** 4, pos[-1][1] * pos[-1][0] ** 4))

    emit("\n== (S2-f) Def 2.17 footnotes 10-11: M_{l,r} nonempty versus positive weight")
    w31 = {(3, 1): Fraction(1, 2), (1, 3): Fraction(1, 2)}
    kmsw.check_assumptions(w31)
    tot = defaultdict(Fraction)
    for n in range(1, nmax + 1):
        for (l, r), d in tables[n].items():
            for code, (walk, pm, types) in d.items():
                t = Fraction(1)
                for ab, f in types.items():
                    t *= w31.get(ab, Fraction(0)) ** f
                tot[(l, r)] += t
    pairs = [(l, r) for l in range(1, nmax) for r in range(1, nmax)]
    allne = all((l, r) in tot for (l, r) in pairs)
    # explicit cone walks for every (l,r): r >= l: (1,-1)^{r-1} (-1,0)^{r-l};  l > r: (0,1)^{l-r} (1,-1)^{l-1}
    for l in range(1, 13):
        for r in range(1, 13):
            wk = [STEP_E] * (r - 1) + [(-1, 0)] * (r - l) if r >= l else [(0, 1)] * (l - r) + [STEP_E] * (l - 1)
            L_, R_ = kmsw.walk_coords(wk)
            assert min(L_) >= 0 and min(R_) >= 1 - r and L_[-1] == l - 1 and R_[-1] == 1 - r, (l, r)
            stg = kmsw.run_walk(wk)
            assert not stg.UR and not stg.LL and len(stg.UL) == l and len(stg.LR) == r and len(stg.E) == len(wk) + 1, (l, r)
    parity = (all(tot[(l, r)] == 0 for (l, r) in pairs if (l + r) % 2 == 1)
              and all(tot[(l, r)] > 0 for (l, r) in pairs if (l + r) % 2 == 0 and l <= 3 and r <= 3))
    rep(allne and parity, "explicit cone walks give M_{l,r} != empty for ALL 1<=l,r<=12 (r>=l: (1,-1)^{r-1}(-1,0)^{r-l}; l>r: (0,1)^{l-r}(1,-1)^{l-1}), so footnote 10 is vacuous. "
        "Omega = {(3,1):1/2,(1,3):1/2} satisfies (1.3)-(1.5); M_{l,r} is nonempty for every 1<=l,r<=%d but its total Omega-weight (n<=%d) is zero for every odd l+r and positive for the even pairs l,r<=3 (footnote 11 is a genuine hypothesis); zero-weight pairs e.g. %s"
        % (nmax - 1, nmax, [p for p in pairs if tot[p] == 0][:4]))

    emit("\n== (S2-g) Q1: lambda_0^+ is a sink / lambda_0^- a source of m_{-T,T}: frequencies (no assertion beyond decrease)")
    fr = {T: sink_source_frequency(tri, T, 150 if not full else 400, 5) for T in (10, 40, 160)}
    rep(fr[160][0] < fr[10][0] / 2 and fr[160][1] < fr[10][1] / 2,
        "triangulation weights, P[no non-missing outgoing edge at lambda_0^+], P[no non-missing incoming at lambda_0^-] for T=10,40,160: %s"
        % {T: (round(a, 3), round(b, 3)) for T, (a, b) in fr.items()})

    emit("\n== (S2-d) Definition 2.9 identification and Lemma 2.13 on finite windows")
    nemb = nwin = 0
    nl_tot = nr_tot = 0
    rr = random.Random(11)
    alphabet = kmsw.steps_upto(4)
    trials = 300 if not full else 3000
    for _ in range(trials):
        T = rr.randint(8, 24)
        steps = {t: (STEP_E if rr.random() < 0.45 else rr.choice(alphabet)) for t in range(-T, T + 1)}
        n_big = -T
        n_small = rr.randint(-T + 1, T - 3)
        try:
            embedding_check(steps, n_small, n_big, T)
            nemb += 1
        except AssertionError as ex:
            rep(False, "embedding check failed: %s (walk %s, n_small=%d, n_big=%d)" % (ex, [steps[t] for t in range(n_big + 1, T + 1)], n_small, n_big))
            break
    else:
        rep(True, "%d random walks (missing edges of the small map go to: %s): the boundary-position identification psi: m_{n,T} -> m_{n',T} (n'<n) is a well defined injective "
                  "embedding (lambda_t -> lambda_t, UR of the small map is a prefix of UR of the big one, LR of the small map maps to a path, no vertices merged)" % (nemb, dict(EMB_STATS)))
    for _ in range(trials):
        T = rr.randint(25, 60)
        steps = {t: (STEP_E if rr.random() < 0.45 else rr.choice(alphabet)) for t in range(-T, T + 1)}
        n = rr.randint(-5, 5)
        try:
            nl, nr = window_check(steps, n, -T, T, 6)
            nl_tot += nl
            nr_tot += nr
            nwin += 1
        except AssertionError as ex:
            rep(False, "window check failed: %s" % ex)
            break
    else:
        rep(True, "%d random windows [-T,T], T<=60: leftmost incoming path at lambda_n^- = last edges of UL(m_{-T,n}) = position-wise image of LL(m_{n,T}); rightmost outgoing "
                  "path at lambda_n^+ = LR(m_{n,T}) after lambda_n = UR(m_{-T,n}) ((2.11), four claims; %d + %d edges compared at interior vertices)" % (nwin, nl_tot, nr_tot))
    return ok


def main(argv):
    full = "--full" in argv
    nmax = 8 if full else 7
    for i, a in enumerate(argv):
        if a == "--nmax":
            nmax = int(argv[i + 1])
    tables, lines = kmsw.cone_tables(nmax)
    ok = run_checks(tables, nmax, full)
    print("\nGEODESIC SELFTEST " + ("PASSED" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        sys.exit(main(sys.argv[2:]))
    print(__doc__)
