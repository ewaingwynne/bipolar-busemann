#!/usr/bin/env python3
"""Reference model of the general-face KMSW procedure (Borga-Gwynne-Wang, Def 2.3).

Pure Python 3 standard library.  Run with   python3 -I tools/ref/kmsw.py selftest [--full] [--jobs N] [--nmax K]
Other entry points:   python3 -I tools/ref/kmsw.py demo "1,-1;-4,0;0,1"     (steps as  dL,dR  separated by ';')

Conventions (all forced by the source; see review/source-audit/S1.md)
---------------------------------------------------------------------
* Steps of the walk Z=(L,R) lie in I = {(1,-1)} u {(-x,y): x,y >= 0}.  A step is a pair (dL, dR).
* A combinatorial map is (darts, alpha, phi).  Edge e has darts 2e (forward: tail -> head along the
  orientation) and 2e+1 (its reverse).  alpha(d) = d xor 1.  phi(d) is the next dart on the boundary of the
  face lying on the LEFT of d  (left w.r.t. the plane's orientation, i.e. the same left as in Def 2.2:
  "the external face is immediately to the left of e" for the upper-left boundary).
  Vertices are the cycles of sigma = alpha . phi^{-1}; faces are the cycles of phi.
  Euler: V - E + F = 2 for a connected planar map.
* Edge direction: all edges (also the missing ones) carry the reference orientation "west to east"
  (south-west to north-east in the paper's drawing).  Missing edges are flagged `missing`.
* Boundaries are tuples of edge ids, listed in the direction of the orientation (west to east):
    UL  upper-left  (non-missing; the external face is on the left of the forward dart); last edge = active edge
    UR  upper-right (missing; a path from the terminal vertex T of UL to the terminal vertex of LR)
    LR  lower-right (non-missing; the external face is on the right)
    LL  lower-left  (missing; a path from the initial vertex of UL to the initial vertex of LR)
  The external face is the phi-cycle   fwd(UL) + fwd(UR) + bwd(reversed LR) + bwd(reversed LL).
* Face of a step (-x,y): right boundary = lambda_{j-1} + x edges to its west (padded at the source end by
  x-s new missing edges), left boundary = lambda_j followed (towards the sink) by y new missing edges.
  Its type is (a,b) = (#left boundary edges, #right boundary edges) = (y+1, x+1) = (#backward darts,
  #forward darts) on its phi-cycle.
"""
import sys
import random
import itertools
import multiprocessing as mp
from fractions import Fraction
from collections import Counter, defaultdict
from math import comb

STEP_E = (1, -1)


def steps_upto(maxc):
    """Alphabet of steps with coordinates <= maxc:  (1,-1) and (-x,y), 0 <= x,y <= maxc."""
    return [STEP_E] + [(-x, y) for x in range(maxc + 1) for y in range(maxc + 1)]


def is_step(s):
    return s == STEP_E or (s[0] <= 0 and s[1] >= 0)


def outer_cycle(UL, UR, LR, LL):
    """phi-cycle of the external face, as a list of darts."""
    return ([2 * e for e in UL] + [2 * e for e in UR]
            + [2 * e + 1 for e in reversed(LR)] + [2 * e + 1 for e in reversed(LL)])


def _set_cycle(phi, cyc):
    n = len(cyc)
    for i, d in enumerate(cyc):
        phi[d] = cyc[(i + 1) % n]


def perm_cycles(p):
    seen = [False] * len(p)
    out = []
    for i in range(len(p)):
        if not seen[i]:
            c = []
            j = i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = p[j]
            out.append(c)
    return out


# ---------------------------------------------------------------------------------------------
# The KMSW stage (m_j, lambda_j)
# ---------------------------------------------------------------------------------------------
class Stage:
    """One stage (m_{a,j}, lambda_j) of the KMSW procedure started at time a = t0.

    E[e] = (tail, head, missing, mlab, tlab): vertex ids, flag, creation label of a missing edge
    ('m',j,i) (upper-right chain of step j) / ('n',j,i) (lower-left chain of step j), and tlab = j if the edge
    is lambda_j (None while missing).  `phi` is the dart permutation (None in light mode: only vertex ids and
    boundaries are tracked, which is enough for Lemmas 2.7/2.8).
    """
    __slots__ = ("t0", "t", "E", "nv", "UL", "UR", "LR", "LL", "lam", "phi", "faces")

    @classmethod
    def initial(cls, t0=0, track=True):
        s = cls.__new__(cls)
        s.t0 = t0
        s.t = t0
        s.E = [(0, 1, False, None, t0)]
        s.nv = 2
        s.UL = (0,)
        s.UR = ()
        s.LR = (0,)
        s.LL = ()
        s.lam = (0,)
        s.phi = [1, 0] if track else None
        s.faces = ()
        return s

    def step(self, s):
        """Return the next stage (self is not modified).  s must lie in I."""
        assert is_step(s), s
        E = list(self.E)
        nv = self.nv
        t = self.t + 1
        UL, UR, LR, LL = self.UL, self.UR, self.LR, self.LL
        faces = self.faces
        face_cycle = None
        if s == STEP_E:
            if UR:                                            # Def 2.3 (1)(a)
                e = UR[0]
                tl, hd, _, ml, _ = E[e]
                E[e] = (tl, hd, False, ml, t)
                UL = UL + (e,)
                UR = UR[1:]
            else:                                             # Def 2.3 (1)(b)
                e = len(E)
                E.append((E[UL[-1]][1], nv, False, None, t))
                nv += 1
                UL = UL + (e,)
                LR = LR + (e,)
            lam_e = e
        else:                                                 # Def 2.3 (2)
            x, y = -s[0], s[1]
            k = len(UL)
            sU = min(k - 1, x)                                # edges of UL west of lambda_{j-1} used
            m = x - sU                                        # new missing edges at the source end
            consumed = UL[k - 1 - sU:]
            Told = E[UL[-1]][1]
            nedges = []
            if m == 0:
                sf = E[consumed[0]][0]
            else:
                u_old = E[consumed[0]][0]
                chain = [nv + i for i in range(m)] + [u_old]
                nv += m
                for i in range(1, m + 1):
                    nedges.append(len(E))
                    E.append((chain[i - 1], chain[i], True, ('n', t, i), None))
                sf = chain[0]
            ls = [sf] + [nv + i for i in range(y)] + [Told]
            nv += y
            lam_e = len(E)
            E.append((ls[0], ls[1], False, None, t))
            medges = []
            for i in range(1, y + 1):
                medges.append(len(E))
                E.append((ls[i], ls[i + 1], True, ('m', t, i), None))
            UL = UL[:k - 1 - sU] + (lam_e,)
            UR = tuple(medges) + UR
            LL = tuple(nedges) + LL
            face_cycle = ([2 * e for e in nedges] + [2 * e for e in consumed]
                          + [2 * e + 1 for e in reversed(medges)] + [2 * lam_e + 1])
            faces = faces + ((t, x, y, lam_e),)
        new = Stage.__new__(Stage)
        new.t0, new.t, new.E, new.nv = self.t0, t, E, nv
        new.UL, new.UR, new.LR, new.LL = UL, UR, LR, LL
        new.lam = self.lam + (lam_e,)
        new.faces = faces
        if self.phi is not None:
            phi = list(self.phi) + [0] * (2 * len(E) - len(self.phi))
            if face_cycle is not None:
                _set_cycle(phi, face_cycle)
            _set_cycle(phi, outer_cycle(UL, UR, LR, LL))
            new.phi = phi
        else:
            new.phi = None
        return new

    # -- convenience --------------------------------------------------------------------------
    def active(self):
        return self.UL[-1]

    def sizes(self):
        """(#LL, #LR, #UL, #UR) = (#lower-left, #lower-right, #upper-left, #upper-right)."""
        return (len(self.LL), len(self.LR), len(self.UL), len(self.UR))

    def missing_edges(self):
        return [e for e, r in enumerate(self.E) if r[2]]


def run_walk(steps, track=True, t0=0):
    st = Stage.initial(t0, track)
    for s in steps:
        st = st.step(s)
    return st


def run_walk_stages(steps, track=True):
    st = Stage.initial(0, track)
    out = [st]
    for s in steps:
        st = st.step(s)
        out.append(st)
    return out


def walk_coords(steps):
    L, R = [0], [0]
    for dl, dr in steps:
        L.append(L[-1] + dl)
        R.append(R[-1] + dr)
    return L, R


# ---------------------------------------------------------------------------------------------
# Combinatorial map as a standalone object (canonical form, mirror, reversal, faces)
# ---------------------------------------------------------------------------------------------
class PMap:
    """Connected planar map with a marked external face.  attr[d] = (fwd, missing, outer, active)."""

    def __init__(self, phi, fwd, outer, miss=None, active=-1):
        D = len(phi)
        self.phi = phi
        self.fwd = fwd
        self.outer = frozenset(outer)
        self.miss = miss if miss is not None else [False] * D
        self.active = active

    @classmethod
    def from_stage(cls, st):
        D = 2 * len(st.E)
        fwd = [d % 2 == 0 for d in range(D)]
        miss = [st.E[d >> 1][2] for d in range(D)]
        outer = outer_cycle(st.UL, st.UR, st.LR, st.LL)
        return cls(list(st.phi), fwd, outer, miss, 2 * st.UL[-1])

    def D(self):
        return len(self.phi)

    def sigma(self):
        inv = [0] * self.D()
        for d, p in enumerate(self.phi):
            inv[p] = d
        return [inv[d] ^ 1 for d in range(self.D())]

    def vertex_cycles(self):
        return perm_cycles(self.sigma())

    def face_cycles(self):
        return perm_cycles(self.phi)

    def attr(self, d):
        return (self.fwd[d], self.miss[d], d in self.outer, d == self.active)

    def canonical(self):
        """Complete isomorphism invariant (orientation-preserving maps, edge orientation, external face,
        missing flags, active edge): the minimum over roots on the external face of a BFS code."""
        phi = self.phi
        D = len(phi)
        attr = [self.attr(d) for d in range(D)]
        best = None
        for r in sorted(self.outer):
            lab = {r: 0}
            order = [r]
            i = 0
            while i < len(order):
                d = order[i]
                i += 1
                for nb in (d ^ 1, phi[d]):
                    if nb not in lab:
                        lab[nb] = len(order)
                        order.append(nb)
            assert len(order) == D, "map not connected"
            code = tuple((lab[d ^ 1], lab[phi[d]], attr[d]) for d in order)
            if best is None or code < best:
                best = code
        return best

    def aut_count(self):
        """Number of orientation-preserving automorphisms fixing the external face and edge orientations
        (= number of external-face roots realising the minimal canonical code)."""
        phi = self.phi
        D = len(phi)
        attr = [self.attr(d) for d in range(D)]
        codes = []
        for r in sorted(self.outer):
            lab = {r: 0}
            order = [r]
            i = 0
            while i < len(order):
                d = order[i]
                i += 1
                for nb in (d ^ 1, phi[d]):
                    if nb not in lab:
                        lab[nb] = len(order)
                        order.append(nb)
            codes.append(tuple((lab[d ^ 1], lab[phi[d]], attr[d]) for d in order))
        return codes.count(min(codes))

    def mirror(self):
        """Mirror image: rotation system inverted, edge orientations kept.  phi' = alpha phi^{-1} alpha."""
        D = self.D()
        inv = [0] * D
        for d, p in enumerate(self.phi):
            inv[p] = d
        phi2 = [inv[d ^ 1] ^ 1 for d in range(D)]
        outer2 = [d for d in range(D) if (d ^ 1) in self.outer]
        act = (self.active ^ 1) if self.active >= 0 else -1
        return PMap(phi2, list(self.fwd), outer2, list(self.miss), act)

    def reverse_arrows(self):
        """Reverse all arrows (the drawing is rotated by 180 degrees, so the abstract map is unchanged)."""
        return PMap(list(self.phi), [not f for f in self.fwd], self.outer, list(self.miss), -1)

    def vertex_ids(self):
        vid = [0] * self.D()
        for i, c in enumerate(self.vertex_cycles()):
            for d in c:
                vid[d] = i
        return vid

    def face_types(self, include_outer=False):
        """Multiset of (a,b) = (#backward darts, #forward darts) over the inner faces; raises if some inner
        face is not bipolar-shaped (exactly one run of forward and one run of backward darts)."""
        out = Counter()
        for c in self.face_cycles():
            is_outer = c[0] in self.outer
            if is_outer and not include_outer:
                continue
            flags = [self.fwd[d] for d in c]
            trans = sum(1 for i in range(len(flags)) if flags[i] != flags[i - 1])
            if trans != 2:
                raise AssertionError("face is not bipolar-shaped: %r" % (flags,))
            out[(flags.count(False), flags.count(True))] += 1
        return out

    def bipolar_info(self):
        """(is_acyclic, sources, sinks, outer_vertex_set) with vertices = cycles of sigma."""
        vid = self.vertex_ids()
        nv = max(vid) + 1
        indeg = [0] * nv
        outdeg = [0] * nv
        succ = defaultdict(list)
        for d in range(0, self.D(), 2):
            a, b = (vid[d], vid[d + 1]) if self.fwd[d] else (vid[d + 1], vid[d])
            outdeg[a] += 1
            indeg[b] += 1
            succ[a].append(b)
        # Kahn
        deg = indeg[:]
        stack = [v for v in range(nv) if deg[v] == 0]
        seen = 0
        while stack:
            v = stack.pop()
            seen += 1
            for w in succ[v]:
                deg[w] -= 1
                if deg[w] == 0:
                    stack.append(w)
        sources = [v for v in range(nv) if indeg[v] == 0]
        sinks = [v for v in range(nv) if outdeg[v] == 0]
        outer_v = {vid[d] for d in self.outer}
        return seen == nv, sources, sinks, outer_v


# ---------------------------------------------------------------------------------------------
# Full structural check of a stage (independent recomputation of everything from phi)
# ---------------------------------------------------------------------------------------------
def check_stage(st):
    """Raise AssertionError if the stage violates planarity, acyclicity, or Defs 2.1-2.3 structure."""
    E = st.E
    ne = len(E)
    D = 2 * ne
    phi = st.phi
    assert len(phi) == D and sorted(phi) == list(range(D)), "phi not a permutation"
    pm = PMap.from_stage(st)
    vc = pm.vertex_cycles()
    fc = pm.face_cycles()
    V, F = len(vc), len(fc)
    assert V - ne + F == 2, "Euler characteristic V-E+F=%d (V=%d,E=%d,F=%d)" % (V - ne + F, V, ne, F)

    def vtx(d):
        return E[d >> 1][0] if d % 2 == 0 else E[d >> 1][1]

    for c in vc:
        assert len({vtx(d) for d in c}) == 1, "vertex ids inconsistent with sigma-cycle"
    assert len({vtx(c[0]) for c in vc}) == V and V == st.nv, "vertex ids not in bijection with sigma-cycles"
    # connected
    parent = list(range(st.nv))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for (a, b, *_r) in E:
        parent[find(a)] = find(b)
    assert len({find(v) for v in range(st.nv)}) == 1, "disconnected"
    # external face
    exp = outer_cycle(st.UL, st.UR, st.LR, st.LL)
    assert all(phi[exp[i]] == exp[(i + 1) % len(exp)] for i in range(len(exp))), "outer cycle is not a phi-cycle"
    outer = set(exp)
    cyc_of = {}
    for c in fc:
        for d in c:
            cyc_of[d] = c
    assert len(cyc_of[exp[0]]) == len(exp), "outer phi-cycle longer than the listed boundary"
    # boundaries recomputed from the map (Def 2.2)
    UL2 = {e for e in range(ne) if not E[e][2] and 2 * e in outer}
    LR2 = {e for e in range(ne) if not E[e][2] and 2 * e + 1 in outer}
    assert UL2 == set(st.UL) and LR2 == set(st.LR), "UL/LR differ from Def 2.2"
    assert all(not E[e][2] for e in st.UL + st.LR) and all(E[e][2] for e in st.UR + st.LL)
    assert {e for e in range(ne) if E[e][2]} == set(st.UR) | set(st.LL), "missing edge off the boundary"
    assert all(2 * e in outer for e in st.UR) and all(2 * e + 1 in outer for e in st.LL)

    def chain(es, start, end):
        v = start
        for e in es:
            assert E[e][0] == v, "boundary path not contiguous"
            v = E[e][1]
        assert v == end, "boundary path has wrong endpoint"
    u = E[st.UL[0]][0]
    T = E[st.UL[-1]][1]
    sp = E[st.LR[0]][0]
    tp = E[st.LR[-1]][1]
    chain(st.UL, u, T)
    chain(st.LR, sp, tp)
    chain(st.UR, T, tp)
    chain(st.LL, u, sp)
    # acyclic (all edges with the reference orientation, hence also the non-missing ones)
    succ = defaultdict(list)
    indeg = [0] * st.nv
    for (a, b, *_r) in E:
        succ[a].append(b)
        indeg[b] += 1
    stack = [v for v in range(st.nv) if indeg[v] == 0]
    seen = 0
    while stack:
        v = stack.pop()
        seen += 1
        for w in succ[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    assert seen == st.nv, "directed cycle"
    # active edge
    assert st.UL[-1] == st.lam[-1] and E[st.UL[-1]][4] == st.t and not E[st.UL[-1]][2]
    # faces: one per (-x,y) step, of type (y+1,x+1), bipolar-shaped, pairwise distinct
    assert F - 1 == len(st.faces)
    seen_c = set()
    for (j, x, y, lam_e) in st.faces:
        c = cyc_of[2 * lam_e + 1]
        assert c[0] not in outer and id(c) not in seen_c
        seen_c.add(id(c))
        flags = [d % 2 == 0 for d in c]
        assert sum(1 for i in range(len(flags)) if flags[i] != flags[i - 1]) == 2
        assert (flags.count(False), flags.count(True)) == (y + 1, x + 1), "face type"
    # edge count: size s(m_{a,j}) = (j - a) + 1 non-missing edges (Def 2.3)
    assert ne == sum(1 for r in E if not r[2]) + len(st.UR) + len(st.LL)
    assert sum(1 for r in E if not r[2]) == st.t - st.t0 + 1, "size of m_{a,j} is not j-a+1"
    return True


# ---------------------------------------------------------------------------------------------
# Lemma 2.7 / 2.8 checks (light mode) on all sub-intervals of a walk, via parallel processes
# ---------------------------------------------------------------------------------------------
class Fails:
    def __init__(self):
        self.count = Counter()
        self.example = {}

    def add(self, name, word):
        self.count[name] += 1
        self.example.setdefault(name, tuple(word))


def node_checks(stages, prev, L, R, b, word, stats, fails):
    """Checks at depth b.  stages[a] = (m_{a,j}) after b steps for a=0..b; prev = stages at depth b-1."""
    for a in range(b + 1):
        st = stages[a]
        E = st.E
        mL = min(L[a:b + 1])
        mR = min(R[a:b + 1])
        # Lemma 2.7(1)
        stats["2.7(1)"] += 1
        if (len(st.LL) != L[a] - mL or len(st.LR) != R[a] - mR + 1
                or len(st.UL) != L[b] - mL + 1 or len(st.UR) != R[b] - mR):
            fails.add("2.7(1)", word)
        # Lemma 2.7(2): lower-left / lower-right increasing in b
        if a < b:
            p = prev[a]
            stats["2.7(2)"] += 1
            if (st.LL[len(st.LL) - len(p.LL):] != p.LL) or (st.LR[:len(p.LR)] != p.LR):
                fails.add("2.7(2)", word)
        # Lemma 2.7(3): upper-left / upper-right decreasing in a (process a+1 inside process a)
        if a < b:
            sub = stages[a + 1]
            stats["2.7(3)"] += 1
            ulb = [E[e][4] for e in st.UL]
            uls = [sub.E[e][4] for e in sub.UL]
            urb = [E[e][3] for e in st.UR]
            urs = [sub.E[e][3] for e in sub.UR]
            if (len(uls) > len(ulb) or ulb[len(ulb) - len(uls):] != uls
                    or len(urs) > len(urb) or urb[:len(urs)] != urs):
                fails.add("2.7(3)", word)
        # Lemma 2.7(4): vertices on LL have no incoming, on UR no outgoing, non-missing edges
        stats["2.7(4)"] += 1
        inc = {r[1] for r in E if not r[2]}
        out = {r[0] for r in E if not r[2]}
        llv = {E[st.UL[0]][0]} | {E[e][0] for e in st.LL} | {E[e][1] for e in st.LL}
        urv = {E[st.UL[-1]][1]} | {E[e][0] for e in st.UR} | {E[e][1] for e in st.UR}
        if llv & inc or urv & out:
            fails.add("2.7(4)", word)
    # Lemma 2.8 (as stated: vertices of lambda_s, lambda_t inside m_{0,b}; and via the sub-walk m_{s,b})
    big = stages[0]
    Eb = big.E
    et = big.lam[b]
    for s in range(b + 1):
        es = big.lam[s]
        cl = (L[s] == L[b] == min(L[s:b + 1]))
        cr = (R[s] == R[b] == min(R[s:b + 1]))
        stats["2.8"] += 1
        if (Eb[es][0] == Eb[et][0]) != cl or (Eb[es][1] == Eb[et][1]) != cr:
            fails.add("2.8", word)
        sub = stages[s]
        Es = sub.E
        e0, e1 = sub.lam[0], sub.lam[b - s]
        stats["2.8-sub"] += 1
        if (Es[e0][0] == Es[e1][0]) != cl or (Es[e0][1] == Es[e1][1]) != cr:
            fails.add("2.8-sub", word)


def _advance(stages, L, R, s):
    new = [st.step(s) for st in stages]
    new.append(Stage.initial(len(stages), False))
    return new, L + [L[-1] + s[0]], R + [R[-1] + s[1]]


def _explore(args):
    alphabet, N, prefix = args
    stats = Counter()
    fails = Fails()
    stages = [Stage.initial(0, False)]
    L, R = [0], [0]
    prev = None
    for s in prefix:
        prev = stages
        stages, L, R = _advance(stages, L, R, s)

    def rec(stages, prev, L, R, word):
        b = len(word)
        stats["nodes"] += 1
        node_checks(stages, prev, L, R, b, word, stats, fails)
        if b >= N:
            return
        for s in alphabet:
            ns, nL, nR = _advance(stages, L, R, s)
            rec(ns, stages, nL, nR, word + (s,))
    # the root node of this subtree is the prefix itself (checked once, here)
    if prefix:
        rec(stages, prev, L, R, tuple(prefix))
    else:
        rec(stages, None, L, R, ())
    return stats, fails.count, fails.example


def lemma_check_all(maxc, N, jobs):
    """Lemmas 2.7(1)-(4) and 2.8 for every walk with <= N steps and coordinates <= maxc."""
    alphabet = steps_upto(maxc)
    tasks = [(alphabet, N, ())] if N < 2 else []
    if N >= 2:
        tasks.append((alphabet, 0, ()))                      # root node only
        tasks += [(alphabet, 0, (s,)) for s in alphabet]     # depth-1 nodes only
        tasks += [(alphabet, N, (s, t)) for s in alphabet for t in alphabet]
    ctx = mp.get_context("fork")
    stats, fcount, fex = Counter(), Counter(), {}
    with ctx.Pool(jobs) as pool:
        for st, fc, fe in pool.imap_unordered(_explore, tasks, chunksize=1):
            stats.update(st)
            fcount.update(fc)
            for k, v in fe.items():
                fex.setdefault(k, v)
    # depth-1 tasks above only checked their own node; deeper nodes are covered by the depth-2 tasks
    return stats, fcount, fex


def random_lemma_checks(num, maxlen, maxc, seed=1):
    rng = random.Random(seed)
    alphabet = steps_upto(maxc)
    stats, fails = Counter(), Fails()
    for _ in range(num):
        n = rng.randint(7, maxlen)
        # bias towards (1,-1) so that long boundaries and coincidences of minima occur
        word = [STEP_E if rng.random() < 0.45 else rng.choice(alphabet) for _ in range(n)]
        stages = [Stage.initial(0, False)]
        L, R = [0], [0]
        prev = None
        for i, s in enumerate(word):
            prev = stages
            stages, L, R = _advance(stages, L, R, s)
            stats["nodes"] += 1
            node_checks(stages, prev, L, R, i + 1, word[:i + 1], stats, fails)
    return stats, fails.count, fails.example


# ---------------------------------------------------------------------------------------------
# (a) planarity / structure of every stage for all small walks
# ---------------------------------------------------------------------------------------------
def _structure_task(args):
    alphabet, N, prefix = args
    cnt = Counter()
    bad = []

    def rec(st, word):
        try:
            check_stage(st)
        except AssertionError as ex:
            bad.append((tuple(word), str(ex)))
        cnt["stages"] += 1
        if len(word) == N:
            return
        for s in alphabet:
            rec(st.step(s), word + [s])
    st = Stage.initial(0, True)
    for s in prefix:
        st = st.step(s)
    rec(st, list(prefix))
    return cnt, bad[:3]


def structure_check_all(maxc, N, jobs):
    alphabet = steps_upto(maxc)
    tasks = [(alphabet, N, (s,)) for s in alphabet]
    cnt, bad = Counter(), []
    with mp.get_context("fork").Pool(jobs) as pool:
        for c, b in pool.imap_unordered(_structure_task, tasks):
            cnt.update(c)
            bad += b
    return cnt, bad


def injectivity_check(maxc, N):
    """Distinct step words give non-isomorphic (map, active edge, missing flags) -- the procedure is injective."""
    alphabet = steps_upto(maxc)
    seen = {}
    clash = []
    for n in range(N + 1):
        for w in itertools.product(alphabet, repeat=n):
            code = PMap.from_stage(run_walk(w)).canonical()
            if code in seen:
                clash.append((seen[code], w))
            else:
                seen[code] = w
    return len(seen), clash


def remark24_check(num, seed=3):
    """Remark 2.4: the internal vertices of a chain of x-s >= 2 new missing edges never get a non-missing
    edge (neither outgoing nor incoming), no matter how the procedure continues.  Returns #chains seen."""
    rng = random.Random(seed)
    alphabet = steps_upto(4)
    chains = 0
    for _ in range(num):
        st = Stage.initial(0, False)
        internal = set()
        for _i in range(rng.randint(5, 25)):
            s = STEP_E if rng.random() < 0.5 else rng.choice(alphabet)
            if s != STEP_E:
                x = -s[0]
                m = x - min(len(st.UL) - 1, x)
                if m >= 2:
                    # chain vertices are the m fresh ids nv, nv+1, ..., nv+m-1 ; internal ones are nv+1..nv+m-1
                    internal |= set(range(st.nv + 1, st.nv + m))
                    chains += 1
            st = st.step(s)
            bad = [r for r in st.E if not r[2] and (r[0] in internal or r[1] in internal)]
            assert not bad, "internal chain vertex got a non-missing edge"
    return chains


# ---------------------------------------------------------------------------------------------
# Theorem 2.5: cone walks, maps, Baxter numbers
# ---------------------------------------------------------------------------------------------
def baxter(n):
    return sum(comb(n + 1, k - 1) * comb(n + 1, k) * comb(n + 1, k + 1)
               for k in range(1, n + 1)) // (comb(n + 1, 1) * comb(n + 1, 2))


def cone_walks(n):
    """All walks Z(0)=(0,0),...,Z(n-1) with steps in I that stay in [0,inf) x [-r+1,inf) and end at
    (l-1,-r+1), for every (l,r).  Returns {(l,r): [steps tuple, ...]}.  (A walk lies in the cone of
    (l,r) iff L>=0 throughout and R(end) = min R; then l = L(end)+1, r = 1-min R.)"""
    N = n - 1
    res = defaultdict(list)

    def rec(w, L, R, mR):
        rem = N - len(w)
        if rem == 0:
            if R == mR:
                res[(L + 1, 1 - mR)].append(tuple(w))
            return
        if R - mR > rem:
            return
        w.append(STEP_E)
        rec(w, L + 1, R - 1, min(mR, R - 1))
        w.pop()
        for x in range(0, L + 1):
            for y in range(0, rem - (R - mR)):
                w.append((-x, y))
                rec(w, L - x, R + y, mR)
                w.pop()
    rec([], 0, 0, 0)
    return res


def cone_map_data(walk, l, r):
    """Build the map of a cone walk and verify every claim of Thm 2.5 about it; return (PMap, face types)."""
    n = len(walk) + 1
    st = run_walk(walk)
    check_stage(st)
    assert not st.UR and not st.LL and not any(e[2] for e in st.E), "missing edges in a cone map"
    assert len(st.E) == n
    pm = PMap.from_stage(st)
    pm.active = -1        # a finished bipolar map carries no marked edge: compare as unmarked maps
    acyc, sources, sinks, outer_v = pm.bipolar_info()
    assert acyc and len(sources) == 1 and len(sinks) == 1, "not bipolar"
    assert sources[0] in outer_v and sinks[0] in outer_v, "source/sink not on the external face"
    ell = sum(1 for d in pm.outer if pm.fwd[d])
    rr = sum(1 for d in pm.outer if not pm.fwd[d])
    assert (ell, rr) == (l, r) == (len(st.UL), len(st.LR)), "boundary lengths"
    types = pm.face_types()
    assert pm.aut_count() == 1, "cone map with a non-trivial automorphism"
    cnt = Counter()
    for s in walk:
        if s != STEP_E:
            cnt[(s[1] + 1, -s[0] + 1)] += 1
    assert cnt == types, "face types vs steps (Cor 2.6)"
    return pm, types


def cone_tables(nmax):
    """For n=1..nmax: dict (l,r) -> {canonical code: (walk, PMap, types)}; also verifies pairwise
    non-isomorphism and the Baxter total.  Returns (tables, report lines)."""
    tables = {}
    lines = []
    for n in range(1, nmax + 1):
        cw = cone_walks(n)
        tab = {}
        total = 0
        for (l, r), walks in sorted(cw.items()):
            d = {}
            for w in walks:
                pm, types = cone_map_data(w, l, r)
                code = pm.canonical()
                assert code not in d and all(code not in o for o in tab.values()), \
                    "two cone walks give isomorphic maps: %r" % (w,)
                d[code] = (w, pm, types)
            tab[(l, r)] = d
            total += len(d)
        tables[n] = tab
        lines.append("n=%d: %d (l,r)-classes nonempty, total maps %d, Baxter(n)=%d  %s"
                     % (n, len(tab), total, baxter(n), "OK" if total == baxter(n) else "MISMATCH"))
        assert total == baxter(n), "Baxter mismatch at n=%d: %d vs %d" % (n, total, baxter(n))
    return tables, lines


# -- brute force enumeration of bipolar plane maps (independent of KMSW), n <= 5 ----------------
def _brute_task(args):
    n, first = args
    D = 2 * n
    found = {}
    rest = [d for d in range(D) if d != first]
    for p in itertools.permutations(rest):
        sigma = [0] * D
        sigma[0] = first
        for i, v in enumerate(p):
            sigma[i + 1] = v
        # phi(d) = sigma^{-1}(alpha d)
        sinv = [0] * D
        for d, s in enumerate(sigma):
            sinv[s] = d
        phi = [sinv[d ^ 1] for d in range(D)]
        V = len(perm_cycles(sigma))
        F = len(perm_cycles(phi))
        if V - n + F != 2:
            continue
        # connected?
        seen = {0}
        stack = [0]
        while stack:
            d = stack.pop()
            for nb in (d ^ 1, sigma[d]):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        if len(seen) != D:
            continue
        # canonical code of the unmarked, unoriented map (all roots)
        pm = PMap(phi, [d % 2 == 0 for d in range(D)], range(D))
        code = pm.canonical()
        if code not in found:
            found[code] = phi
    return found


def brute_bipolar_codes(n, jobs):
    """Canonical codes of ALL bipolar-oriented plane maps with n edges (source and sink on the external
    face), by exhaustive enumeration of rotation systems -- independent of the KMSW procedure."""
    D = 2 * n
    maps = {}
    with mp.get_context("fork").Pool(jobs) as pool:
        for found in pool.imap_unordered(_brute_task, [(n, f) for f in range(D)]):
            maps.update(found)
    codes = {}
    for phi in maps.values():
        for mask in range(2 ** n):
            fwd = [((d % 2 == 0) != bool((mask >> (d >> 1)) & 1)) for d in range(D)]
            base = PMap(phi, fwd, range(D))
            acyc, sources, sinks, _ = base.bipolar_info()
            if not (acyc and len(sources) == 1 and len(sinks) == 1):
                continue
            vid = base.vertex_ids()
            s, t = sources[0], sinks[0]
            for c in base.face_cycles():
                vs = {vid[d] for d in c}
                if s in vs and t in vs:
                    code = PMap(phi, fwd, c).canonical()
                    codes[code] = codes.get(code, 0) + 1
    return set(codes)


# ---------------------------------------------------------------------------------------------
# Weights, Corollary 2.6, duality
# ---------------------------------------------------------------------------------------------
def random_weights(rng, amax=4):
    """Finitely supported Omega with (1.3)-(1.5), exact rationals."""
    pairs = [(a, b) for a in range(1, amax + 1) for b in range(1, amax + 1)]
    a1, b2 = rng.choice([2, 3, 4]), rng.choice([2, 3, 4])
    base = {}
    for p in pairs:
        if p in ((a1, 1), (1, b2)):
            continue
        if rng.random() < 0.35:
            base[p] = Fraction(rng.randint(1, 9), rng.randint(1, 9))
    s1 = sum((a - 1) * w for (a, b), w in base.items())
    s2 = sum((b - 1) * w for (a, b), w in base.items())
    lam = Fraction(1) / (2 * max(Fraction(1), s1, s2))
    w = {p: v * lam for p, v in base.items()}
    w[(a1, 1)] = (1 - lam * s1) / (a1 - 1)
    w[(1, b2)] = (1 - lam * s2) / (b2 - 1)
    return w


def check_assumptions(w):
    """(1.3), (1.4) and the exact moment/correlation consequences (1.7)-(1.9)."""
    assert any(v != 0 and a != b for (a, b), v in w.items()), "(1.3)"
    assert sum((a - 1) * v for (a, b), v in w.items()) == 1
    assert sum((b - 1) * v for (a, b), v in w.items()) == 1, "(1.4)"
    c = 1 / (1 + sum(w.values()))
    nu = {STEP_E: c}
    for (a, b), v in w.items():
        nu[(-(b - 1), a - 1)] = c * v
    assert sum(nu.values()) == 1
    EL = sum(p * s[0] for s, p in nu.items())
    ER = sum(p * s[1] for s, p in nu.items())
    assert EL == 0 and ER == 0, "(1.9) mean zero"
    VL = sum(p * s[0] ** 2 for s, p in nu.items())
    VR = sum(p * s[1] ** 2 for s, p in nu.items())
    CV = sum(p * s[0] * s[1] for s, p in nu.items())
    assert CV < 0 and CV * CV < VL * VR, "rho in (-1,0)"
    return c, nu


def dual(w):
    return {(b, a): v for (a, b), v in w.items()}


def walk_prob(walk, nu):
    p = Fraction(1)
    for s in walk:
        p *= nu.get(s, 0)
    return p


def check_cor26(tables, w, nmax):
    c, nu = check_assumptions(w)
    for n in range(1, nmax + 1):
        for (l, r), d in tables[n].items():
            PE = Fraction(0)
            Csum = Fraction(0)
            for code, (walk, pm, types) in d.items():
                lhs = walk_prob(walk, nu)
                rhs = c ** (n - 1)
                for (a, b), f in types.items():
                    rhs *= w.get((a, b), Fraction(0)) ** f
                assert lhs == rhs, "(2.4)-(2.6) identity fails"
                PE += lhs
                Csum += rhs / c ** (n - 1)
            # C_{n,l,r} = P[E]/c^{n-1} = sum_m prod omega^f   (Corollary 2.6)
            assert PE / c ** (n - 1) == Csum
    return True


def check_dual_probability(tables, w, nmax):
    """P_nu[E(n,l,r)] = P_{nu*}[E(n,r,l)] (the finite input of Lemma 2.14)."""
    c, nu = check_assumptions(w)
    _, nus = check_assumptions(dual(w))
    for n in range(1, nmax + 1):
        for (l, r), d in tables[n].items():
            p1 = sum(walk_prob(wk, nu) for (wk, pm, ty) in d.values())
            d2 = tables[n][(r, l)]
            p2 = sum(walk_prob(wk, nus) for (wk, pm, ty) in d2.values())
            assert p1 == p2, "P[E] duality"
    return True


# ---------------------------------------------------------------------------------------------
# (e) mirror image and orientation reversal
# ---------------------------------------------------------------------------------------------
def mirror_tests(tables, nmax):
    lines = []
    for n in range(1, nmax + 1):
        tab = tables[n]
        selfm = 0
        total = 0
        for (l, r), d in tab.items():
            assert (r, l) in tab, "mirror of a nonempty M_{n,l,r} is empty"
            assert len(tab[(r, l)]) == len(d)
            for code, (walk, pm, types) in d.items():
                total += 1
                mm = pm.mirror()
                mc = mm.canonical()
                assert mc in tab[(r, l)], "mirror image is not a cone map with boundary lengths (r,l)"
                w2, pm2, ty2 = tab[(r, l)][mc]
                assert Counter({(b, a): f for (a, b), f in types.items()}) == ty2, "face types not swapped"
                if mc == code:
                    selfm += 1
        lines.append("n=%d: %d maps, mirror closes up on each (l,r)<->(r,l), %d self-mirror maps" % (n, total, selfm))
    return lines


def rev_swap(walk):
    """Time reversal with (-x,y) -> (-y,x) (KMSW19 proof of Thm 2: rotation by 180 degrees)."""
    return tuple(STEP_E if s == STEP_E else (-s[1], -s[0]) for s in reversed(walk))


def reversal_tests(tables, nmax):
    lines = []
    for n in range(1, nmax + 1):
        tab = tables[n]
        total = 0
        for (l, r), d in tab.items():
            for code, (walk, pm, types) in d.items():
                total += 1
                w2 = rev_swap(walk)
                pm2 = PMap.from_stage(run_walk(w2))
                pm2.active = -1
                code2 = pm2.canonical()
                assert code2 in tab[(r, l)], "reversed-swapped walk is not a cone walk for (r,l)"
                assert code2 == pm.reverse_arrows().canonical(), "map(reversed walk) != map with arrows reversed"
        lines.append("n=%d: %d maps: map(rev_swap(walk)) == (map with all arrows reversed), boundary lengths swapped" % (n, total))
    return lines


# ---------------------------------------------------------------------------------------------
# Figure 3 of the paper
# ---------------------------------------------------------------------------------------------
FIG3_WALK = [(1, -1), (-4, 0), (0, 1), (1, -1), (0, 1), (-1, 1), (-1, 1), (0, 1), (1, -1), (1, -1),
             (1, -1), (0, 1), (-1, 2)]


FIG3_CASES = {}


def figure3_check():
    stages = run_walk_stages(FIG3_WALK)
    for st in stages:
        check_stage(st)
    st = stages[-1]
    L, R = walk_coords(FIG3_WALK)
    exp = (L[0] - min(L), R[0] - min(R) + 1, L[-1] - min(L) + 1, R[-1] - min(R))
    assert st.sizes() == exp
    # Remark 2.4: m2 is built from m1 with s=1 <= x-2=2: three new missing edges on LL, two internal vertices
    s2 = stages[2]
    assert len(s2.LL) == 3 and s2.sizes() == (3, 2, 1, 0)
    # which case of Def 2.3 applies at each step (the text of Fig. 3 says m10 -> m11 is case (1)(b))
    cases = {}
    for j, step in enumerate(FIG3_WALK, start=1):
        prev = stages[j - 1]
        if step == STEP_E:
            cases[j] = "1a" if prev.UR else "1b"
        else:
            x = -step[0]
            cases[j] = "2a" if len(prev.UL) - 1 >= x else "2b"
    assert cases[2] == "2b" and cases[4] == "1a" and cases[6] == "2a" and cases[13] == "2a"   # as in the caption
    # By hand: UR is created by steps 3,5,6,7,8 (y=1 each) and eaten by steps 4,9,10 => #UR(m10)=2 >0.
    FIG3_CASES.update(cases)
    return st.sizes(), [s.sizes() for s in stages]


# ---------------------------------------------------------------------------------------------
# selftest
# ---------------------------------------------------------------------------------------------
def selftest(argv=()):
    full = "--full" in argv
    jobs = 8
    nmax = 7 if not full else 8
    for i, a in enumerate(argv):
        if a == "--jobs":
            jobs = int(argv[i + 1])
        if a == "--nmax":
            nmax = int(argv[i + 1])
    ok = True

    def section(title):
        print("\n== " + title, flush=True)

    def report(cond, msg):
        nonlocal ok
        print(("PASS  " if cond else "FAIL  ") + msg, flush=True)
        ok = ok and cond

    section("Figure 3 (13-step walk)")
    sizes, per = figure3_check()
    print("   Def 2.3 case used at each step of the Fig. 3 walk:", dict(FIG3_CASES))
    report(FIG3_CASES[11] == "1a", "Fig 3 text says m11 is obtained from m10 by case (1)(b); the printed walk forces case %s (#UR(m10)=2) -- inconsistency recorded as finding" % FIG3_CASES[11])
    report(True, "Fig 3: all 14 stages structurally valid; final (#LL,#LR,#UL,#UR)=%s; per-stage %s" % (sizes, per))

    section("(a) Euler characteristic / planarity / acyclicity / Def 2.2 structure of every stage")
    for (maxc, N) in ([(2, 5), (3, 4)] if not full else [(2, 6), (3, 5)]):
        cnt, bad = structure_check_all(maxc, N, jobs)
        report(not bad, "all walks with <= %d steps, coordinates <= %d: %d stages checked, %d violations %s"
               % (N, maxc, cnt["stages"], len(bad), bad[:2]))
    cnt, bad = Counter(), []
    rng = random.Random(7)
    alphabet = steps_upto(5)
    for _ in range(300 if not full else 3000):
        w = [STEP_E if rng.random() < 0.4 else rng.choice(alphabet) for _ in range(rng.randint(10, 30))]
        st = Stage.initial(0, True)
        for s in w:
            st = st.step(s)
            try:
                check_stage(st)
            except AssertionError as ex:
                bad.append((tuple(w), str(ex)))
            cnt["stages"] += 1
    report(not bad, "random walks of 10-30 steps, coordinates <= 5: %d stages, %d violations %s" % (cnt["stages"], len(bad), bad[:1]))
    nst, clash = injectivity_check(2, 4 if not full else 5)
    report(not clash, "injectivity of (word -> map with missing flags + active edge): %d words, %d clashes %s"
           % (nst, len(clash), clash[:2]))

    section("(b) Lemma 2.7 (1)-(4) and Lemma 2.8")
    for (maxc, N) in ([(2, 6)] if not full else [(3, 6), (2, 7)]):
        stats, fc, fe = lemma_check_all(maxc, N, jobs)
        report(not fc, "all walks with <= %d steps, coordinates <= %d: %d walks, checks %s; failures %s %s"
               % (N, maxc, stats["nodes"], {k: v for k, v in stats.items() if k != "nodes"}, dict(fc), fe))
    stats, fc, fe = random_lemma_checks(2000 if not full else 20000, 14, 4)
    report(not fc, "random walks with 7-14 steps, coordinates <= 4: %d walks, failures %s %s" % (stats["nodes"], dict(fc), fe))

    section("(c) Theorem 2.5: cone walks -> bipolar maps (bipolar, no missing edges, boundary lengths, n edges, non-isomorphic, Baxter)")
    tables, lines = cone_tables(nmax)
    for ln in lines:
        report("OK" in ln, ln)
    for n in range(1, nmax + 1):
        pat = {(n, n)} | {(l, r) for l in range(1, n) for r in range(1, n)}
        report(set(tables[n]) == pat, "n=%d: M_{n,l,r} nonempty exactly for (l,r)=(n,n) or 1<=l,r<=n-1 (observed pattern)" % n)
    print("   refined counts #M_{n,l,r} (n=5):", {k: len(v) for k, v in sorted(tables[min(5, nmax)].items())})
    section("(c') brute-force enumeration of ALL bipolar plane maps (independent of KMSW)")
    for n in range(1, (5 if full else 4) + 1):
        bf = brute_bipolar_codes(n, jobs)
        km = {c for tab in tables[n].values() for c in tab}
        report(bf == km, "n=%d: %d bipolar plane maps by exhaustive rotation systems; equal (as isomorphism classes) to the KMSW cone maps: %s"
               % (n, len(bf), bf == km))

    section("Remark 2.4")
    report(True, "internal vertices of long missing chains never receive a non-missing edge (%d chains in random walks)" % remark24_check(2000))

    section("(d) Corollary 2.6 / (2.4)-(2.6): prod nu = c^{n-1} prod omega^f, normalising constants, exact rationals")
    rng = random.Random(2026)
    nd = min(nmax, 6)
    for k in range(5 if not full else 20):
        w = random_weights(rng)
        try:
            check_cor26(tables, w, nd)
            check_dual_probability(tables, w, nd)
            report(True, "random Omega #%d (support %d pairs): identity (2.6), C=P[E]/c^{n-1}, and P_nu[E(n,l,r)]=P_nu*[E(n,r,l)] for n<=%d"
                   % (k, len(w), nd))
        except AssertionError as ex:
            report(False, "random Omega #%d: %s" % (k, ex))

    section("(e) mirror image of cone maps (rotation inverted, orientations kept) and (f) arrow reversal")
    for ln in mirror_tests(tables, nmax):
        report(True, ln)
    for ln in reversal_tests(tables, nmax):
        report(True, ln)

    section("(g) S2 additions (tools/ref/geodesic.py): Lemma 2.19, Lemma 2.18, Lemma A.1, Def 2.9 embedding, Lemma 2.13 windows")
    import os
    sys.modules.setdefault("kmsw", sys.modules[__name__])      # geodesic.py imports kmsw: reuse this module object
    here = os.path.dirname(os.path.abspath(__file__))
    if here not in sys.path:                                  # python3 -I removes the script directory from sys.path
        sys.path.insert(0, here)
    import geodesic
    ok = geodesic.run_checks(tables, nmax, full, report=lambda c, m: None, jobs=jobs) and ok

    print("\nSELFTEST " + ("PASSED" if ok else "FAILED"))
    return 0 if ok else 1


def demo(arg):
    walk = [tuple(int(v) for v in item.split(",")) for item in arg.split(";") if item.strip()]
    st = run_walk(walk)
    check_stage(st)
    print("edges (tail, head, missing, mlab, tlab):")
    for e, r in enumerate(st.E):
        print("  e%d" % e, r)
    print("UL", st.UL, " UR", st.UR, " LR", st.LR, " LL", st.LL, " active", st.UL[-1])
    print("phi", st.phi)
    print("faces (j, x, y, lambda_j):", st.faces)


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        sys.exit(selftest(sys.argv[2:]))
    elif len(sys.argv) >= 3 and sys.argv[1] == "demo":
        demo(sys.argv[2])
    else:
        print(__doc__)
