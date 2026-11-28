#!/usr/bin/env python3
"""Rigidity oracle for `slice_eq_of_side_eq_right/left` (review/plans/rigid-interface.md).

Question.  Is the slice G_k (k = m+1+d, resp. m-d) reconstructible from the SIDE MAP alone?  The side map D_R(m) (resp. D_L(m)) is
the closed right (resp. left) side of the q-most geodesic P_m, as a submap of the window M_{0,N} with the FIRST-RETURN (restricted)
rotation, the flags of the window kept.  Everything below is computed INTRINSICALLY in the side map: distances to the sink, the out-block
rule of the greedy q-most geodesic (rotation of the side map), the dual BFS region of the slice (faces of the side map, never entering the
side's external face = face of the root dart).  Checks, per (kind, q, m, side):
  T1  dist_side(v, sink) = dist_full(v, sink) for every vertex v of the side (the exchange lemma), for v before the cut vertex w*;
  T2  P_j (full) lies in the side edge set for j on that side of m, and the greedy q-most geodesic from x_j computed in the side map
      equals the full one;
  T3  the slice between P_{k-1} and P_k computed in the side map (restricted rotation, side's external face) has the same edge set as the
      slice computed in the full window, for every k on that side with k-1,k inside the available range.
Run: python3 -I tools/ref/oracles/rigid_oracle.py --walks 60 --seed 3 --N 700 --K 4 --laws A,B,C,F
"""
import os, random, sys
from collections import defaultdict
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.dirname(here))
import s171_oracle as S      # noqa: E402
import walksim               # noqa: E402
import kmsw                  # noqa: E402


class Sub:
    """Submap of the window on the edge set `edges` with the first-return rotation; faces; external face = face of `outer_dart`."""

    def __init__(self, H, edges, outer_dart):
        self.H = H
        W = H.W
        self.edges = set(edges)
        self.darts = set()
        for e in self.edges:
            self.darts.add(2 * e)
            self.darts.add(2 * e + 1)
        self.rot, self.nxt, self.prv = {}, {}, {}
        for v, cyc in W.rot.items():
            sub = [d for d in cyc if d in self.darts]
            if sub:
                self.rot[v] = sub
                for i, d in enumerate(sub):
                    self.nxt[d] = sub[(i + 1) % len(sub)]
                    self.prv[sub[(i + 1) % len(sub)]] = d
        self.phi = {d: self.prv[d ^ 1] for d in self.darts}
        self.fid, nf = {}, 0
        for d in sorted(self.darts):
            if d not in self.fid:
                x = d
                while x not in self.fid:
                    self.fid[x] = nf
                    x = self.phi[x]
                nf += 1
        self.nf = nf
        self.outer = self.fid[outer_dart]
        self.faces = defaultdict(list)
        for d in self.darts:
            self.faces[self.fid[d]].append(d)
        self.out = defaultdict(list)
        for e in self.edges:
            if W.present(e):
                self.out[W.E[e][0]].append((e, W.E[e][1]))
        self.verts = set(self.rot)

    def dist_to(self, w, kind):
        f = max if kind == 'ldp' else min
        d = {w: 0}
        for v in sorted(self.verts, key=lambda v: -self.H.pos[v]):
            if v == w:
                continue
            c = [d[u] + 1 for _, u in self.out[v] if u in d]
            if c:
                d[v] = f(c)
        return d

    def block_rank(self, v, d):
        cyc = self.rot[v]
        n = len(cyc)
        s = next((i for i in range(n) if cyc[i] % 2 == 0 and cyc[(i - 1) % n] % 2 == 1), None)
        if s is None:
            return None
        return (cyc.index(d) - s) % n

    def geodesic(self, x, w, dd, left):
        path, v = [], x
        while v != w:
            cands = []
            for e, u in self.out[v]:
                if u in dd and dd.get(v) == 1 + dd[u]:
                    r = self.block_rank(v, 2 * e)
                    if r is None:
                        return None
                    cands.append((r, e, u))
            if not cands:
                return None
            r, e, u = (max if left else min)(cands)
            path.append(e)
            v = u
        return path

    def slice_edges(self, p, q, thp, thq):
        E = self.H.W.E
        block = set(p[:thp]) | set(q[:thq])
        seeds = set(self.fid[2 * e + 1] for e in p[:thp]) | set(self.fid[2 * e] for e in q[:thq])
        seeds.discard(self.outer)
        region, stack = set(seeds), list(seeds)
        while stack:
            f = stack.pop()
            for d in self.faces[f]:
                if (d >> 1) in block:
                    continue
                g = self.fid[d ^ 1]
                if g == self.outer or g in region:
                    continue
                region.add(g)
                stack.append(g)
                if len(region) > 4000:
                    return None
        edges = set(block)
        for f in region:
            for d in self.faces[f]:
                edges.add(d >> 1)
        return edges


def thetas(a, b):
    L = 0
    while L < min(len(a), len(b)) and a[len(a) - 1 - L] == b[len(b) - 1 - L]:
        L += 1
    return len(a) - L, len(b) - L


def side_edges(full, P, right):
    """closed side of the path P (edge list to the sink): P + edges of faces reached by dual BFS from the faces on the given side."""
    seeds = set(full.fid[2 * e + 1 if right else 2 * e] for e in P)
    seeds.discard(full.outer)
    Pset = set(P)
    region, stack = set(seeds), list(seeds)
    while stack:
        f = stack.pop()
        for d in full.faces[f]:
            if (d >> 1) in Pset:
                continue
            g = full.fid[d ^ 1]
            if g == full.outer or g in region:
                continue
            region.add(g)
            stack.append(g)
    edges = set(Pset)
    for f in region:
        for d in full.faces[f]:
            edges.add(d >> 1)
    return edges


def run(walks, seed, laws, K, N):
    rng = random.Random(seed)
    st = defaultdict(int)
    bad = []
    for lawname in laws:
        law = walksim.Law(lawname)
        for _ in range(walks):
            steps = [law.sample(rng) for _ in range(N)]
            try:
                H = S.Half(steps, K)
            except AssertionError:
                st['skip window'] += 1
                continue
            ks = sorted(k for k in H.xs if -K - 1 <= k <= K)
            ks = [k for k in ks if all(j in H.xs for j in range(min(ks), k + 1))]
            if len(ks) < 5:
                st['skip few x_k'] += 1
                continue
            lo, hi = min(ks), max(ks)
            src = set(H.xs[k] for k in range(lo, hi + 1))
            cuts, _ = H.cuts(src)
            if len(cuts) < 8:
                st['skip few cuts'] += 1
                continue
            wstar = cuts[len(cuts) // 2]
            sink = H.W.E[H.st.UL[-1]][1]
            allE = [e for e in range(len(H.W.E))]
            oc = kmsw.outer_cycle(H.st.UL, H.st.UR, H.st.LR, H.st.LL)
            fullS = Sub(H, allE, oc[0])
            for kind in ('ldp', 'sdp'):
                dd = fullS.dist_to(sink, kind)
                for left in (True, False):
                    q = 'L' if left else 'R'
                    P = {}
                    for k in range(lo, hi + 1):
                        P[k] = fullS.geodesic(H.xs[k], sink, dd, left)
                    if any(P[k] is None for k in P):
                        st['skip geodesic none'] += 1
                        continue
                    st['walks used (%s,%s)' % (kind, q)] += 1
                    for m in range(lo + 1, hi):
                        # window artefact guard: P_m (to the window sink) must not run along the north frontier of the window
                        # before the cut vertex w*; there the outer face of the window (north boundary) pinches the sides.
                        pre = []
                        for f_ in P[m]:
                            pre.append(f_)
                            if H.W.E[f_][1] == wstar:
                                break
                        if any(H.W.E[f_][1] in H.frontier for f_ in pre[:-1]) or H.pos[H.W.E[P[m][-1]][1]] < H.pos[wstar]:
                            st['skip (m,q): P_m on window frontier before w*'] += 1
                            continue
                        for right in (True, False):
                            D = side_edges(fullS, P[m], right)
                            root = 2 * P[m][0] if right else 2 * P[m][0] + 1
                            sub = Sub(H, D, root)
                            # T1 distance exchange (vertices before w*)
                            dsub = sub.dist_to(sink, kind)
                            for v in sub.verts:
                                if H.pos[v] <= H.pos[wstar] and v in dd:
                                    st['T1 vertices checked'] += 1
                                    if dsub.get(v) != dd[v]:
                                        st['T1 FAIL'] += 1
                                        bad.append(('T1', lawname, kind, q, m, right))
                            js = [j for j in range(lo, hi + 1) if (j > m if right else j < m)]
                            side_ok = {}
                            for j in js:
                                inD = set(P[j]) <= D
                                st['T2a P_j in side checked'] += 1
                                if not inD:
                                    st['T2a FAIL'] += 1
                                    bad.append(('T2a', lawname, kind, q, m, right, j))
                                g = sub.geodesic(H.xs[j], sink, dsub, left)
                                st['T2b side-greedy geodesic checked'] += 1
                                if g != P[j]:
                                    st['T2b FAIL'] += 1
                                    bad.append(('T2b', lawname, kind, q, m, right, j))
                                side_ok[j] = g
                            # T3 slices between consecutive geodesics on this side, incl. P_m itself
                            idx = [m] + js if right else js + [m]
                            idx = sorted(set(idx))
                            for a, b in zip(idx, idx[1:]):
                                if b != a + 1 or a not in P or b not in P:
                                    continue
                                pa, pb = P[a], P[b]
                                ta, tb = thetas(pa, pb)
                                # coalescence vertex before w*
                                cv = H.W.E[pa[ta]][0] if ta < len(pa) else sink
                                if H.pos[cv] > H.pos[wstar]:
                                    st['T3 skipped (coalescence after w*)'] += 1
                                    continue
                                full_sl = fullS.slice_edges(pa, pb, ta, tb)
                                ga = side_ok.get(a) if a != m else P[m]
                                gb = side_ok.get(b) if b != m else P[m]
                                if ga is None or gb is None:
                                    st['T3 skipped (no side geodesic)'] += 1
                                    continue
                                tsa, tsb = thetas(ga, gb)
                                sub_sl = sub.slice_edges(ga, gb, tsa, tsb)
                                st['T3 slices checked'] += 1
                                if (tsa, tsb) != (ta, tb) or full_sl is None or sub_sl != full_sl:
                                    st['T3 FAIL'] += 1
                                    bad.append(('T3', lawname, kind, q, m, right, a, b, (ta, tb), (tsa, tsb)))
                                else:
                                    if len(full_sl) > len(set(pa[:ta]) | set(pb[:tb])):
                                        st['  T3 slices with interior faces'] += 1
                                    st['  T3 side=%s' % ('right' if right else 'left')] += 1
    return st, bad


if __name__ == '__main__':
    a = sys.argv[1:]
    g = lambda f, d: a[a.index(f) + 1] if f in a else d
    st, bad = run(int(g('--walks', 20)), int(g('--seed', 1)), g('--laws', 'A,C').split(','), int(g('--K', 4)), int(g('--N', 600)))
    for k in sorted(st):
        print('%-52s %d' % (k, st[k]))
    print('failures (first 10):')
    for b in bad[:10]:
        print(b)
