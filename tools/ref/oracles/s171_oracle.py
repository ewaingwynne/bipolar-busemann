#!/usr/bin/env python3
"""S17.1 oracle: X(k) - X(k-1)  vs  rightLen - leftLen - [k >= 1]  of the q-most XDP geodesic slice G^q_k.

Reads tools/ref/{kmsw,walksim,quadrant}.py only.   Run:  python3 -I tools/ref/oracles/s171_oracle.py [--walks N] [--seed S]

Model.  Window(steps) is the KMSW stage M_{0,N} of an i.i.d. step sequence (the half-plane map M_{0,infty} is its limit;
LL edges are missing and not edges of M_{0,infty}; UR edges are real).  x_k (k >= 0) = tail of LR[k]; x_{-j} = j-th LL
vertex west of x_0 with an out-edge (Lemma 4.3, checked in quadrant.py).
Direct Busemann difference: D_k(w) = XDP(x_k,w) - XDP(x_{k-1},w) for CUT vertices w of the window (every directed path from
{x_{-K-1..K}} to the frontier passes through w).  D_k is accepted as the Busemann increment only if it is constant on the
middle half of the cut vertices of the window of length N2 and equal to the same quantity computed in the shorter window N1.
Geodesics: q-most XDP geodesic from x to the cut vertex w* by the greedy rule (among out-edges e=(v,u) with
dist(v,w*) = 1 + dist(u,w*) take the ccw-last (left) / ccw-first (right) of the out-block); beyond w* all infinite geodesics
coincide (w* is a cut vertex).  (theta^-, theta) = (len p - L, len q - L), L = length of the longest common edge suffix.
Slice: faces of M_{0,N} (phi-cycles other than the external one) reached by dual BFS from the right faces of p[0:theta^-] and the
left faces of q[0:theta], never crossing those segments and never entering the external face; slice map = segment edges +
all edges of those faces, rotation restricted; external face = phi_s-cycle of dart 2 p[0]; leftLen/rightLen count PRESENT edges
(not missing) whose tail dart 2e / head dart 2e+1 is on it.
"""
import os
import random
import sys
from collections import defaultdict

_ref = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if _ref not in sys.path:
    sys.path.insert(0, _ref)
import kmsw          # noqa: E402
import walksim       # noqa: E402
import quadrant      # noqa: E402


class Half:
    """Window of M_{0,N} with the helpers of this oracle."""

    def __init__(self, steps, K):
        self.W = quadrant.Window(steps)
        W = self.W
        st = W.st
        self.st = st
        self.K = K
        E = W.E
        self.D = 2 * len(E)
        phi = st.phi
        fid = [-1] * self.D
        nf = 0
        for d in range(self.D):
            if fid[d] < 0:
                x = d
                while fid[x] < 0:
                    fid[x] = nf
                    x = phi[x]
                nf += 1
        self.fid = fid
        self.nf = nf
        oc = kmsw.outer_cycle(st.UL, st.UR, st.LR, st.LL)
        self.outer = fid[oc[0]]
        assert all(fid[d] == self.outer for d in oc)
        # present edges / adjacency
        self.out = defaultdict(list)
        self.inn = defaultdict(list)
        for e, r in enumerate(E):
            if W.present(e):
                self.out[r[0]].append((e, r[1]))
                self.inn[r[1]].append((e, r[0]))
        verts = set(range(st.nv))
        # topological order (sources first) by Kahn
        indeg = {v: len(self.inn[v]) for v in verts}
        order = [v for v in verts if indeg[v] == 0]
        i = 0
        while i < len(order):
            v = order[i]
            i += 1
            for _, u in self.out[v]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    order.append(u)
        assert len(order) == len(verts), "cycle"
        self.order = order
        self.pos = {v: i for i, v in enumerate(order)}
        self.frontier = set(W.nonfinal)
        # boundary vertices
        self.xs = self.boundary_vertices()

    def boundary_vertices(self):
        W, st, E = self.W, self.st, self.W.E
        xs = {}
        for k in range(0, len(st.LR)):
            xs[k] = E[st.LR[k]][0]
        first_tail = set(E[e][0] for e in range(len(E)) if not E[e][2])   # tails of non-missing edges
        LLv = [E[e][0] for e in st.LL] + [W.x0]
        west = [v for v in reversed(LLv[:-1]) if v in first_tail]
        for j, v in enumerate(west):
            xs[-(j + 1)] = v
        return xs

    # ---- distances to a target
    def dist_to(self, w, kind):
        f = max if kind == 'ldp' else min
        d = {w: 0}
        for v in reversed(self.order):
            if v == w:
                continue
            c = [d[u] + 1 for _, u in self.out[v] if u in d]
            if c:
                d[v] = f(c)
        return d

    def cuts(self, src):
        """dominators of the window sink for the sources `src`: vertices (not in src, not the sink) such that every directed
        path from src to the sink passes through them (proxy for cut vertices of M_{0,infty}; stability across two window
        lengths is imposed by the caller)."""
        sink = self.W.E[self.st.UL[-1]][1]
        def reaches(banned):
            seen = set(s for s in src if s != banned)
            stack = list(seen)
            while stack:
                v = stack.pop()
                for _, u in self.out[v]:
                    if u != banned and u not in seen:
                        seen.add(u)
                        stack.append(u)
            return seen
        full = reaches(None)
        if sink not in full:
            return [], full
        cand = [v for v in full if v != sink and v not in src]
        cand.sort(key=lambda v: self.pos[v])
        return [v for v in cand if sink not in reaches(v)], full

    # ---- greedy q-most geodesic
    def block_rank(self, v, d):
        cyc = self.W.rot[v]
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
                if u in dd and dd[v] == 1 + dd[u]:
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

    # ---- slice
    def slice_data(self, p, q, thp, thq, k):
        W, E, fid = self.W, self.W.E, self.fid
        block = set(p[:thp]) | set(q[:thq])
        tail_edges = set(p[thp:])
        seeds = set()
        for e in p[:thp]:
            seeds.add(fid[2 * e + 1])
        for e in q[:thq]:
            seeds.add(fid[2 * e])
        seeds.discard(self.outer)
        # faces -> dart lists
        face_darts = defaultdict(list)
        for d in range(self.D):
            face_darts[fid[d]].append(d)
        region, stack = set(seeds), list(seeds)
        while stack:
            f = stack.pop()
            for d in face_darts[f]:
                e = d >> 1
                if e in block:
                    continue
                g = fid[d ^ 1]
                if g == self.outer or g in region:
                    continue
                region.add(g)
                stack.append(g)
                if len(region) > 5000:
                    return None
        edges = set(block)
        for f in region:
            for d in face_darts[f]:
                edges.add(d >> 1)
        if edges & tail_edges:
            return ('LEAK',)
        darts = set()
        for e in edges:
            darts.add(2 * e)
            darts.add(2 * e + 1)
        # restricted rotation
        nxt, prv = {}, {}
        verts = set()
        for v, cyc in W.rot.items():
            sub = [d for d in cyc if d in darts]
            for i, d in enumerate(sub):
                nxt[d] = sub[(i + 1) % len(sub)]
                prv[nxt[d]] = d
                verts.add(v)
        phi_s = {d: prv[d ^ 1] for d in darts}
        cyc_id, nfs = {}, 0
        for d in sorted(darts):
            if d not in cyc_id:
                x = d
                while x not in cyc_id:
                    cyc_id[x] = nfs
                    x = phi_s[x]
                nfs += 1
        euler = len(verts) - len(edges) + nfs
        outer_s = cyc_id[2 * p[0]]
        pres = [e for e in edges if W.present(e)]
        leftLen = sum(1 for e in pres if cyc_id[2 * e] == outer_s)
        rightLen = sum(1 for e in pres if cyc_id[2 * e + 1] == outer_s)
        # consistency: q segment and (k>=1) boundary edge have the external face on the right
        cons = all(cyc_id[2 * e + 1] == outer_s for e in q[:thq]) and all(cyc_id[2 * e] == outer_s for e in p[:thp])
        return dict(euler=euler, leftLen=leftLen, rightLen=rightLen, nreg=len(region), nedges=len(edges), cons=cons)


def run(walks, seed, laws, K, N1, N2, verbose=False):
    rng = random.Random(seed)
    stats = defaultdict(int)
    failures = []
    for lawname in laws:
        law = walksim.Law(lawname)
        for _ in range(walks):
            steps = [law.sample(rng) for _ in range(N2)]
            try:
                H2 = Half(steps, K)
                H1 = Half(steps[:N1], K)
            except AssertionError:
                stats['skip: window assertion'] += 1
                continue
            common = [k for k in range(-K - 1, K + 1) if k in H2.xs and k in H1.xs and H1.xs[k] == H2.xs[k]]
            lo = 0
            while lo - 1 in common:
                lo -= 1
            hi = 0
            while hi + 1 in common:
                hi += 1
            ks = list(range(lo + 1, hi + 1))      # k with k-1, k both available
            if len(ks) < 3 or lo > -2 or hi < 2:
                stats['skip: too few boundary vertices'] += 1
                continue
            need = list(range(lo, hi + 1))
            src = set(H2.xs[k] for k in need)
            c2, _ = H2.cuts(src)
            c1, _ = H1.cuts(src)
            c1s = set(c1)
            c2 = [v for v in c2 if v in c1s]
            if len(c2) < 8:
                stats['skip: few common cut vertices'] += 1
                continue
            mid2 = c2[len(c2) // 4: 3 * len(c2) // 4]
            mid1 = mid2
            wstar = c2[len(c2) // 2]
            wstar2 = c2[(len(c2) * 2) // 5]
            for kind in ('ldp', 'sdp'):
                dd2 = {w: H2.dist_to(w, kind) for w in set(mid2) | {wstar, wstar2}}
                dd1 = {w: H1.dist_to(w, kind) for w in mid1}

                def incr(dd, k, w):
                    a, b = dd[w].get(H2.xs[k]), dd[w].get(H2.xs[k - 1])
                    return None if a is None or b is None else a - b
                D = {}
                okD = True
                for k in ks:
                    v2 = set(incr(dd2, k, w) for w in mid2)
                    v1 = set(incr(dd1, k, w) for w in mid1)
                    if len(v2) != 1 or len(v1) != 1 or v2 != v1 or None in v2:
                        okD = False
                        break
                    D[k] = v2.pop()
                if not okD:
                    stats['unstable Busemann (%s)' % kind] += 1
                    continue
                stats['stable Busemann walks (%s)' % kind] += 1
                for left in (True, False):
                    q = 'L' if left else 'R'
                    P, P2 = {}, {}
                    for k in need:
                        P[k] = H2.geodesic(H2.xs[k], wstar, dd2[wstar], left)
                        P2[k] = H2.geodesic(H2.xs[k], wstar2, dd2[wstar2], left)
                    for k in ks:
                        key = (kind, q, 'k>=1' if k >= 1 else 'k<=0')
                        p, qq, p2, q2 = P[k - 1], P[k], P2[k - 1], P2[k]
                        if None in (p, qq, p2, q2):
                            stats['geodesic failure'] += 1
                            continue

                        def thetas(a, b):
                            L = 0
                            while L < min(len(a), len(b)) and a[len(a) - 1 - L] == b[len(b) - 1 - L]:
                                L += 1
                            return len(a) - L, len(b) - L
                        thp, thq = thetas(p, qq)
                        thp2, thq2 = thetas(p2, q2)
                        if (thp, thq) != (thp2, thq2):
                            stats['unstable theta'] += 1
                            continue
                        sd = H2.slice_data(p, qq, thp, thq, k)
                        if sd is None or sd == ('LEAK',):
                            stats['slice leak/size'] += 1
                            failures.append(('leak', lawname, kind, q, k))
                            continue
                        if sd['euler'] != 2 or not sd['cons']:
                            stats['slice map not planar/consistent'] += 1
                            failures.append(('euler/cons', lawname, kind, q, k, sd))
                            continue
                        stats['checked ' + str(key)] += 1
                        stats['checked total'] += 1
                        stats['  theta-theta^- == D'] += (thq - thp == D[k])
                        if thq - thp != D[k]:
                            failures.append(('theta!=D', lawname, kind, q, k, thp, thq, D[k]))
                        F = sd['rightLen'] - sd['leftLen'] - (1 if k >= 1 else 0)
                        F0 = sd['rightLen'] - sd['leftLen']
                        if sd['nreg'] > 0:
                            stats['  slices with >= 1 interior face'] += 1
                        if thq >= 1 and thp >= 1:
                            stats['  slices with both segments nonempty'] += 1
                        if k >= 1:
                            stats['  control: rightLen-leftLen (no -1) == D, k>=1 (expect 0)'] += (F0 == D[k])
                        else:
                            stats['  control: rightLen-leftLen-1 == D, k<=0 (expect 0)'] += (F0 - 1 == D[k])
                        if F == D[k]:
                            stats['formula OK ' + str(key)] += 1
                        else:
                            stats['formula FAIL ' + str(key)] += 1
                            if F0 == D[k]:
                                stats['  (without the -[k>=1] it would hold) ' + str(key)] += 1
                            failures.append(('formula', lawname, kind, q, k, 'D', D[k], 'theta', thp, thq, sd))
                        if sd['leftLen'] == thp and sd['rightLen'] == thq + (1 if k >= 1 else 0):
                            stats['  leftLen=theta^-, rightLen=theta+[k>=1]'] += 1
                        if thp == 1 and thq == 0:
                            stats['  single-edge slices'] += 1
    return stats, failures


if __name__ == '__main__':
    args = sys.argv[1:]
    walks = int(args[args.index('--walks') + 1]) if '--walks' in args else 40
    seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 1
    laws = args[args.index('--laws') + 1].split(',') if '--laws' in args else ['A', 'C', 'F']
    K = int(args[args.index('--K') + 1]) if '--K' in args else 4
    N1 = int(args[args.index('--N1') + 1]) if '--N1' in args else 260
    N2 = int(args[args.index('--N2') + 1]) if '--N2' in args else 420
    stats, failures = run(walks, seed, laws, K, N1, N2)
    for k in sorted(stats):
        print('%-62s %d' % (k, stats[k]))
    print('failures (first 8):')
    for f in failures[:8]:
        print(f)
