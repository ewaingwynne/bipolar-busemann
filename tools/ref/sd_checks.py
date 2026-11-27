#!/usr/bin/env python3
"""Spike D numeric checks (design only).  Imports tools/ref/{kmsw,geodesic,quadrant,walksim}.py read-only.
  A  frozen-side degeneracy: faces left/right of a path from an INTERIOR vertex coincide (dual connectivity around x)
  B  consistency of leftmost/rightmost geodesics along cut vertices (BG25 Lemma 4.6, eq. 4.10), arbitrary start x
  C  Lemma 4.8 (X(k)-X(k-1) = theta_k - theta_k^-) and Thm 1.7(iii) on bead-chain maps, right AND left boundary (Prop 1.8)
  D  Monte Carlo under the quadrant law: stationarity / independence of increments X(k)-X(k-1)
"""
import os, sys, random, time
from collections import defaultdict, Counter
REF = os.path.expanduser('~/bipolar-busemann/tools/ref')
sys.path.insert(0, REF)
import kmsw, geodesic, quadrant, walksim
from geodesic import Info, EL, ER
from kmsw import PMap, STEP_E, steps_upto

# ------------------------------------------------------------------ generic helpers on Info
def outer_vertices(info):
    ov = set()
    for d in info.pm.outer:
        ov.add(info.vid[d])
    return ov

def dist_from(info, x, kind):
    """(Dx, Dt) restricted to vertices reachable from x and co-reachable to the sink."""
    order = info.topo(); pick = max if kind == 'LDP' else min
    Dx = {x: 0}
    for v in order:
        if v in Dx:
            for e in info.out[v]:
                w = info.head[e]
                Dx[w] = Dx[v] + 1 if w not in Dx else pick(Dx[w], Dx[v] + 1)
    Dt = {info.sink: 0}
    for v in reversed(order):
        if v in Dt:
            for e in info.inc[v]:
                u = info.tail[e]
                Dt[u] = Dt[v] + 1 if u not in Dt else pick(Dt[u], Dt[v] + 1)
    return Dx, Dt

def geodesics(info, x, kind, limit=5000):
    if x == info.sink:
        return [()]
    Dx, Dt = dist_from(info, x, kind)
    if info.sink not in Dx:
        return []
    h = Dx[info.sink]; res = []
    def dfs(v, path):
        if len(res) >= limit: return
        if v == info.sink:
            res.append(tuple(path)); return
        for e in info.out[v]:
            w = info.head[e]
            if w in Dx and w in Dt and Dx[w] == Dx[v] + 1 and Dx[v] + 1 + Dt[w] == h:
                path.append(e); dfs(w, path); path.pop()
    dfs(x, [])
    return res

def greedy(info, x, kind, side):
    """leftmost (side='left') / rightmost geodesic from x to the sink: at every vertex the extreme good out-edge."""
    if x == info.sink:
        return ()
    Dx, Dt = dist_from(info, x, kind)
    h = Dx[info.sink]; v = x; path = []
    while v != info.sink:
        order = info.out_right_to_left(v)             # rightmost -> leftmost
        good = [e for e in order if info.head[e] in Dx and info.head[e] in Dt
                and Dx[info.head[e]] == Dx[v] + 1 and Dx[v] + 1 + Dt[info.head[e]] == h]
        e = good[-1] if side == 'left' else good[0]
        path.append(e); v = info.head[e]
    return tuple(path)

def frozen_sides(info, P):
    """Frozen LeftFacesHalf/RightFacesHalf, finite model: internal faces only, adjacency across edges not in P,
    seeds = internal faces on the left (node[2e]) resp. right (node[2e+1]) of EVERY edge of P."""
    Pset = set(P); adj = defaultdict(set)
    for e in range(info.ne):
        if e in Pset: continue
        a, b = info.node[2 * e], info.node[2 * e + 1]
        if a in (EL, ER) or b in (EL, ER): continue
        adj[a].add(b); adj[b].add(a)
    def clo(seeds):
        seen = set(seeds); st = list(seeds)
        while st:
            f = st.pop()
            for g in adj[f]:
                if g not in seen: seen.add(g); st.append(g)
        return seen
    sl = {info.node[2 * e] for e in P} - {EL, ER}
    sr = {info.node[2 * e + 1] for e in P} - {EL, ER}
    return clo(sl), clo(sr)

def side_edges(info, P, faces):
    Pset = set(P)
    return {e for e in range(info.ne) if e in Pset or info.node[2 * e] in faces or info.node[2 * e + 1] in faces}

TAIL = int(os.environ.get('SD_TAIL', '0'))
MUT = bool(os.environ.get('SD_MUT'))
# ------------------------------------------------------------------ A
def check_A(nmax):
    tables, _ = kmsw.cone_tables(nmax)
    maps = geodesic.collect_maps(tables, nmax)
    S = Counter()
    for (n, l, r, code, pm, types) in maps:
        info = Info(pm); ov = outer_vertices(info)
        for x in range(info.nv):
            if x == info.sink: continue
            interior = x not in ov
            for kind in ('LDP', 'SDP'):
                G = geodesics(info, x, kind)
                if not G: continue
                tag = 'interior' if interior else ('source' if x == info.source else 'boundary')
                S[tag + ' (map,x,kind)'] += 1
                # side sets for every geodesic
                sides = {p: frozen_sides(info, p) for p in G}
                for p, (Lf, Rf) in sides.items():
                    S[tag + ' L&R nonempty' if (Lf & Rf) else tag + ' L&R empty'] += 1
                for side in ('left', 'right'):
                    # frozen "q-most": every geodesic inside the closed far side of p (left -> right side)
                    cand = [p for p in G if all(set(q) <= side_edges(info, p, sides[p][1] if side == 'left' else sides[p][0]) for q in G)]
                    g = greedy(info, x, kind, side)
                    if len(G) >= 2:
                        S[f'{tag} ties(>=2 geodesics)'] += 1 if side == 'left' else 0
                        S[f'{tag} ties: frozen-{side} not unique'] += (len(cand) != 1)
                        S[f'{tag} ties: frozen-{side} unique & = greedy'] += (len(cand) == 1 and cand[0] == g)
                    else:
                        S[f'{tag} single geodesic: frozen ok'] += (cand == [G[0]])
    return S

# ------------------------------------------------------------------ chain of cut vertices
def cut_chain(steps):
    N = len(steps)
    L, R = kmsw.walk_coords(steps)
    stages = kmsw.run_walk_stages(steps, track=True)
    cuts = [n for n in range(1, N + 1)
            if all(R[n] <= R[j] - 1 for j in range(n)) and all(L[j] >= L[n] for j in range(n, N + 1))]
    return stages, cuts

def info_of(stage):
    pm = PMap.from_stage(stage)
    return Info(pm)

def reach_avoiding(info, x, avoid, target):
    seen = {x}; st = [x]
    if x == avoid: return False
    while st:
        v = st.pop()
        for e in info.out[v]:
            w = info.head[e]
            if w == avoid or w in seen: continue
            seen.add(w); st.append(w)
    return target in seen

def random_laws():
    return ['A', 'C', 'E', 'F']

def sample_walk(rng, law, U, N):
    step = walksim.hhat_sampler(law, U); x = 0; steps = []
    for _ in range(N):
        a, b = step(rng, x); x += a; steps.append((a, b))
    return steps

def check_B(num, N, seed=1):
    rng = random.Random(seed); S = Counter()
    for lawname in random_laws():
        law = walksim.Law(lawname); U = walksim.Uarr(law, 4000)
        for _ in range(num):
            steps = sample_walk(rng, law, U, N)
            stages, cuts = cut_chain(steps)
            cuts = [n for n in cuts if n >= 2]
            if len(cuts) < 3: continue
            S['windows with >=3 cut vertices'] += 1
            try:
                infos = [info_of(stages[n - 1]) for n in cuts]
            except AssertionError as ex:
                S['info assertion'] += 1; continue
            J = len(cuts) - 1; IJ = infos[J]
            lam = lambda n: stages[N].E[stages[N].lam[n]][0]
            sinks = [IJ.sink if j == J else infos[j].sink for j in range(len(cuts))]
            for j in range(J):
                Ij = infos[j]
                # vertices of B_j are vertex ids of the stage; Info re-numbers vertices: map through stage edges
                vmap_j = {}   # stage vertex id -> Info vertex id in B_j
                for e in range(Ij.ne):
                    vmap_j[stages[cuts[j] - 1].E[e][0]] = Ij.tail[e]; vmap_j[stages[cuts[j] - 1].E[e][1]] = Ij.head[e]
                vmap_J = {}
                for e in range(IJ.ne):
                    vmap_J[stages[cuts[J] - 1].E[e][0]] = IJ.tail[e]; vmap_J[stages[cuts[J] - 1].E[e][1]] = IJ.head[e]
                cj_stage = [sv for sv, iv in vmap_j.items() if iv == Ij.sink][0]
                for sx, ix in vmap_j.items():
                    if ix == Ij.sink: continue
                    jx = vmap_J[sx]; cj_J = vmap_J[cj_stage]
                    S['(x, j<J) pairs'] += 1
                    S['cut property: every path x->c_J passes c_j'] += (not reach_avoiding(IJ, jx, cj_J, IJ.sink))
                    for kind in ('LDP', 'SDP'):
                        DxJ, DtJ = dist_from(IJ, jx, kind)
                        Dxj, Dtj = dist_from(Ij, ix, kind)
                        add = DxJ[IJ.sink] == Dxj[Ij.sink] + dist_from(IJ, cj_J, kind)[0][IJ.sink]
                        S[f'{kind} additivity XDP(x,c_J)=XDP(x,c_j)+XDP(c_j,c_J)'] += add
                        for side in ('left', 'right'):
                            gJ = greedy(IJ, jx, kind, side); gj = greedy(Ij, ix, kind, 'right' if (MUT and side == 'left') else ('left' if MUT else side))
                            ok = gJ[:len(gj)] == gj and (len(gj) == 0 or IJ.head[gj[-1]] == cj_J)
                            S[f'{kind} {side}most prefix consistency'] += ok
                            S['total ' + kind + ' ' + side] += 1
    return S

# ------------------------------------------------------------------ C and D
def coalescence(p, q, info):
    """smallest (th_minus, th) with p[t+th_minus] == q[t+th] for all t (edge sequences, both end at the sink)."""
    for a in range(len(p) + 1):
        for b in range(len(q) + 1):
            if len(p) - a == len(q) - b and p[a:] == q[b:]:
                return a, b
    return None

def increments(info, boundary, kind, side):
    """boundary: list of Info vertices x_0..x_K on a boundary path.  Returns [(X(k)-X(k-1), theta_k-theta_k^-)]."""
    out = []
    sink = info.sink
    for k in range(1, len(boundary)):
        a, b = boundary[k - 1], boundary[k]
        if a == sink or b == sink: break
        pa = greedy(info, a, kind, side); pb = greedy(info, b, kind, side)
        th = coalescence(pa, pb, info)
        dxa = dist_from(info, a, kind)[0][sink]; dxb = dist_from(info, b, kind)[0][sink]
        out.append((dxb - dxa, None if th is None else th[1] - th[0], k))
    return out

def check_C(num, N, seed=2):
    rng = random.Random(seed); S = Counter()
    for lawname in random_laws():
        law = walksim.Law(lawname); U = walksim.Uarr(law, 4000)
        for _ in range(num):
            steps = sample_walk(rng, law, U, N)
            stages, cuts = cut_chain(steps)
            cuts = [n for n in cuts if n >= 2]
            if len(cuts) < 2: continue
            info = info_of(stages[cuts[-1] - 1])
            ULv = [info.tail[e] for e in info.UL] + [info.head[info.UL[-1]]]
            LRv = [info.tail[e] for e in info.LR] + [info.head[info.LR[-1]]]
            for kind in ('LDP', 'SDP'):
                for side in ('left', 'right'):
                    for name, bd in (('right boundary x_k (Thm 1.7)', LRv), ('left boundary y_k (Prop 1.8)', ULv)):
                        for dX, dth, k in increments(info, bd, kind, side):
                            S[f'{name} {kind} {side}-most: increments tested'] += 1
                            S[f'{name} {kind} {side}-most: Lemma 4.8 identity'] += (dX == (-dth if MUT else dth))
                            if name.startswith('right'):
                                S[f'{name} {kind} {side}-most: (iii) bound'] += (dX <= -1 if kind == 'LDP' else dX >= -1)
    return S

def check_D(num, N, lawname, kind, seed=3, minJ=int(os.environ.get("SD_MINJ", "4"))):
    rng = random.Random(seed); law = walksim.Law(lawname); U = walksim.Uarr(law, 4000)
    rows = []
    for _ in range(num):
        steps = sample_walk(rng, law, U, N)
        stages, cuts = cut_chain(steps); cuts = [n for n in cuts if n >= 2]
        if len(cuts) < minJ: continue
        # stabilisation: the increments of x_1..x_3 computed at the last two cut vertices must agree
        res = []
        for J in (len(cuts) - 1 - TAIL - 1, len(cuts) - 1 - TAIL):
            info = info_of(stages[cuts[J] - 1])
            LRv = [info.tail[e] for e in info.LR] + [info.head[info.LR[-1]]]
            inc = increments(info, LRv, kind, 'left')
            res.append([d for d, _, _ in inc[:3]])
        if len(res[0]) == 3 and res[0] == res[1]:
            rows.append(tuple(res[1]))
    return rows

def chi2_indep(pairs, cap=3):
    ct = Counter((min(a, cap), min(b, cap)) for a, b in pairs)
    ra = Counter(); rb = Counter()
    for (a, b), c in ct.items(): ra[a] += c; rb[b] += c
    n = len(pairs); chi = 0.0
    for a in ra:
        for b in rb:
            e = ra[a] * rb[b] / n
            if e > 0: chi += (ct.get((a, b), 0) - e) ** 2 / e
    return chi, (len(ra) - 1) * (len(rb) - 1)

# ------------------------------------------------------------------ A': candidate repair (barrier = extreme directed path from x)
def sides_barrier(info, P, B, left_seed):
    """Faces right (left_seed=False) / left of P reachable without crossing P or the barrier path B."""
    bar = set(P) | set(B); adj = defaultdict(set)
    for e in range(info.ne):
        if e in bar: continue
        a, b = info.node[2 * e], info.node[2 * e + 1]
        if a in (EL, ER) or b in (EL, ER): continue
        adj[a].add(b); adj[b].add(a)
    seeds = {info.node[2 * e + (0 if left_seed else 1)] for e in P if e not in set(B)} - {EL, ER}
    seen = set(seeds); st = list(seeds)
    while st:
        f = st.pop()
        for g in adj[f]:
            if g not in seen: seen.add(g); st.append(g)
    return seen

def extreme_path(info, x, side):
    v = x; path = []
    while v != info.sink:
        order = info.out_right_to_left(v)
        e = order[0] if side == 'right' else order[-1]
        path.append(e); v = info.head[e]
    return tuple(path)

def check_Aprime(nmax):
    tables, _ = kmsw.cone_tables(nmax)
    S = Counter()
    for (n, l, r, code, pm, types) in geodesic.collect_maps(tables, nmax):
        info = Info(pm); ov = outer_vertices(info)
        for x in range(info.nv):
            if x == info.sink: continue
            tag = 'interior' if x not in ov else ('source' if x == info.source else 'boundary')
            for kind in ('LDP', 'SDP'):
                G = geodesics(info, x, kind)
                if len(G) < 2: continue
                for side in ('left', 'right'):
                    B = extreme_path(info, x, 'right' if side == 'left' else 'left')
                    cand = []
                    for p in G:
                        F = sides_barrier(info, p, B, left_seed=(side == 'right'))
                        if all(set(q) <= side_edges(info, p, F) for q in G): cand.append(p)
                    g = greedy(info, x, kind, side)
                    S[f"{tag} ties {side}: barrier-version unique and = greedy"] += (cand == [g])
                    S[f"{tag} ties {side}: barrier-version total"] += 1
    return S

if __name__ == '__main__':
    which = sys.argv[1]
    t0 = time.time()
    if which == 'A':
        S = check_A(int(sys.argv[2]))
        for k in sorted(S): print(f'{k}: {S[k]}')
    elif which == 'Ap':
        S = check_Aprime(int(sys.argv[2]))
        for k in sorted(S): print(f'{k}: {S[k]}')
    elif which == 'B':
        S = check_B(int(sys.argv[2]), int(sys.argv[3]))
        for k in sorted(S): print(f'{k}: {S[k]}')
    elif which == 'C':
        S = check_C(int(sys.argv[2]), int(sys.argv[3]))
        for k in sorted(S): print(f'{k}: {S[k]}')
    elif which == 'D':
        num, N, lawname, kind = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
        rows = check_D(num, N, lawname, kind)
        n = len(rows); print('law', lawname, kind, 'stable windows:', n)
        for k in range(3):
            c = Counter(r[k] for r in rows)
            print(f'  X({k+1})-X({k}) pmf:', {v: round(c[v] / n, 3) for v in sorted(c)})
        print('  chi2(X1,X2) indep:', chi2_indep([(r[0], r[1]) for r in rows]), ' chi2(X2,X3):', chi2_indep([(r[1], r[2]) for r in rows]),
              ' chi2(X1,X3):', chi2_indep([(r[0], r[2]) for r in rows]))
    print(f'[{which}] {time.time()-t0:.1f}s')

