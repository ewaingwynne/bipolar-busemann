#!/usr/bin/env python3
"""GEO-D finite oracle.  Reads tools/ref/{kmsw,walksim,locallimit}.py only.
Builds ξ on a window [-T,T], its stage map, the mirror map (rotation inverted, same edges, tm = identity on edge ids),
and checks geo_root, geo_quad, geo_past, plus Sub213 sanity (orientation conventions)."""
import sys, os, random
from collections import Counter, defaultdict
sys.path.insert(0, '/home/ewain/bipolar-busemann/tools/ref')
import kmsw, walksim, locallimit
from locallimit import Window as LWindow, gen_walk

class PM:
    """map given by tail/head/sigma (ccw successor of darts).  phi = sigma^{-1} o alpha.  left face of e = phi-cycle of 2e."""
    def __init__(self, tail, head, sig, outer_darts, nonfinal):
        self.tail, self.head, self.sig = tail, head, sig
        D = len(sig)
        self.D = D
        self.sigin = [0]*D
        for d, s in enumerate(sig): self.sigin[s] = d
        self.phi = [self.sigin[d ^ 1] for d in range(D)]
        self.fid = [-1]*D
        nf = 0
        for d in range(D):
            if self.fid[d] < 0:
                x = d
                while self.fid[x] < 0:
                    self.fid[x] = nf; x = self.phi[x]
                nf += 1
        self.nf = nf
        self.outer_face = self.fid[outer_darts[0]]
        assert all(self.fid[d] == self.outer_face for d in outer_darts), "outer darts not one face"
        self.outer_vertices = set()
        for d in range(D):
            if self.fid[d] == self.outer_face:
                self.outer_vertices.add(self.origin(d))
        self.nonfinal = set(nonfinal)
        self.at = defaultdict(list)
        for d in range(D): self.at[self.origin(d)].append(d)
        self._adj = None
    def origin(self, d): return self.tail[d >> 1] if d % 2 == 0 else self.head[d >> 1]
    def lf(self, e): return self.fid[2*e]
    def rf(self, e): return self.fid[2*e+1]
    # selectors: return edge or None.  need exactly one candidate
    def _one(self, cands):
        return cands[0] >> 1 if len(cands) == 1 else None
    def left_out(self, v):  return self._one([d for d in self.at[v] if d % 2 == 0 and self.sig[d] % 2 == 1])
    def right_out(self, v): return self._one([d for d in self.at[v] if d % 2 == 0 and self.sigin[d] % 2 == 1])
    def left_in(self, v):   return self._one([d for d in self.at[v] if d % 2 == 1 and self.sigin[d] % 2 == 0])
    def right_in(self, v):  return self._one([d for d in self.at[v] if d % 2 == 1 and self.sig[d] % 2 == 0])
    def fwd(self, v, sel):
        es = []
        seen = set()
        if v in self.nonfinal: return es, False
        while v not in self.nonfinal:
            e = (self.left_out if sel == 'L' else self.right_out)(v)
            if e is None and not any(d % 2 == 0 for d in self.at[v]): return es, True   # sink of the window
            if e is None or e in seen: return es, False
            seen.add(e); es.append(e); v = self.head[e]
        return es, True
    def bwd(self, v, sel):
        es = []; seen = set()
        if v in self.nonfinal: return es, False
        while v not in self.nonfinal:
            e = (self.left_in if sel == 'L' else self.right_in)(v)
            if e is None and not any(d % 2 == 1 for d in self.at[v]): return es, True   # source of the window
            if e is None or e in seen: return es, False
            seen.add(e); es.append(e); v = self.tail[e]
        return es, True
    def faces_side(self, P, side):
        """LeftFaces/RightFaces(P): dual-closure avoiding P and the outer face."""
        P = set(P)
        seeds = {(self.lf(e) if side == 'L' else self.rf(e)) for e in P} - {self.outer_face}
        if self._adj is None:
            adj = defaultdict(list)
            for e in range(len(self.tail)):
                a, b = self.lf(e), self.rf(e)
                adj[a].append((b, e)); adj[b].append((a, e))
            self._adj = adj
        seen = set(seeds); st = list(seeds)
        while st:
            f = st.pop()
            for g, e in self._adj[f]:
                if e in P or g == self.outer_face or g in seen: continue
                seen.add(g); st.append(g)
        return seen
    def borders(self, S):
        return {e for e in range(len(self.tail)) if self.lf(e) in S or self.rf(e) in S}

def paths_at(M, e):
    """(betaL, beta, betaR) as lists of edges (truncated at outer vertices) and validity flag for lambda_n = e."""
    bL, o1 = M.bwd(M.tail[e], 'L')
    bV, o2 = M.fwd(M.tail[e], 'L')
    bR, o3 = M.fwd(M.head[e], 'R')
    return bL, bV, bR, (o1 and o2 and o3)

def future(M, e, pa=None):
    bL, bV, bR, ok = pa or paths_at(M, e)
    P = set(bL) | {e} | set(bR)
    LF = M.faces_side(P, 'L')
    RF = M.faces_side(P, 'R')
    assert not (LF & RF), "Jordan fails"
    fut = {e} | set(bR) | (M.borders(LF) - set(bL))
    pst = {e} | set(bL) | (M.borders(RF) - set(bR))
    return fut, pst, ok

def hat(M, e, pa=None):
    bL, bV, bR, ok = pa or paths_at(M, e)
    fut, pst, _ = future(M, e, (bL, bV, bR, ok))
    P2 = set(bL) | set(bV)
    LF = M.faces_side(P2, 'L'); RF = M.faces_side(P2, 'R')
    assert not (LF & RF), "Jordan fails (beta^L u beta)"
    bord_r = M.borders(RF); bord_l = M.borders(LF)
    h = {t for t in fut if t in set(bV) or t in bord_r}
    hp = set(bL) | set(bV) | {t for t in fut if t in bord_l}
    return h, hp, ok

def build(xi, a, b):
    W = LWindow(xi, a, b)
    E = W.E
    tail = [r[0] for r in E]; head = [r[1] for r in E]
    sig = [W.sigma(d) for d in range(W.D)]
    # outer darts: those on the outer cycle of the stage
    outer = list(kmsw.outer_cycle(W.st.UL, W.st.UR, W.st.LR, W.st.LL))
    nonfinal = set()
    for e in list(W.st.UL) + list(W.st.UR):
        nonfinal.add(E[e][0]); nonfinal.add(E[e][1])
    Mx = PM(tail, head, sig, outer, nonfinal)
    sigm = [W.sigma_inv(d) for d in range(W.D)]
    Mm = PM(tail, head, sigm, [d ^ 1 for d in outer], nonfinal)
    return W, Mx, Mm


def eta_times(W, K=70):
    """times of the mirror map eta along the chain from lambda_0 (edge ids), via locallimit's local rules; stops at first failure."""
    M = locallimit.MirrorWindow(W)
    e0 = W.eid[0]
    tm = {e0: 0}
    e = e0
    for k in range(1, K + 1):
        try:
            ne = locallimit.rule_succ(M, e)
            if ne is None: break
            st = locallimit.rule_step(M, ne)
            if locallimit.rule_pred(M, ne, st) != e: break
        except Exception:
            break
        tm[ne] = k; e = ne
    e = e0
    for k in range(-1, -K - 1, -1):
        try:
            st = locallimit.rule_step(M, e)
            pe = locallimit.rule_pred(M, e, st)
            if pe is None: break
            st2 = locallimit.rule_step(M, pe)
            if locallimit.rule_succ(M, pe) != e: break
        except Exception:
            break
        tm[pe] = k; e = pe
    return tm

def valid_root(M, tm_central_by_edge, e, S):
    """Sub213 geometric future/past of root e equals the time order on the edges with known time in [-S,S] (given by dict edge->time)."""
    # root time
    n = tm_central_by_edge[e]
    fut, pst, ok = future(M, e)
    if not ok: return False
    for f, t in tm_central_by_edge.items():
        if (f in fut) != (t >= n) or (f in pst) != (t <= n): return False
    return True

def analyse(xi, T, S):
    """per-window results as sets of xi-times of central edges (|t|<=S); None if the window is unusable."""
    W, Mx, Mm = build(xi, -T, T)
    tm = W.time
    C = {e for e, t in tm.items() if abs(t) <= S}
    T_of = lambda es: frozenset(tm[e] for e in es if e in C)
    out = {}
    # Sub213 sanity for xi
    sub = []
    for n in range(-3, 4):
        e = W.eid[n]
        fut, pst, ok = future(Mx, e)
        if not ok: sub.append((n, None)); continue
        sub.append((n, (T_of(fut) == frozenset(t for t in range(-S, S+1) if t >= n),
                        T_of(pst) == frozenset(t for t in range(-S, S+1) if t <= n))))
    out['sub213'] = sub
    e0 = W.eid[0]
    x1 = Mx.head[e0]
    out['x1_final'] = x1 not in Mx.nonfinal
    if not out['x1_final']: return out
    etau = Mx.right_out(x1); ebar = Mm.right_out(x1); mleft = Mm.left_out(x1)
    if etau is None or ebar is None or mleft is None: out['x1_final'] = False; return out
    et = eta_times(W)
    txi = {e: t for e, t in tm.items() if abs(t) <= S}
    tet = {e: t for e, t in et.items() if abs(t) <= S}
    out['eta_chain'] = len(et)
    # validity: Sub213 reconstruction matches the true time order for the four roots used (xi: e0, etau; eta: e0, ebar)
    v = valid_root(Mx, txi, e0, S) and (etau in txi and valid_root(Mx, txi, etau, S))
    v2 = valid_root(Mm, tet, e0, S) and (ebar in tet and valid_root(Mm, tet, ebar, S))
    out['valid_xi'] = v; out['valid_eta'] = v2
    out['root'] = (mleft == etau and etau is not None)
    out['tau1'] = tm.get(etau)
    hx, hpx, okx = hat(Mx, etau)
    hm, hpm, okh = hat(Mm, ebar)
    out['paths_ok'] = okx and okh
    out['hx'] = T_of(hx); out['hm'] = T_of(hm)
    futm, pstm, okm = future(Mm, e0)
    bR0 = set(Mm.fwd(Mm.head[e0], 'R')[0])
    allowed = pstm | bR0
    out['hpx'] = T_of(hpx)
    out['past_viol'] = T_of(hpx - allowed)
    out['past_viol_all'] = len(hpx - allowed)
    # CMP: RF(rightmost in-path to xbar_1 u B) subset RF(pathTimes eta 0)
    RIn, ok1 = Mm.bwd(x1, 'R'); Bv, ok2 = Mm.fwd(x1, 'R')
    bL0, ok3 = Mm.bwd(Mm.tail[e0], 'L')
    P1 = set(RIn) | set(Bv); P0 = set(bL0) | {e0} | set(Bv)
    out['cmp_ok_paths'] = ok1 and ok2 and ok3
    RF1 = Mm.faces_side(P1, 'R'); RF0 = Mm.faces_side(P0, 'R')
    out['cmp'] = RF1 <= RF0
    out['cmp_sizes'] = (len(RF1), len(RF0))
    # (S): every edge of RIn has right face in RF0 ; (D): right face of edges of P0 minus P1 not in RF1
    out['S'] = all(Mm.rf(e) in RF0 for e in RIn)
    out['D'] = all(Mm.rf(e) not in RF1 for e in (P0 - P1))
    out['RIn_len'] = len(RIn)
    out['okm'] = okm
    out['sizes'] = (len(hx), len(hm), len(hpx))
    out['past_on_bR0'] = len((hpx & bR0) & C)
    out['past_in_pst_not_bR'] = len((hpx & pstm) - bR0 & C)
    out['pstm_not_hpx'] = len(((pstm - hpx)) & C)
    # negative controls: wrong root in eta
    h_ctrl1, _, _ = hat(Mm, mleft)
    h_ctrl2, _, _ = hat(Mm, e0)
    out['ctrl_mleft_differs'] = T_of(h_ctrl1) != out['hx']
    out['ctrl_e0_differs'] = T_of(h_ctrl2) != out['hx']
    # time-order check for the eta side: tau-bar_1 is the eta-time of ebar
    out['taubar'] = et.get(ebar)
    return out

def run2(law, T1, T2, trials, seed, S=15):
    rng = random.Random(seed)
    nu = walksim.make_law(law)
    cnt = Counter(); bad = []
    for tr in range(trials):
        xi = gen_walk(nu, -T2, T2, rng)
        a = analyse(xi, T1, S); b = analyse(xi, T2, S)
        cnt['windows'] += 1
        # Sub213 sanity: count (n) where result stable and wrong
        for (n, ra), (n2, rb) in zip(a['sub213'], b['sub213']):
            if ra is None or rb is None: continue
            cnt['sub213_checked'] += 1
            if ra == rb:
                cnt['sub213_stable'] += 1
                if ra != (True, True): cnt['sub213_STABLE_MISMATCH'] += 1; bad.append(('sub213', law, tr, n))
        if not (a['x1_final'] and b['x1_final']): cnt['x1_nonfinal'] += 1; continue
        cnt['root_checked'] += 1
        if not (a['root'] and b['root']): cnt['root_FAIL'] += 1; bad.append(('root', law, tr))
        if not (a['paths_ok'] and b['paths_ok'] and a['okm'] and b['okm']): cnt['paths_notok'] += 1; continue
        if not (b['valid_xi'] and b['valid_eta']): cnt['invalid_root_skip'] += 1; cnt['invalid_but_quad_mismatch'] += (b['hx'] != b['hm']); cnt['invalid_but_past_viol'] += bool(b['past_viol']); continue
        cnt['valid_windows'] += 1
        if a['hx'] == b['hx'] and a['hm'] == b['hm'] and a['hpx'] == b['hpx'] and a['past_viol'] == b['past_viol']:
            cnt['stable_windows'] += 1
            cnt['stable_central_hat_edges'] += len(b['hx'])
            cnt['stable_central_hat_p_edges'] += len(b['hpx'])
            if b['hx'] != b['hm']:
                cnt['QUAD_FAIL'] += 1; bad.append(('quad', law, tr, sorted(b['hx'] ^ b['hm'])))
            else: cnt['quad_ok'] += 1
            if b['past_viol']:
                cnt['PAST_FAIL'] += 1; bad.append(('past', law, tr, sorted(b['past_viol'])))
            else: cnt['past_ok'] += 1
            cnt['nonempty_hat'] += (len(b['hx']) > 0)
            cnt['past_edges_on_betaR0'] += b['past_on_bR0']; cnt['past_edges_in_past_not_bR'] += b['past_in_pst_not_bR']
            cnt['ctrl_mleft_differs'] += b['ctrl_mleft_differs']; cnt['ctrl_e0_differs'] += b['ctrl_e0_differs']
            cnt['windows_taubar_known'] += (b['taubar'] is not None)
            if b['cmp_ok_paths']:
                cnt['cmp_checked'] += 1
                cnt['cmp_holds'] += b['cmp']; cnt['S_holds'] += b['S']; cnt['D_holds'] += b['D']
                cnt['cmp_nontrivial'] += (len(b['cmp_sizes']) and b['RIn_len'] >= 2)
        else:
            cnt['unstable_skip'] += 1
            cnt['unstable_quad_mismatch_at_big'] += (b['hx'] != b['hm'])
            cnt['unstable_past_viol_at_big'] += bool(b['past_viol'])
    return cnt, bad

if __name__ == '__main__':
    law = sys.argv[1]; T1 = int(sys.argv[2]); T2 = int(sys.argv[3]); trials = int(sys.argv[4]); seed = int(sys.argv[5])
    cnt, bad = run2(law, T1, T2, trials, seed, S=int(sys.argv[6]) if len(sys.argv)>6 else 15)
    print(law, 'T=%d/%d' % (T1, T2), dict(cnt))
    for b in bad[:8]: print('  BAD', b)
