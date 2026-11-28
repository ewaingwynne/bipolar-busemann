#!/usr/bin/env python3
"""HREG-S2 oracle: R1 (region identity / future containment), R2 (UR positional), plus end-to-end stD check."""
import sys, random
from collections import Counter
sys.path.insert(0, '/home/ewain/bipolar-busemann/tools/ref')
sys.path.insert(0, '/home/ewain/bipolar-busemann/.lake/probes/hreg')
import kmsw, walksim, locallimit
from locallimit import Window as LWindow, gen_walk
from geo_oracle_base import PM, paths_at, future, hat, build, eta_times, valid_root

def stage_PM(W):
    E = W.E
    tail = [r[0] for r in E]; head = [r[1] for r in E]
    sig = [W.sigma(d) for d in range(W.D)]
    outer = list(kmsw.outer_cycle(W.st.UL, W.st.UR, W.st.LR, W.st.LL))
    return PM(tail, head, sig, outer, set())

def lean_right_in(M, W, v):
    outer = W.outer_darts
    def pb(d): return d % 2 == 1 and not W.E[d >> 1][2]
    c = [d for d in M.at[v] if pb(d) and d not in outer and (M.sig[d] == d or not pb(M.sig[d]))]
    return c[0] >> 1 if len(c) == 1 else None

def st_right_in(M, v, W):
    es = []; seen = set()
    while True:
        e = lean_right_in(M, W, v)
        if e is None or e in seen: break
        seen.add(e); es.append(e); v = M.tail[e]
    return es

def stD(W):
    """stage-level region of the interface (stP, stD) for the stage W.st; returns (P, D) as edge-id sets"""
    M = stage_PM(W)
    st = W.st
    act = st.UL[-1]
    P = set(st_right_in(M, M.head[act], W)) | set(st.UR)
    RF = M.faces_side(P, 'R')
    D = set(P) | M.borders(RF)
    return P, D, M

def r2(xi, T):
    """UR of m_{-T,0} versus rightmost path from head(lambda_0) in m_{-T,T}"""
    W0 = LWindow(xi, -T, 0); W1 = LWindow(xi, -T, T)
    M1 = stage_PM(W1)
    e0 = W1.eid[0]
    assert W0.st.UL[-1] == e0
    UR = list(W0.st.UR)
    # walk the rightmost out path in the big window while edges are non-missing
    path = []; v = M1.head[e0]
    while True:
        e = M1.right_out(v)
        if e is None or W1.E[e][2] or e in path: break
        path.append(e); v = M1.head[e]
    n = min(len(UR), len(path))
    return len(UR), len(path), UR[:n] == path[:n], sum(1 for e in UR if not W1.E[e][2])

def analyse(xi, T, S, Tst):
    W, Mx, Mm = build(xi, -T, T)
    tm = W.time
    out = {'ok': False}
    e0 = W.eid[0]; x1 = Mx.head[e0]
    if x1 in Mx.nonfinal: return out
    etau = Mx.right_out(x1); ebar = Mm.right_out(x1); mleft = Mm.left_out(x1)
    if etau is None or ebar is None or mleft is None or mleft != etau: return out
    et = eta_times(W, K=3 * S + Tst)
    txi = {e: t for e, t in tm.items() if abs(t) <= S}
    tet = {e: t for e, t in et.items() if abs(t) <= S}
    if not (valid_root(Mx, txi, e0, S) and etau in txi and valid_root(Mx, txi, etau, S)): return out
    if not (valid_root(Mm, tet, e0, S) and ebar in tet and valid_root(Mm, tet, ebar, S)): return out
    bL, bV, bR, okp = paths_at(Mx, etau)
    if not okp: return out
    fut, pst, _ = future(Mx, etau, (bL, bV, bR, okp))
    h, hp, _ = hat(Mx, etau, (bL, bV, bR, okp))
    P = set(bL) | set(bV)
    P2 = set(bL) | {etau} | set(bR)
    LFx = Mx.faces_side(P, 'L'); LF2 = Mx.faces_side(P2, 'L')
    # faces as frozenset of darts for cross-map comparison
    def fset(M, F): return {frozenset(d for d in range(M.D) if M.fid[d] == f) for f in F}
    out['ok'] = True
    out['contain'] = LFx <= LF2                      # S2b (xi form)
    out['border_in_fut'] = (Mx.borders(LFx) - set(bL)) <= fut
    # mirror form: Right_eta(P) and pastRegion
    RFm = Mm.faces_side(P, 'R')
    # mirror faces = xi faces with darts flipped
    out['face_mirror'] = {frozenset(d ^ 1 for d in f) for f in fset(Mm, RFm)} == fset(Mx, LFx)
    futm, pstm, okm = future(Mm, e0)
    C = {e for e in et if abs(et[e]) <= S and e in tm and abs(tm[e]) <= S}
    past_eta = {e for e in et if et[e] <= 0}
    pastRegion = P | (Mm.borders(RFm) & past_eta)
    pastRegion_nocut = P | Mm.borders(RFm)
    out['region_eq'] = (pastRegion & C) == (hp & C)
    out['region_nocut_eq'] = (pastRegion_nocut & C) == (hp & C)
    out['nC'] = len(hp & C)
    out['hpC'] = frozenset(et[e] for e in hp & C)
    # end-to-end: eta stage m_{a,0}
    a = -Tst
    need = range(a + 1, 1)
    inv = {t: e for e, t in et.items()}
    if all(t in inv for t in range(a, 1)):
        M = locallimit.MirrorWindow(W)
        try:
            eta = {t: locallimit.rule_step(M, inv[t]) for t in need}
            We = LWindow(eta, a, 0)
            Pst, Dst, Mst = stD(We)
            # eta-times of stage edges (non-missing: time; UR stubs: positional betaR_0 via mirror path)
            RoutM, _ = Mm.fwd(x1, 'R')
            D_times = set(); unk = 0
            for e in Dst:
                if e in We.time: D_times.add(We.time[e])
                elif e in We.st.UR:
                    k = We.st.UR.index(e)
                    if k < len(RoutM) and RoutM[k] in et: D_times.add(et[RoutM[k]])
                    else: unk += 1
                else: unk += 1      # LL stubs in D
            S2 = S // 2
            A_ = {t for t in D_times if abs(t) <= S2 and inv[t] in C}
            B_ = {t for t in out['hpC'] if abs(t) <= S2}
            out['e2e'] = (A_ == B_); out['e2e_n'] = len(B_); out['e2e_unk'] = unk
            out['e2e_diff'] = (sorted(A_ - B_), sorted(B_ - A_), sorted(We.time.get(e, 99) for e in Pst), sorted(et[e] for e in P if e in et))
            # root: UR[0] is ebar
            out['root'] = (len(We.st.UR) > 0 and RoutM and RoutM[0] == ebar)
        except Exception as ex:
            out['e2e_exc'] = repr(ex)
    return out

def main():
    law = sys.argv[1]; T1 = int(sys.argv[2]); T2 = int(sys.argv[3]); trials = int(sys.argv[4]); seed = int(sys.argv[5])
    S = int(sys.argv[6]); Tst = int(sys.argv[7])
    rng = random.Random(seed); nu = walksim.make_law(law)
    cnt = Counter(); bad = []
    for tr in range(trials):
        xi = gen_walk(nu, -T2, T2, rng)
        # R2 on xi directly (any law)
        for T in (T1, T2):
            lu, lp, ok, act = r2(xi, T)
            cnt['r2_windows'] += 1; cnt['r2_positions'] += min(lu, lp); cnt['r2_UR_total'] += lu; cnt['r2_UR_active_by_T'] += act
            if not ok: cnt['R2_FAIL'] += 1; bad.append(('r2', tr, T))
        a = analyse(xi, T1, S, Tst); b = analyse(xi, T2, S, Tst)
        if not (a['ok'] and b['ok']): cnt['skip'] += 1; continue
        cnt['valid'] += 1
        if a['hpC'] != b['hpC']: cnt['unstable'] += 1; continue
        cnt['stable'] += 1; cnt['stable_edges'] += b['nC']
        for key in ('contain', 'border_in_fut', 'face_mirror', 'region_eq', 'region_nocut_eq'):
            cnt[key + ('_ok' if b[key] else '_FAIL')] += 1
            if not b[key]: bad.append((key, tr))
        if 'e2e' in b and 'e2e' in a and a.get('e2e_diff') == b.get('e2e_diff'):
            cnt['e2e_checked'] += 1; cnt['e2e_edges'] += b['e2e_n']; cnt['e2e_unk'] += b['e2e_unk']
            cnt['e2e_ok' if b['e2e'] else 'e2e_FAIL'] += 1
            cnt['root_ok' if b['root'] else 'root_FAIL'] += 1
            if not b['e2e']: bad.append(('e2e', tr, b['e2e_diff']))
        elif 'e2e_exc' in b: cnt['e2e_exc'] += 1
        else: cnt['e2e_skip'] += 1
    print(law, dict(cnt))
    for x in bad[:8]: print('  BAD', x)
main()
