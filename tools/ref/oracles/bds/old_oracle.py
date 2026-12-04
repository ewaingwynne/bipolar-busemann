import os, random, sys
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, 'tools/ref/oracles')
import s171_oracle as S, walksim, kmsw
from rigid_oracle import Sub, side_edges
from collections import defaultdict

def run(walks, seed, laws, K, N):
    rng = random.Random(seed); st = defaultdict(int); bad = []
    for lawname in laws:
        law = walksim.Law(lawname)
        for _ in range(walks):
            steps = [law.sample(rng) for _ in range(N)]
            try: H = S.Half(steps, K)
            except AssertionError: st['skip window'] += 1; continue
            ks = sorted(k for k in H.xs if -K <= k <= K)
            if len(ks) < 3: st['skip few'] += 1; continue
            lo, hi = min(ks), max(ks)
            src = set(H.xs[k] for k in range(lo, hi + 1))
            cuts, _ = H.cuts(src)
            if len(cuts) < 8: st['skip cuts'] += 1; continue
            wstar = cuts[len(cuts) // 2]
            sink = H.W.E[H.st.UL[-1]][1]
            oc = kmsw.outer_cycle(H.st.UL, H.st.UR, H.st.LR, H.st.LL)
            fullS = Sub(H, list(range(len(H.W.E))), oc[0])
            # stage times
            s = kmsw.Stage.initial(0, False)
            nE = [len(s.E)]; tail = [s.E[s.UL[-1]][0]]; lam=[s.UL[-1]]
            for stp in steps[:N//3]:
                s = s.step(stp); nE.append(len(s.E)); tail.append(s.E[s.UL[-1]][0]); lam.append(s.UL[-1])
            tau = {}
            for k in range(lo, hi + 1):
                for n, t in enumerate(tail):
                    if t == H.xs[k]: tau[k] = n; break
            for kind in ('ldp', 'sdp'):
                dd = fullS.dist_to(sink, kind)
                for left in (True, False):
                    for k in range(lo, hi + 1):
                        if k not in tau: continue
                        P = fullS.geodesic(H.xs[k], sink, dd, left)
                        if P is None: continue
                        pre = []
                        for f_ in P:
                            pre.append(f_)
                            if H.W.E[f_][1] == wstar: break
                        if any(H.W.E[f_][1] in H.frontier for f_ in pre[:-1]) or H.pos[H.W.E[P[-1]][1]] < H.pos[wstar]:
                            st['skip frontier'] += 1; continue
                        n = tau[k]; old = set(range(nE[n])) - {lam[n]}; st['lam new' if lam[n]==nE[n]-1 else 'lam old']+=1; st['lam in P']+= lam[n] in P
                        L = side_edges(fullS, P, False); R = side_edges(fullS, P, True)
                        # note: side_edges(right=True) = right side
                        st['inst'] += 1
                        if k >= 0:
                            miss = old - L
                            st['k>=0 old<=left fails'] += bool(miss)
                            if miss: bad.append(('L', lawname, kind, left, k, n, sorted(miss)[:6], P[:3]))
                            st['k>=0 old&right (excl P)'] += bool((old & R) - set(P))
                        if k <= 0:
                            miss = old - R
                            st['k<=0 old<=right fails'] += bool(miss)
                            if miss: bad.append(('R', lawname, kind, left, k, n, sorted(miss)[:6], P[:3]))
                            st['k<=0 old&left (excl P)'] += bool((old & L) - set(P))
    return st, bad
if __name__ == '__main__':
    st, bad = run(int(sys.argv[1]), int(sys.argv[2]), ['A','B','C','F'], 4, int(sys.argv[3]))
    for k in sorted(st): print(k, st[k])
    for b in bad[:10]: print(b)
