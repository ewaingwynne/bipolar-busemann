#!/usr/bin/env python3
"""Numerical sanity checks for the fluctuation-theory design (review/plans/fluctuation-design.md).

Standard library only.  Run as `python3 -I tools/ref/walksim.py <check> [law]`, law in {A, B}.

Step laws (paper (1.6)-(1.8)): nu on I = {(1,-1)} u {(-x,y): x,y >= 0}, nu(-x,y) = c*omega_{y+1,x+1}.
  A : omega_{1,2}=1, omega_{2,1}=0.6, omega_{3,1}=0.2          (finite support, bounded steps)
  B : omega_{a,1}=C a^-3.6 (a>=2), omega_{1,b}=C b^-3.6 (b>=2), omega_{2,2}=0.3  (tail a^-3.6:
      finite 2+eta moments for eta<0.6..., infinite third moment).  The tail is truncated at M=400
      and renormalised, so the law is a finite perturbation of the heavy-tailed one.

Checks (all printed as tables):
  stats     : nu_1, sigma_L, sigma_R, rho, c_U = 2 nu_1/sigma_L^2
  ladder    : law of H_1 vs P[a <= -j]/nu_1 (exact formula) and vs Monte Carlo; E H_1 = sigma_L^2/(2 nu_1)
  U         : U via renewal recursion; harmonicity residual; c(x+1)<=U(x)<=x+1; U(x)/x -> c_U
  persist   : exact P[T>n] by dynamic programming vs the bound sigma/(sqrt2 nu_1^2 sqrt(n+1))
  prop41    : Monte Carlo of the concatenated walk of Lemma 4.13 vs nu(p) U(l_n) on prefixes
  lemma312  : sum_{n in [N/2,N]} P^[A_n cap B_n] by (i) the h-transform sampler with weights 1/U,
              (ii) the free-walk identity E[#{n: A_n, T>n}]; plus tube quantities
  moments   : E^ L^_n / sqrt n, E^ Sum d(L^_j) vs C_d Sum P[T>j]; supermartingale drift of R^
"""
import math
import random
import sys
from bisect import bisect_left


def make_law(name):
    om = {}
    if name == 'A':
        om = {(1, 2): 1.0, (2, 1): 0.6, (3, 1): 0.2}
    elif name == 'B':
        M, kap, th = 400, 3.6, 0.3
        s = sum((a - 1) * a ** (-kap) for a in range(2, M + 1))
        C = (1 - th) / s
        for a in range(2, M + 1):
            om[(a, 1)] = C * a ** (-kap)
            om[(1, a)] = C * a ** (-kap)
        om[(2, 2)] = om.get((2, 2), 0.0) + th
    else:
        raise SystemExit('law must be A or B')
    c = 1.0 / (1.0 + sum(om.values()))
    nu = {(1, -1): c}
    for (a, b), w in om.items():
        nu[(-(b - 1), a - 1)] = nu.get((-(b - 1), a - 1), 0.0) + c * w
    return nu


class Law:
    def __init__(self, name):
        self.name = name
        nu = make_law(name)
        tot = sum(nu.values())
        nu = {k: v / tot for k, v in nu.items()}  # renormalise (matters only for truncated B)
        # recentre exactly?  keep as is; report the residual mean
        self.items = sorted(nu.items())
        self.steps = [k for k, _ in self.items]
        self.probs = [v for _, v in self.items]
        self.cum = []
        s = 0.0
        for p in self.probs:
            s += p
            self.cum.append(s)
        self.nu1 = nu[(1, -1)]
        self.EL = sum(p * a for (a, b), p in self.items)
        self.ER = sum(p * b for (a, b), p in self.items)
        self.varL = sum(p * a * a for (a, b), p in self.items) - self.EL ** 2
        self.varR = sum(p * b * b for (a, b), p in self.items) - self.ER ** 2
        self.cov = sum(p * a * b for (a, b), p in self.items) - self.EL * self.ER
        self.rho = self.cov / math.sqrt(self.varL * self.varR)
        # marginal of a
        self.pa = {}
        for (a, b), p in self.items:
            self.pa[a] = self.pa.get(a, 0.0) + p
        self.minA = min(self.pa)
        self.cU = 2 * self.nu1 / self.varL

    def sample(self, rng):
        i = bisect_left(self.cum, rng.random() * self.cum[-1])
        return self.steps[min(i, len(self.steps) - 1)]

    def tail(self, j):  # P[a <= -j]
        return sum(p for a, p in self.pa.items() if a <= -j)


def hlaw(law, J):
    return [0.0] + [law.tail(j) / law.nu1 for j in range(1, J + 1)]


def Uarr(law, X):
    h = hlaw(law, X)
    U = [1.0] * (X + 1)
    for x in range(1, X + 1):
        U[x] = 1.0 + sum(h[j] * U[x - j] for j in range(1, x + 1))
    return U


# ---------------------------------------------------------------------------------------------
def chk_stats(law):
    print(f'law {law.name}: nu1={law.nu1:.5f}  E L={law.EL:.2e} E R={law.ER:.2e}  '
          f'sigma_L={math.sqrt(law.varL):.4f} sigma_R={math.sqrt(law.varR):.4f} rho={law.rho:.4f}  '
          f'c_U=2nu1/sigma_L^2={law.cU:.5f}  min a={law.minA}')


def chk_ladder(law, N=200000, seed=1):
    rng = random.Random(seed)
    J = 6
    cnt = [0] * (J + 2)
    tot = 0.0
    for _ in range(N):
        L = 0
        while L >= 0:
            a, b = law.sample(rng)
            L += a
        H = -L
        tot += H
        cnt[min(H, J + 1)] += 1
    h = hlaw(law, J)
    print('j   exact P[a<=-j]/nu1   Monte Carlo P[H1=j]')
    for j in range(1, J + 1):
        print(f'{j:2d}  {h[j]:.5f}              {cnt[j] / N:.5f}')
    eh = sum(j * law.tail(j) / law.nu1 for j in range(1, 100000))
    print(f'E[H1]: formula sigma^2/(2nu1)={law.varL / (2 * law.nu1):.4f}  '
          f'sum j P[H1=j] (trunc)={eh:.4f}  MC mean (heavy tail, noisy)={tot / N:.4f}')


def chk_ladderdp(law, nmax=1500):
    """exact (up to the time truncation nmax): P[H1=j] = sum_t sum_e P[L_t=e, T>t] p(-e-j), and the Green function
    g(e) = sum_t P[L_t=e, T>t], which the design claims is constant = 1/nu1 (as nmax -> infinity)."""
    cap = int(12 * math.sqrt(law.varL * nmax)) + 50
    dist = [0.0] * (cap + 1)
    dist[0] = 1.0
    g = [0.0] * (cap + 1)
    items = list(law.pa.items())
    for n in range(0, nmax + 1):
        for e, w in enumerate(dist):
            g[e] += w
        new = [0.0] * (cap + 1)
        for x, w in enumerate(dist):
            if w == 0.0:
                continue
            for a, p in items:
                y = x + a
                if 0 <= y <= cap:
                    new[y] += w * p
        dist = new
    print(f'Green function g(e)=sum_(t<={nmax}) P[L_t=e,T>t] (claim: -> 1/nu1 = {1 / law.nu1:.4f}, slowly from below):')
    print('  ', ' '.join(f'{g[e]:.3f}' for e in (0, 1, 2, 3, 5, 10, 20, 40)))
    print('j  sum_e g(e)p(-e-j)   exact P[a<=-j]/nu1')
    for j in range(1, 7):
        s_ = sum(g[e] * law.pa.get(-(e + j), 0.0) for e in range(cap + 1))
        print(f'{j}  {s_:.5f}            {law.tail(j) / law.nu1:.5f}')


def chk_U(law, X=800):
    U = Uarr(law, X)
    res = 0.0
    for x in range(0, X - 1):
        s = 0.0
        for a, p in law.pa.items():
            if x + a >= 0 and x + a <= X:
                s += p * U[x + a]
        res = max(res, abs(s - U[x]))
    mu = law.varL / (2 * law.nu1)
    print(f'max harmonicity residual over x<{X - 1}: {res:.2e}')
    print(f'U(0)={U[0]}; monotone: {all(U[i] <= U[i + 1] for i in range(X))}; '
          f'subadd viol: {sum(1 for x in range(0, 120) for y in range(0, 120) if x + y <= X and U[x + y] > U[x] + U[y] + 1e-9)}')
    print(f'bounds (x+1)/mu <= U(x) <= x+1 : ok = {all((x + 1) / mu - 1e-9 <= U[x] <= x + 1 + 1e-9 for x in range(X + 1))}')
    for x in (10, 50, 200, 400, 800):
        print(f'x={x:4d} U(x)={U[x]:9.3f}  U(x)/x={U[x] / x:.5f}  c_U={law.cU:.5f}')


def persistence_dp(law, nmax, cap=None):
    """exact P[T>n] for n<=nmax: P[L_j>=0, j<=n], L started at 0, by DP on the distribution (truncated top)."""
    if cap is None:
        cap = int(12 * math.sqrt(law.varL * nmax)) + 50
    dist = [0.0] * (cap + 1)
    dist[0] = 1.0
    out = [1.0]
    items = list(law.pa.items())
    for n in range(1, nmax + 1):
        new = [0.0] * (cap + 1)
        for x, w in enumerate(dist):
            if w == 0.0:
                continue
            for a, p in items:
                y = x + a
                if 0 <= y <= cap:
                    new[y] += w * p
        dist = new
        out.append(sum(dist))
    return out


def chk_persist(law, nmax=1500):
    P = persistence_dp(law, nmax)
    s = math.sqrt(law.varL)
    print('n     P[T>n]   P[T>n]*sqrt(n)   bound sigma/(sqrt2 nu1^2 sqrt(n+1))   ratio to bound')
    for n in (1, 5, 20, 100, 400, 1000, 1500):
        if n <= nmax:
            b = s / (math.sqrt(2) * law.nu1 ** 2 * math.sqrt(n + 1))
            print(f'{n:5d} {P[n]:.5f}  {P[n] * math.sqrt(n):.4f}          {b:.4f}                        {P[n] / b:.4f}')
    print('sum_{j<n} P[T>j]/sqrt(n) at n=1500:', f'{sum(P[:1500]) / math.sqrt(1500):.4f}')


# ---------------------------------------------------------------------------------------------
def chk_prop41(law, nlen=3, N=400000, seed=2):
    """Lemma 4.13 construction: concatenate excursions; compare prefix law with nu(p) U(l_n)."""
    rng = random.Random(seed)
    U = Uarr(law, 60)
    counts = {}
    for _ in range(N):
        # run the walk and build hat-Z prefix of length nlen
        path = [(0, 0)]
        L = R = 0  # hat-walk position
        # piece state: base level (floor) in terms of the *hat* walk is its value at piece start
        floor = 0
        while len(path) <= nlen:
            a, b = law.sample(rng)
            if L + a >= floor:
                L += a
                R += b
                path.append((L, R))
            else:
                # discard the excursion: the walk R (downward skip-free, mean 0) reaches R(before)-1 a.s., by a
                # (1,-1) step, after which the future is a fresh i.i.d. walk (strong Markov).  The excursion's
                # length is irrelevant for the law of the hat-walk, so it is not simulated.
                # the step that reached target is (1,-1); hat walk takes the step (1,-1)
                L += 1
                R += -1
                floor = L
                path.append((L, R))
        key = tuple(path[:nlen + 1])
        counts[key] = counts.get(key, 0) + 1
    maxdev = 0.0
    rows = []
    nu = dict(law.items)
    for key, c in sorted(counts.items(), key=lambda kv: -kv[1])[:12]:
        pr = 1.0
        for i in range(nlen):
            st = (key[i + 1][0] - key[i][0], key[i + 1][1] - key[i][1])
            pr *= nu.get(st, 0.0)
        pred = pr * U[key[-1][0]]
        rows.append((key, c / N, pred))
        maxdev = max(maxdev, abs(c / N - pred))
    print('prefix (L,R)_0..n                      MC freq   nu(p)U(l_n)')
    for key, f, pr in rows:
        print(f'{str(key):40s} {f:.5f}   {pr:.5f}')
    # total predicted mass of all admissible prefixes (should be 1)
    tot = 0.0
    def rec(path, pr, depth):
        nonlocal tot
        if depth == nlen:
            tot += pr * U[path[-1][0]]
            return
        for (a, b), p in law.items:
            if path[-1][0] + a >= 0:
                rec(path + [(path[-1][0] + a, path[-1][1] + b)], pr * p, depth + 1)
    rec([(0, 0)], 1.0, 0)
    print(f'sum over all admissible prefixes of nu(p)U(l_n) = {tot:.6f} (should be 1); max |MC-pred| on top prefixes = {maxdev:.5f}')


# ---------------------------------------------------------------------------------------------
def hhat_sampler(law, U):
    wmax = 1.0 + U[1]
    items = law.items

    def step(rng, x):
        # rejection: propose from nu, accept w_x(a)/wmax
        while True:
            a, b = law.sample(rng)
            y = x + a
            if y < 0:
                continue
            if y >= len(U):
                raise OverflowError
            if rng.random() * wmax <= U[y] / U[x]:
                return a, b
    return step


def chk_lemma312(law, Ns=(64, 128, 256), M=4000, Mfree=60000, seed=3):
    rng = random.Random(seed)
    Nmax = max(Ns)
    U = Uarr(law, int(14 * math.sqrt(law.varL * Nmax)) + 100)
    step = hhat_sampler(law, U)
    acc = {N: 0.0 for N in Ns}
    tube_R = {}
    tube_L = {}
    for _ in range(M):
        x = 0
        r = 0
        rmin = 0
        maxL = 0
        sums = {N: 0.0 for N in Ns}
        Rn = {}
        Lmax_at = {}
        for n in range(1, Nmax + 1):
            a, b = step(rng, x)
            x += a
            r += b
            if x > maxL:
                maxL = x
            if r < rmin:
                rmin = r
                for N in Ns:
                    if N // 2 <= n <= N:
                        sums[N] += 1.0 / U[x]
            if n in Ns:
                Rn[n] = r
                Lmax_at[n] = maxL
        for N in Ns:
            acc[N] += sums[N]
            tube_R.setdefault(N, []).append(Rn[N])
            tube_L.setdefault(N, []).append(Lmax_at[N])
    print('(i) h-transform sampler: S(N)=sum_{n=N/2}^{N} E^[1{A_n}/U(L^_n)]  (should be ~ constant in N)')
    for N in Ns:
        print(f'  N={N:4d}  S(N)={acc[N] / M:.4f}')
    # (ii) free walk identity: E #{n in [N/2,N]: A_n, T>n}
    cnt = {N: 0 for N in Ns}
    for _ in range(Mfree):
        L = 0
        R = 0
        rmin = 0
        alive = True
        sums = {N: 0 for N in Ns}
        for n in range(1, Nmax + 1):
            a, b = law.sample(rng)
            L += a
            R += b
            if L < 0:
                break
            if R < rmin:
                rmin = R
                for N in Ns:
                    if N // 2 <= n <= N:
                        sums[N] += 1
        for N in Ns:
            cnt[N] += sums[N]
    print('(ii) free walk: S(N)=E#{n in [N/2,N]: A_n, T>n}  (identity: equals (i))')
    for N in Ns:
        print(f'  N={N:4d}  S(N)={cnt[N] / Mfree:.4f}')
    print('tube quantities under P^ (K=3, c=1): P^[R_N<=-sqrt(N)], P^[max_{j<=N} L_j <= 3 sigma_L sqrt(N)]')
    sL = math.sqrt(law.varL)
    for N in Ns:
        pr = sum(1 for v in tube_R[N] if v <= -math.sqrt(N)) / M
        pl = sum(1 for v in tube_L[N] if v <= 3 * sL * math.sqrt(N)) / M
        both = sum(1 for u, v in zip(tube_R[N], tube_L[N]) if u <= -math.sqrt(N) and v <= 3 * sL * math.sqrt(N)) / M
        print(f'  N={N:4d}  P[R_N<=-sqrt N]={pr:.3f}  P[maxL<=3 sigma_L sqrt N]={pl:.3f}  joint={both:.3f}')


def chk_moments(law, N=400, M=6000, seed=4):
    rng = random.Random(seed)
    U = Uarr(law, int(14 * math.sqrt(law.varL * N)) + 100)
    step = hhat_sampler(law, U)
    P = persistence_dp(law, N)
    EL = [0.0] * (N + 1)
    ER = [0.0] * (N + 1)
    inv = [0.0] * (N + 1)
    for _ in range(M):
        x = 0
        r = 0
        for n in range(1, N + 1):
            inv[n - 1] += 1.0 / U[x]
            a, b = step(rng, x)
            x += a
            r += b
            EL[n] += x
            ER[n] += r
    print('n    E^L_n/sqrt n   E^R_n/sqrt n   E^[1/U(L_{n-1})]  vs  P[T>n-1]   (identity)')
    for n in (10, 50, 100, 200, 400):
        print(f'{n:4d} {EL[n] / M / math.sqrt(n):.4f}        {ER[n] / M / math.sqrt(n):.4f}        '
              f'{inv[n - 1] / M:.5f}  {P[n - 1]:.5f}')
    # drift constants: d(x)>=0, D(x)>=0, bounds  C/U(x)
    worstd = worstD = 0.0
    for x in range(0, 200):
        d = D = 0.0
        for (a, b), p in law.items:
            y = x + a
            w = (U[y] / U[x]) if y >= 0 else 0.0
            d += p * a * w
            D += -p * b * w
        worstd = max(worstd, d * U[x])
        worstD = max(worstD, D * U[x])
        assert d >= -1e-9 and D >= -1e-9, (x, d, D)
    print(f'drifts: d(x)>=0 and D(x)>=0 verified for x<200; sup_x U(x) d(x) = {worstd:.4f}, sup_x U(x) D(x) = {worstD:.4f}')
    # conditional variance of b under nu_x^
    qs = []
    for x in range(0, 60):
        m1 = m2 = 0.0
        for (a, b), p in law.items:
            y = x + a
            w = (U[y] / U[x]) if y >= 0 else 0.0
            m1 += p * b * w
            m2 += p * b * b * w
        qs.append(m2 - m1 * m1)
    print('q(x)=Var_{nu^_x}(b), x=0..11:', ' '.join(f'{q:.3f}' for q in qs[:12]), ' ... q(59)=', f'{qs[59]:.3f}', ' sigma_R^2=', f'{law.varR:.3f}')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'stats'
    law = Law(sys.argv[2] if len(sys.argv) > 2 else 'A')
    {'stats': chk_stats, 'ladder': chk_ladder, 'U': chk_U, 'persist': chk_persist, 'ladderdp': chk_ladderdp, 'prop41': chk_prop41,
     'lemma312': chk_lemma312, 'moments': chk_moments}[cmd](law)
