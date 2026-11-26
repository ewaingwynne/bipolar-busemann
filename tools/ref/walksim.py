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
    elif name == 'C':     # (1,-1):1/2, (-2,0):1/4, (0,2):1/4 ; U nontrivial, finite support, satisfies (1.3)-(1.5)
        om = {(1, 3): 0.5, (3, 1): 0.5}
    elif name == 'D':     # (1,-1):2/3, (-2,2):1/3 ; violates (1.3) (rho=-1); q(x)=0 for x<=1 (stress test, S3)
        om = {(3, 3): 0.5}
    elif name == 'E':     # (1,-1):2/3, (-2,0):1/6, (-2,4):1/6 ; satisfies (1.3)-(1.5); q(0)=q(1)=0 (K4 threshold needed)
        om = {(1, 3): 0.25, (5, 3): 0.25}
    elif name == 'F':     # steps (1,-1),(0,0),(-1,0),(0,1),(-1,1): coordinates <= 1 (used by tools/ref/quadrant.py with kmsw.py)
        om = {(1, 2): 0.6, (2, 1): 0.6, (2, 2): 0.4, (1, 1): 0.5}
    else:
        raise SystemExit('law must be A, B, C, D, E or F')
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


# ---------------------------------------------------------------------------------------------
# S3 additions (source audit of Section 3): exact checks of the design lemmas F1, F4, F5, H2, H3, B-comb/B-law
# ---------------------------------------------------------------------------------------------
def _halfline_dp(law, nmax, lower, cap=None):
    """P[L_i >= lower (lower<=0 shift allowed) for all i<=n], n<=nmax, exact DP.  lower='pos': L_i>0; 'nonpos': L_i<=0.
    Returns list over n of the survival probability (mass beyond the cap is dropped: error ~ tail beyond 12 sigma sqrt n)."""
    if cap is None:
        cap = int(12 * math.sqrt(law.varL * max(nmax, 1))) + 50
    items = list(law.pa.items())
    out = [1.0]
    if lower == 'pos':          # positions 1..cap (L>0)
        dist = {0: 1.0}          # time 0: L=0 (not yet constrained)
        for n in range(1, nmax + 1):
            new = {}
            for x, w in dist.items():
                for a, p in items:
                    y = x + a
                    if 1 <= y <= cap:
                        new[y] = new.get(y, 0.0) + w * p
            dist = new
            out.append(sum(dist.values()))
    else:                        # L<=0: track -L in 0..cap; mass beyond cap is lumped at cap+1 (exact for n<=cap: needs >cap up-steps to return)
        assert nmax <= cap
        dist = {0: 1.0}
        for n in range(1, nmax + 1):
            new = {}
            for x, w in dist.items():
                for a, p in items:
                    y = x - a
                    if y < 0:
                        continue
                    y = min(y, cap + 1) if x <= cap and y > cap else y
                    if x > cap:          # lumped state: stays lumped (cannot come back within nmax <= cap steps)
                        y = cap + 1
                    new[y] = new.get(y, 0.0) + w * p
            dist = new
            out.append(sum(dist.values()))
    return out


def chk_fluct(law, nmax=120):
    """F1 chain of fluctuation-design.md: a_n = P[L_i>0,i<=n] = nu1 P[T>n-1]; first-max decomposition 1 = sum a_k b_{n-k};
    e(n)=sum_{m<n} b_m; Wald identity P[sigma_1<=n] = E[|L_n|; sigma_1>n]; e(n) >= sqrt(2 c0 n); bound on P[T>n]."""
    a = _halfline_dp(law, nmax, 'pos')
    b = _halfline_dp(law, nmax, 'nonpos')
    PT = persistence_dp(law, nmax)
    nu1, s2 = law.nu1, law.varL
    c0 = nu1 ** 2 / s2
    worst = {'decomp': 0.0, 'a=nu1 P[T>n-1]': 0.0}
    for n in range(0, nmax + 1):
        tot = sum(a[k] * b[n - k] for k in range(n + 1))
        worst['decomp'] = max(worst['decomp'], abs(tot - 1.0))
        if n >= 1:
            worst['a=nu1 P[T>n-1]'] = max(worst['a=nu1 P[T>n-1]'], abs(a[n] - nu1 * PT[n - 1]))
    e = [0.0]
    for m in range(nmax + 1):
        e.append(e[-1] + b[m])
    ok_e = all(e[n] >= math.sqrt(2 * c0 * n) - 1e-9 for n in range(1, nmax + 1))
    # Wald: E[|L_n|; sigma_1>n] = P[sigma_1<=n]; and sigma^2 e(n) >= nu1^2 / b_n
    cap = int(12 * math.sqrt(s2 * nmax)) + 50
    items = list(law.pa.items())
    dist = {0: 1.0}
    wald = 0.0
    wald_skipped = False
    sq = True
    for n in range(1, nmax + 1):
        new = {}
        for x, w in dist.items():
            for aa, p in items:
                y = x - aa
                if 0 <= y <= cap:
                    new[y] = new.get(y, 0.0) + w * p
        dist = new
        EL = sum(x * w for x, w in dist.items())
        lost = 1.0 - sum(dist.values())
        if lost < 1e-12:
            wald = max(wald, abs(EL - (1 - b[n])))
        else:
            wald_skipped = True
        sq = sq and (s2 * e[n] >= nu1 ** 2 / b[n] - 1e-9)
    bound_ok = all(PT[n] <= math.sqrt(s2) / (math.sqrt(2) * nu1 ** 2 * math.sqrt(n + 1)) for n in range(nmax + 1))
    print(f'law {law.name}: c0=nu1^2/sigma^2={c0:.4f} (<=1/2: {c0 <= 0.5})  max|sum a_k b_(n-k) - 1|={worst["decomp"]:.2e}  '
          f'max|a_n - nu1 P[T>n-1]|={worst["a=nu1 P[T>n-1]"]:.2e}')
    print(f'   e(n)>=sqrt(2 c0 n) for all n<={nmax}: {ok_e}; Wald max|E|L_n|1{{s1>n}} - P[s1<=n]|={wald:.2e}; '
          f'sigma^2 e(n)>=nu1^2/b_n: {sq}; P[T>n]<=C0/sqrt(n+1): {bound_ok}'
          + ('   (Wald compared only at n where the truncated DP lost < 1e-12 mass)' if wald_skipped else ''))
    assert worst['decomp'] < 1e-6 and worst['a=nu1 P[T>n-1]'] < 1e-9 and ok_e and wald < 1e-6 and sq and bound_ok
    return True


def chk_lemma310(law, xs=(0, 1, 2, 3, 5, 8), nlist=(20, 100, 300)):
    """H3 / Lemma 3.10: P^_x[L^_j >= x-s, j<=n] = E_0[U(x+L_n); L_i>=-s, i<=n]/U(x), exact DP; limit n->infinity is U(s)/U(x).
    Also the exact identities U(0)=1, harmonicity, and E_s[U(Y_n); Y_i>=0, i<=n] = U(s) for every n (optional stopping)."""
    nmax = max(nlist)
    cap = int(12 * math.sqrt(law.varL * nmax)) + 60
    U = Uarr(law, cap + max(xs) + 5)
    assert abs(U[0] - 1.0) < 1e-15
    res = 0.0
    for x in range(0, 60):
        res = max(res, abs(sum(p * U[x + a] for a, p in law.pa.items() if x + a >= 0) - U[x]))
    print(f'law {law.name}: U(0)=1, harmonicity residual (x<60) = {res:.2e}')
    assert res < 1e-9
    items = list(law.pa.items())
    for s in (0, 1, 2, 4):
        # killed walk started at s (Y = L + s >= 0): exact martingale identity
        dist = {s: 1.0}
        maxdev = 0.0
        snap = {}
        for n in range(1, nmax + 1):
            new = {}
            for y, w in dist.items():
                for a, p in items:
                    z = y + a
                    if 0 <= z <= cap:
                        new[z] = new.get(z, 0.0) + w * p
            dist = new
            E = sum(U[y] * w for y, w in dist.items())
            maxdev = max(maxdev, abs(E - U[s]))
            if n in nlist:
                snap[n] = dict(dist)
        print(f'   s={s}: max_n |E_s[U(Y_n);tau>n] - U(s)| = {maxdev:.2e} (cap truncation error only)')
        assert maxdev < 1e-5 * max(1.0, U[s]) + 1e-6
        for x in xs:
            if s > x:
                continue
            row = []
            for n in nlist:
                v = sum(U[y + x - s] * w for y, w in snap[n].items()) / U[x]
                row.append(v)
            print(f'      x={x} s={s}: n={list(nlist)} -> {" ".join(f"{v:.4f}" for v in row)}   limit U(s)/U(x)={U[s] / U[x]:.4f}')
            assert all(row[i] >= row[i + 1] - 1e-9 for i in range(len(row) - 1)) and row[-1] >= U[s] / U[x] - 1e-6
    return True


def chk_prop41exact(law, nlen=5):
    """B-comb/B-law (design Part IV), EXACT version of the spike's Monte-Carlo check.  The concatenated walk Z^ of Lemma 4.13 is the
    Markov chain on (position w, floor f): a free step s=(a,b) is kept if w+a>=f; the step leaving the floor (prob P[a<=f-w-1]) is
    discarded together with its excursion and replaced by the forced step (1,-1), after which the new floor is w+1.  Compare
    P[Z^|[0,n]=p] (sum over floors) with nu(p) U(l_n) for every path p with l>=0, n<=nlen; also total mass of all paths = 1."""
    if len(law.items) > 50:      # truncated heavy-tailed law B: 800 steps, keep the enumeration small
        nlen = min(nlen, 2)
    U = Uarr(law, 800)
    nu = dict(law.items)
    steps = list(nu)
    tail = law.tail
    worst = 0.0
    mass = 0.0
    cnt = 0

    def rec(path_l, w, dist, nup, n):
        nonlocal worst, mass, cnt
        tot = sum(dist.values())
        cnt += 1
        worst = max(worst, abs(tot - nup * U[w]))
        if n == nlen:
            mass += tot
            return
        for s in steps:
            a, b = s
            if w + a < 0:
                continue
            nd = {}
            for f, pr in dist.items():
                if s == (1, -1):
                    nd[f] = nd.get(f, 0.0) + pr * nu[s]                    # free (1,-1) step, floor kept
                    nd[w + 1] = nd.get(w + 1, 0.0) + pr * tail(w - f + 1)  # forced step: exit of the floor replaced by (1,-1)
                elif w + a >= f:
                    nd[f] = nd.get(f, 0.0) + pr * nu[s]
            if nd:
                rec(path_l, w + a, nd, nup * nu[s], n + 1)
    rec([], 0, {0: 1.0}, 1.0, 0)
    # total mass of paths of exact length nlen: = sum over all p of P[Z^|[0,n]=p]; must be 1 (all paths have l>=0 under P^)
    print(f'law {law.name}: {cnt} prefixes (n<={nlen}); max |P[Z^_[0,n]=p] - nu(p) U(l_n)| = {worst:.2e}; total mass at n={nlen}: {mass:.12f}')
    assert worst < 1e-10 and abs(mass - 1.0) < 1e-9
    return True


def chk_domination(law, X=250):
    """H2/K1-K4 for the h-transformed step law nu^_x = nu w_x: (K1) nu^_x <= (1+U(1)) nu; stochastic domination of b under nu^_x by
    b under nu (conditional, P^_x[b>=t] <= P[b>=t] for all t) -- strictly stronger than 'R^ supermartingale', and what the remark after
    Def 3.1 needs for inf R^ = -infinity; (K3) signs; (K4) q(x) = Var_{nu^_x}(b) >= v0 for x >= x1."""
    U = Uarr(law, X + 5)
    h = hlaw(law, 1)
    mu = law.varL / (2 * law.nu1)
    items = law.items
    bad_dom = bad_K1 = bad_K3 = 0
    q = []
    for x in range(X):
        w = {}
        for (a, b), p in items:
            y = x + a
            w[(a, b)] = U[y] / U[x] if y >= 0 else 0.0
        tot = sum(p * w[s] for s, p in items)
        assert abs(tot - 1.0) < 1e-9, (x, tot)
        if any(w[s] > 1 + U[1] + 1e-12 for s in w):
            bad_K1 += 1
        bs = sorted({b for (a, b), _ in items})
        for t in bs:
            ph = sum(p * w[s] for s, p in items if s[1] >= t)
            pf = sum(p for s, p in items if s[1] >= t)
            if ph > pf + 1e-12:
                bad_dom += 1
        d = sum(p * a * w[(a, b)] for (a, b), p in items)
        D = -sum(p * b * w[(a, b)] for (a, b), p in items)
        if d < -1e-10 or D < -1e-10:
            bad_K3 += 1
        m1 = sum(p * b * w[(a, b)] for (a, b), p in items)
        m2 = sum(p * b * b * w[(a, b)] for (a, b), p in items)
        q.append(m2 - m1 * m1)
    a2 = max((a for (a, b), _ in items if a < 0 and b >= 0))      # nearest negative-a support point with b>=0 -> |a2| minimal
    cand = [(abs(a), b, p) for (a, b), p in items if a < 0 and b >= 0]
    am, bm, pm = min(cand)
    x1 = 2 * mu * U[am]
    v0 = law.nu1 * pm / 2
    ok_q = all(q[x] >= v0 - 1e-12 for x in range(int(math.ceil(x1)), X))
    print(f'law {law.name}: (K1) violations {bad_K1}; stochastic domination of b violations {bad_dom}; (K3) sign violations {bad_K3}; '
          f'q(0..5)={[round(v, 3) for v in q[:6]]}; x1=2 mu U(|a2|)={x1:.2f}, v0={v0:.4f}; q(x)>=v0 for x>=x1: {ok_q}; min_x q = {min(q):.4f}')
    assert bad_K1 == 0 and bad_dom == 0 and bad_K3 == 0 and ok_q
    return True


def selftest():
    """Quick regression of the S3 checks (about 20 s)."""
    for nm in ('A', 'C', 'E'):
        law = Law(nm)
        chk_fluct(law, 60)
        chk_lemma310(law, xs=(0, 1, 3), nlist=(10, 40, 80))
        chk_prop41exact(law, 4)
        chk_domination(law, 120)
    print('walksim selftest PASSED')
    return 0


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'stats'
    law = Law(sys.argv[2] if len(sys.argv) > 2 else 'A')
    if cmd == 'selftest':
        sys.exit(selftest())
    {'stats': chk_stats, 'ladder': chk_ladder, 'U': chk_U, 'persist': chk_persist, 'ladderdp': chk_ladderdp, 'prop41': chk_prop41,
     'lemma312': chk_lemma312, 'moments': chk_moments,
     'fluct': chk_fluct, 'lemma310': chk_lemma310, 'prop41exact': chk_prop41exact, 'domination': chk_domination}[cmd](law)
