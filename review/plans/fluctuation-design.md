# Design spike B: fluctuation theory, the conditioned walk, Lemma 3.12, Lemma 3.11, Prop 4.1 (law)

Author: spike-B worker. Sources: paper.txt L208-262, L1391-1470, L1537-2030, L2697-2960, L3040-3160, L3347-3477;
bg25-v2.txt L1911-2192; review/M0-survey-walks.md. Numerics: `tools/ref/walksim.py` (section 9).
Notation: steps `(a,b) ~ nu` on `I`; `a = Delta L <= 1`, `a = 1 <=> (a,b) = (1,-1)`; `a <= 0 => b >= 0`.
`nu1 := nu(1,-1) > 0`, `p(a) := P[a]`, `sigma^2 := sigma_L^2 = E a^2 >= 2 nu1` (since `E a^- = nu1` and
`E a^2 >= nu1 + E a^-`). `T := inf{n: L_n < 0}`, `T' := inf{n>=1: L_n <= 0}`, `sigma_1 := inf{n: L_n > 0}`
(`L_{sigma_1} = 1` by skip-freeness). `E[.]` free walk from 0; `E^[.]` = `P^_(0,0)`.

## 0. Decisions

**D1 (Lemma 3.12 / "tube bound").** Do NOT go through Lemma 3.11 and do NOT prove the BG25 tube event `E_N`.
Prove Lemma 3.12 (statement unchanged) by a *direct, elementary route* (section 4) that needs only: exact
h-transform identities, an elementary persistence upper bound `P[T>n] <= C/sqrt(n+1)`, the sign structure
(`R^` is a supermartingale, `L^` a submartingale under `P^`), Doob's maximal inequality, and one truncated
4th-moment/Paley-Zygmund estimate. No CLT for `P^`, no Donsker, no LLT, no Bessel, no Brownian motion.
Key identity: `sum_n P^[A_n n B_n] = sum_n P[A_n, T>n] = sum_k P[tau_k^R < T]` (free walk), and the
needed input is only `P^[tau_k^R <= C k^2, max_{j<=C k^2} L^_j <= C' k] >= p` for large `k`.
**D2 (Lemma 3.11).** Formalize in full (R1) in milestone M10, off the critical path, by route (b):
Donsker for the free 2-d walk + comparison of `P^_x` with the Doob transform of Brownian motion (`h = first
coordinate`) + identification of that transform with `(|W|, rho|W| + sqrt(1-rho^2) B)`. Not [DW20], not
Skorokhod embedding. Mathlib at the pin HAS Prokhorov (`MeasureTheory/Measure/Prokhorov.lean`:
`isCompact_closure_of_isTightMeasureSet`) and Arzela-Ascoli (`Topology/UniformSpace/Ascoli.lean`); the M0
survey's "absent" was wrong. Still absent: Donsker, Bessel, BM existence on `R>=0`, `borel C = cylinder`.
**D3.** Lemma 3.9 is proved with explicit constants: `H_1` has law `P[H_1=j] = P[a<=-j]/nu1`, hence
`E H_1 = sigma^2/(2 nu1)`, `c_U = 2 nu1/sigma^2`, and `(x+1)/mu <= U(x) <= x+1` EXACTLY (`mu = E H_1`).
Blackwell (3.6) is not needed anywhere; (3.7) is the elementary renewal theorem (Wald + truncation).
**D4.** Prop 4.1 law statement: self-contained proof (section 6), no [Ber93]; the key identity
`U(l_n) = sum over floor sets of prod h(f_i - f_{i-1})` (section 6) replaces the duality lemma (4.14).

## 1. Standing facts (all elementary)
S1 `p(1) = nu1`, `sum_{m>=1} P[a<=-m] = E a^- = nu1`. `E b = 0`. `Var(b) = sigma_R^2 > 0`.
S2 (Wald, bounded stopping times) `E L_tau = 0`, `E L_tau^2 = sigma^2 E tau` (Mathlib optional stopping applied
to the martingales `L_n`, `L_n^2 - sigma^2 n`).
S3 (reversal) for fixed `n`, `(X_n,...,X_1) =d (X_1,...,X_n)`; so `P[L_i>0, 1<=i<=k] = P[L_k > L_j, 0<=j<k]`.
S4 (pieces independent) events on steps `1..k` and on steps `k+1..n` are independent (IIDShift).

## 2. Part I: free-walk fluctuation theory (module family `Infrastructure/Walk/Fluct/`)

**Lemma F1 (persistence upper bound).** `P[T>n] <= sigma/(sqrt2 nu1^2 sqrt(n+1))` for all `n>=0`; hence `T<infty` a.s.,
`sum_{j<n} P[T>j] <= 2 C0 sqrt n` with `C0 := sigma/(sqrt2 nu1^2)`.
Proof. Put `a_k := P[L_i>0, 1<=i<=k]` (`a_0=1`), `b_m := P[sigma_1 > m] = P[L_i<=0, 1<=i<=m]`, `e(n) := sum_{m<n} b_m = E[sigma_1 ^ n]`.
(i) Skip-freeness: `L_i>0 <=> L_i>=1`, and `L_1 > 0` forces `a=1`, so `a_n = nu1 P[T>n-1]` (shift by one step).
(ii) First-max decomposition. For `n>=0` let `K` be the first index in `[0,n]` where `max_{i<=n} L_i` is attained.
`{K=k} = {L_j<L_k, j<k} n {L_{k+i}<=L_k, 0<=i<=n-k}`; by S3,S4: `1 = sum_{k=0}^n a_k b_{n-k}`. Since `a` is
non-increasing, `1 >= a_n sum_{m<=n} b_m = a_n e(n+1)`, so `a_n <= 1/e(n+1) <= 1/e(n)`.
(iii) Lower bound on `e`. S2 at `sigma_1 ^ n`: `E L_n = 0` on the stopped walk gives `E[|L_n|; sigma_1>n] = P[sigma_1<=n] >= nu1`
(on `{sigma_1>n}`, `L_n<=0`; on `{sigma_1<=n}`, `L=1`), and `sigma^2 e(n) = E L_{sigma_1^n}^2 >= E[L_n^2; sigma_1>n] >=
(E[|L_n|;sigma_1>n])^2/b_n >= nu1^2/b_n` (Cauchy-Schwarz). With `c0 := nu1^2/sigma^2 <= 1/2`: `e(n+1)-e(n) = b_n >= c0/e(n)`,
so `e(n+1)^2 >= e(n)^2 + 2 c0`, `e(1)=1`, hence `e(n) >= sqrt(2 c0 n)`.
(iv) `P[T>n] = a_{n+1}/nu1 <= 1/(nu1 sqrt(2 c0 (n+1)))`. QED. (No LLT, no Sparre-Andersen; finite variance only.)
Numerics: bound holds with ratio 0.20-0.26 (section 9). Where it could fail: none found; `c0 <= 1/2` uses `sigma^2 >= 2 nu1`.

**Lemma F2 (recurrence).** A skip-free-up, mean-zero, non-degenerate walk has `varsigma := P[sigma_1<infty] = 1`.
(Apply to `L` and to `-R` ; the latter gives `N_k^R < infty` a.s. in Lemma 4.13.)
Proof. `M_n := max_{i<=n} L_i`; `P[M_n >= k] = varsigma^k`-type bound (strong Markov at first passages) so if `varsigma<1`
then `E M_n <= varsigma/(1-varsigma)` for all `n`. But `L_n^+ <= M_n` and `E L_n^+ = E|L_n|/2`, while `E|L_n| >= c sqrt n`:
by Mathlib's CLT (`tendstoInDistribution_inv_sqrt_mul_sum`) and lower semicontinuity of `E|.|` under weak convergence,
`liminf E|L_n|/sqrt n >= sigma E|N| > 0`. Contradiction. (Kolmogorov 0-1 is not needed.)

**Lemma F3 (ladder structure).** `(T_k)` are a.s. finite stopping times (F1); `H_k - H_{k-1}`, `k>=1`, are i.i.d. copies of `H_1`
(strong Markov at `T_k` via `iterTime`/`identDistrib_block`: the post-`T_k` increments form a fresh walk and
`T_{k+1}` is its first strictly negative time). `H_k >= k`.

**Lemma F4 (Green function, law of `H_1`).** `g(e) := sum_{t>=0} P[L_t = e, T>t] = 1/nu1` for every `e>=0`, and
`P[H_1 = j] = P[a <= -j]/nu1 =: h(j)`, `E H_1 = mu := sigma^2/(2 nu1)`.
Proof. By S3 (for each `t`): `P[L_t=e, L_i>=0 (i<=t)] = P[L_t = e, L_i <= e (i<=t)]`, so `g(e)` = expected number of times `t`
with `L_t = e` before the first hitting time of `e+1` (skip-freeness). By F2 `sigma_e < infty` a.s.; strong Markov at `sigma_e`
gives `g(e) = F0 := E[# visits to 0 before hitting +1, time 0 included]`, independent of `e`. Then
`P[H_1=j] = sum_{t>=1} P[T>t-1, L_{t-1}=e] p(-e-j) = F0 sum_e p(-e-j) = F0 P[a<=-j]` (step `t` independent of the past), and
`1 = P[T<infty] = sum_j P[H_1=j] = F0 sum_j P[a<=-j] = F0 nu1` (S1), so `F0 = 1/nu1` (`F0 < infty` since each `P[H_1=j] <= 1`).
`E H_1 = sum_j j P[a<=-j]/nu1 = (E[a^2; a<0] + E a^-)/(2 nu1) = sigma^2/(2 nu1)` using `E[a^2;a<0] = sigma^2 - nu1`. QED.
Cross-check with Wiener-Hopf: `E H^+ E H^-_weak = sigma^2/2` with `H^+ == 1`.

**Lemma F5 (renewal function U; Lemmas 3.9).** `U(x) = sum_k P[H_k<=x] = sum_k h^{*k}([1,x])`.
(a) `U(0)=1`, `U` non-decreasing, `U(x) <= x+1` (`H_k >= k`), `U(1) = 1+h(1) <= 2`.
(b) Renewal equation `U(x) = 1 + sum_{j=1}^x h(j) U(x-j)` (first ladder step).
(c) Subadditive: `U(x+y) <= U(x)+U(y)`. Proof: `eta_x := inf{k: H_k > x}` is a stopping index of the i.i.d. ladder increments;
`#{k: H_k <= x+y} <= #{k: H_k<=x} + #{j>=0: H_{eta_x+j} - H_{eta_x} <= y}` and the second count has mean `U(y)` (fresh renewal sequence).
Consequence used constantly: `|U(x+a) - U(x)| <= U(|a|) <= |a|+1` for integers `a`, `x+a>=0`.
(d) Wald for `eta_x` (bounded by `x+1`): `mu U(x) = E H_{eta_x} >= x+1`. So `(x+1)/mu <= U(x)`.
(e) `U(x)/x -> 1/mu = c_U = 2 nu1/sigma^2`. Proof. `mu U(x) = E H_{eta_x} <= x + K + E[sum_{k<=eta_x} DeltaH_k 1{DeltaH_k>K}] = x+K + U(x) E[H;H>K]`
(Wald again), so `limsup U(x)/x <= 1/(mu(1 - E[H;H>K]))`; let `K -> infty`. (~100 lines; this is the elementary renewal theorem
from the strong law, here even from Wald.)
(f) Harmonicity `sum_{a >= -x} p(a) U(x+a) = U(x)` for all `x>=0`. Proof A (probabilistic): `G(x) := E[-L_{tau_x}]`, `tau_x := T_{eta_x}`
(first time `L < -x`), equals `mu U(x)` (Wald, F3) hence is finite; first-step decomposition at time 1 gives
`G(x) = sum_{a<-x} p(a)(-a) + sum_{a>=-x} p(a)(G(x+a) - a)` and `sum_a p(a) a = 0` gives `G(x) = sum_{a>=-x} p(a) G(x+a)`. Proof B (algebraic
check, same statement): generating function `sum_x U(x) z^x = 1/((1-z)(1-h^(z)))` and `(1-z)(1-h^(z)) = 1 - (z/nu1)(1 - sum_{m>=0} p(-m) z^m)`;
this is equivalent to harmonicity. Both verified numerically (residual `<= 2e-13`).
This is (3.2)-(3.4)'s missing input; (c),(f) are `I6`. Note `E H_1<infty` is trivial here (explicit law) -- the paper's "Wiener-Hopf" is not needed.

## 3. Part II: P^, Lemma 3.10, domination, regeneration

**H1 (construction, Q1/I4).** State `S = Z>=0 x Z`. `w_x(a) := U(x+a) 1{x+a>=0}/U(x)`. Kernel `K(s, d) = nu(d) w_{s.1}(d.1)` on `s + d`.
Markov by (f). `P^_z := markovTrajectory K z` (DLQG1 `CountableMarkovTrajectory`, import allowed) on `N -> Z x Z`. Prefix density
(3.4): `P^_z[Z|[0,n] = p] = P_z[p] U(l_n)/U(l_0) 1{l_i>=0}`, by induction. Uniqueness: laws on `N -> S` are determined by prefixes.
**H2 (facts about `nu^_x := nu w_x`).** For all `x>=0`:
(K1) `w_x(a) <= 1` for `a<=0`, `w_x(1) <= 1+U(1) <= 3`; so `nu^_x <= 3 nu` pointwise; moments of any order of `(a,b)` under `nu^_x` are
at most `3x` the free ones. (Here upward skip-freeness is essential: the only `a>0` is `a=1`.)
(K2) `|w_x(a) - 1| <= U(|a|)/U(x)` for all `a` in the support (killed `a<-x`: `U(|a|) >= U(x)`).
(K3) Drifts. `d(x) := E^[Delta L^ | x] = sum nu a (w_x - 1) >= 0` because `a(w_x-1) >= 0` (`a=1`: `w_x>=1`; `a<=0`: `w_x<=1`), and `d(x) <= C_d/U(x)`,
`C_d := E[|a|(|a|+1)]`. `D(x) := -E^[Delta R^ | x] = sum nu b (1 - w_x) >= 0` because `b(1-w_x) >= 0` (`a=1,b=-1`: `1-w<=0`; `a<=0,b>=0`: `1-w>=0`),
and `D(x) <= C_D/U(x)`, `C_D := E[|b|(|a|+1)]`. So `L^` is a non-negative **submartingale** and `R^` a **supermartingale**
(this is the paper's "stochastically dominated").
(K4) Conditional variance `q(x) := Var_{nu^_x}(b) >= v0 := nu1 nu(s2)/2 > 0` for `x >= x1 := 2 mu U(|a2|)`, where `s2 = (a2,b2)`, `a2<0`, `b2>=0` is any
support point (`Var >= nu^(s1) nu^(s2) (b2+1)^2`, `nu^_x(s1) >= nu1`, `w_x(a2) >= 1 - U(|a2|)/U(x) >= 1/2`). (At small `x` it can vanish, e.g. support
`{(1,-1),(-2,.)}` at `x=0,1`; this is why `x1` is needed.)
(K5) Occupation identities (h-transform + `U(0)=1`): `E^[f(L^_j)] = E[f(L_j) U(L_j); T>j]` and in particular
`E^[1/U(L^_j)] = P[T>j]`, `P^[L^_j < x1] <= U(x1) P[T>j]`. Numerically `E^[1/U(L_{n-1})] = P[T>n-1]` to 3 digits (section 9).
**H3 (Lemma 3.10, general s).** For `0<=s<=x`: `P^_(x,y)[L^_j >= x-s, all j] = U(s)/U(x)`. Proof: by (3.4), for each `n`,
`P^_x[L^_j>=x-s, j<=n] = E_0[U(x+L_n); L_i >= -s, i<=n]/U(x)`. Put `Y = L + s`; harmonicity gives `E_s[U(Y_n); tau>n] = U(s)` (optional stopping for the
bounded-time martingale `U(Y_{n^tau}) 1`), and `0 <= E[U(Y_n + x - s) - U(Y_n); tau>n] <= U(x-s) P_s[tau>n]` by (c). `P_s[tau>n] -> 0`
since `{L_i >= -s forever} = {H_k <= s forall k}` has probability 0 (`H_k>=k`, `T_k<infty`). Let `n -> infty` (monotone events). QED.
**H4 (regeneration; Lemma 3.8 walk side, BG25 Lemma 4.9).** `A_n = {R^_n <= R^_j - 1, j<n}`, `B_n = {L^_j >= L^_n, j>=n}`.
`P^[B_n | F_n] = 1/U(L^_n)` (Markov + H3 with `s=0`). For every path `p`: `P^_x[Z|[0,m]=p, L^>=x forever] = P[p] U(l_m - x)` (H3 with `s = l_m - x`), while
`P^_x[L^>=x forever] = 1/U(x)`; so conditionally on `B` the walk is `x + P^_0`: this is Lemma 4.9's renewal statement for GENERAL `U`.
Lemma 4.9 proper: `{T_m = n} = (event in F_n) n B_n` (three bullets, only `Z|[0,n]` and `B_n`), hence the Markov-property argument verbatim.
Abstract step (Prop 3.3 end): `ae_infinite_of_geometric_count` (DLQG1, allowed import) + Lemma 3.12.
**H5 (Lemma 3.14).** (3.12)-(3.14) are two lines given (3.4) and H3 with `s=0`, plus the KMSW dictionary (not in this spike).

## 4. Part III: Lemma 3.12 by the direct route

**Statement.** `sum_{n>=0} P^_(0,0)[A_n n B_n] = infty`.

**Step 1 (reduction, exact).** `R^` is downward skip-free from 0: the times at which `A_n` holds are exactly `tau_k := inf{n: R^_n = -k}`, `k>=1`. By H4,
`sum_n P^[A_n n B_n] = sum_n E^[1_{A_n}/U(L^_n)] = sum_{k>=1} E^[1{tau_k<infty}/U(L^_{tau_k})]`  (Tonelli). By the h-transform (K5)
this also equals `sum_k P[tau_k < T]` for the free walk (checked numerically, section 9). Since `U(x) <= x+1`, it suffices:
**(G)** there are `K', p>0`, `k0` with `P^[tau_k < infty, L^_{tau_k} <= K' k] >= p` for all `k >= k0`. Then the sum is `>= p sum_{k>=k0} 1/(K'k+1) = infty`.
(BG25's Lemma 4.12 asks for `P^[E_N] >= p`; (G) is strictly weaker, one-sided in `L^`, and is all the sum needs. The tube event is NOT derived.)

**Step 2 (L^ does not overshoot).** `L^` is a non-negative submartingale with `E^ L^_n = sum_{j<n} E^ d(L^_j) <= C_d sum_{j<n} E^[1/U(L^_j)] = C_d sum_{j<n} P[T>j] <= 2 C_d C0 sqrt n`
(K3, K5, F1). Doob (`maximal_ineq`): `P^[max_{j<=n} L^_j >= K sqrt n] <= 2 C_d C0 / K`.

**Step 3 (R^ reaches -k in time ~ k^2).** Put `N_n := R^_n + sum_{j<n} D(L^_j)` (martingale), `xi_j := Delta N_j = b_j + D(L^_{j-1})`, so `|xi| <= |b| + C_D`, `xi >= -1`, and
`R^_n <= N_n` (since `D >= 0`). Claim: there are `c>0, c3>0, n1` with `P^[N_n <= -c sqrt n/8] >= c3/2` for `n >= n1`. Proof:
 (i) QV lower bound. `E^[<N>_n] = sum_{j<n} E^ q(L^_j) >= v0 sum_{j<n} P^[L^_j >= x1] >= v0 (n - 2 U(x1) C0 sqrt n) >= v0 n/2` for `n >= n0` (K4, K5, F1). Upper: `<= V n`, `V := 3E(|b|+C_D)^2`.
 (ii) Truncate at `t = sqrt n`: `xi^t_j := xi_j 1{|xi_j|<=t} - E^[xi_j 1{|xi_j|<=t} | F_{j-1}]`, `Ntilde_n := sum_{j<=n} xi^t_j`. By (K1) and `E|b|^{2+eta} < infty`:
 `E^|N_n - Ntilde_n| <= 2 n * 3 E[(|b|+C_D); |b|+C_D > t] <= C n^{(1-eta)/2} = o(sqrt n)`, and `E^[Ntilde_n^2] >= v0 n/4` for `n>=n0'` (the loss is `<= C n t^{-eta}`).
 (iii) Fourth moment. `|xi^t| <= 2t`, so `E[Ntilde_{j+1}^4 - Ntilde_j^4 | F_j] <= 6 V Ntilde_j^2 + 8 t V |Ntilde_j| + 4 t^2 V`, summing: `E Ntilde_n^4 <= C n^2`.
 (iv) `E|Ntilde| >= (E Ntilde^2)^{3/2}/(E Ntilde^4)^{1/2} >= c sqrt n` (Holder), `E Ntilde^- = E|Ntilde|/2`, Paley-Zygmund for `Ntilde^-` with `E (Ntilde^-)^2 <= V n`:
 `P^[Ntilde_n <= -c sqrt n/4] >= c3`. Then Markov for `|N-Ntilde|` gives the claim.
Hence for `k>=1` and `n >= max(n1, 64 k^2/c^2)`: `P^[tau_k <= n] >= P^[R^_n<=-k] >= P^[N_n <= -k] >= c3/2`.

**Step 4 (assembly).** Take `n_k := ceil(64 k^2/c^2)` (`>= n1` for `k>=k0`). Choose `K` with `2 C_d C0/K <= c3/4`. Then `P^[tau_k <= n_k, max_{j<=n_k} L^_j < K sqrt(n_k)] >= c3/4`, and on it `L^_{tau_k} < K' k`
with `K' := 9K/min(c,1)`. This is (G). QED.

Honest remarks. (1) Uses only: `a<=1` with `a=1 <=> b=-1`, `a<=0 => b>=0`, `E a = E b = 0`, `nu1>0`, finite `(2+eta)`-moment of `b`, `E a^2<infty`; not `rho<0`, not (1.3), not aperiodicity. (2) The constants
are crude; numerics show the actual `S(N) := sum_{n in [N/2,N]} P^[A_n n B_n]` is about 0.30 (law A), 0.48 (law B), flat in `N`. (3) This is a different proof from "verbatim as BG25 4.12 with 3.11 inserted"; the statement is
unchanged (an AUTO "re-route keeping the statement"). (4) If the author insists on the literal BG25 route, the tube event follows from Lemma 3.11 plus
a continuity argument, i.e. it costs all of Part V on the critical path (ca. +7k lines); not recommended.
Where I looked for a gap: (a) `xi>=-1` is needed only for readability, not used; (b) `E^[Ntilde^4]` bookkeeping when `|xi^t| <= 2t` and `t = sqrt n`: fine; (c) Doob needs `L^` integrable: yes by (K1).

## 5. Part IV: [Ber93] law statement of Prop 4.1 (self-contained, specialized to upward skip-free L)

Setting (Lemma 4.13): stopping times `N_1^R = 0`, `N_k^L = inf{n > N_k^R: L_n <= L_{N_k^R} - 1}`, `N_{k+1}^R = inf{n > N_k^L: R_n = R_{N_k^L - 1} - 1}` (a.s. finite: F2 for `-R`, and the step reaching the new
minimum is `(1,-1)`). `Z^` := concatenation of the excursions `Z|[N_k^R - 1, N_k^L - 1]` (4.9). Claim: `Z^ ~ P^_(0,0)`.
**B-comb (combinatorial identity).** For a nonneg. integer path `l_0=0,...,l_n` (steps `<=1`) let `S` range over sets of up-steps `t_1<...<t_k` (`l_{t_i} - l_{t_i - 1} = 1`) with `l >= f_i := l_{t_i}` on `[t_i, n]` before `t_{i+1}`.
For every level `f in [1, l_n]` there is exactly one admissible up-step, namely `t(f) = 1 + max{t: l_t < f}` (skip-free up; `t(f)` strictly increasing in `f`); so admissible `S` correspond to subsets `{f_1<...<f_k} subset [1,l_n]` and
`sum_S prod_i h(f_i - f_{i-1}) = sum_k P[H_1+...+H_k <= l_n] = U(l_n)`, `f_0 = 0`, with `h(j) = P[a<=-j]/nu1` (F4).
**B-law.** By strong Markov at `N_k^R` the pieces are i.i.d.: a piece started at floor `v` follows the free walk while `L >= v`, and leaves at a step with `a <= v - 1 - w` when at `w` (probability `P[a <= -(w-v)-1] = nu1 h(w-v+1)`);
the discarded excursion contributes probability 1 and the replacing step is the forced `(1,-1)`; the next piece starts with floor = new position. So `P[Z^|[0,n] = p] = nu(p) sum_S prod_i (nu1 h(f_i - f_{i-1}))/nu1`
(each forced step has weight `nu1 h` instead of `nu1` in `nu(p)`) `= nu(p) U(l_n)` by B-comb. Prefix laws agree, so the laws on `N -> Z x Z` agree. Numerically: `n=3` prefixes, MC vs `nu(p)U(l_n)`, max deviation 1e-3 (section 9).
Where it could fail: the claim "the future after `N_{k+1}^R` is fresh and independent of the discarded excursion" needs `N_{k+1}^R` to be a stopping time of the original filtration (it is) and the strong Markov property at it (vendored).
The KMSW side of Lemma 4.13 (that `M^` is built from `Z^`) is not in this spike.
Remark: this replaces [Ber93] Thm 2.3/2.4(i) and the duality lemma (4.13)-(4.14) entirely; the paper's identity `h(x) = U(x)` is B-comb with `l_n = x`.

## 6. Part V: Lemma 3.11 (R1: formalize in full; off the critical path, M10)

**Statement (Lean, carrier).** Follow DLQG1 (`lem_cond_walk_bm`) but quantify over a probability space instead of a Wiener measure (probe `P1.lean` elaborates):
`UniformOnFun R>=0 (R x R) {K | IsCompact K}` with `borel`; `stepPath n z t := ((z_{floor(n t)}).1/(sigma_L sqrt n), (z_{floor(n t)}).2/(sigma_R sqrt n))`;
`limitPath t := (A_t, rho A_t + sqrt(1-rho^2) B_t)`, `A_t = sqrt(sum_i W^i_t^2)` for independent `IsBrownianReal` `W^1,W^2,W^3,B` with continuous paths;
`TendstoInDistribution (fun n z => stepPath n z) atTop (fun w => limitPath w) (fun _ => P^_(0,0)) P`. The `UniformOnFun` topology (uniform convergence on compacts) restricted to step paths is homeomorphic to the
product topology on `N -> Z^2`, so measurability of `z |-> stepPath n z` is fine. Non-vacuity: needs BM on `R>=0` (vendor Levy-Ciesielski on `[0,1]` and glue i.i.d. pieces; the UST Wiener module has the 14k-line Frozen preamble hazard). Author decision needed on the carrier
(OQ1). Proof works in `C(R>=0, R^2)` with the polygonal interpolation and transfers to step paths by Slutsky (`max_{j<=nT}|DeltaZ^_j|/sqrt n -> 0` in probability by (K1)).

**Route (b), five steps.**
*(V1) Free Donsker in `C(R>=0,R^2)`* (covariance `Sigma`, finite variance): fdd from Mathlib scalar CLT + Cramer-Wold + independent increments; oscillation `lim_d limsup_n P[w_T(X_n,d) > eps] = 0` by Etemadi/Ottaviani and the CLT tail (only 2 moments);
tightness in `C` from oscillation (Arzela-Ascoli + Prokhorov, both in Mathlib); limit identified by fdd (needs `borel C(R>=0,E) = cylinder sigma-algebra`, ~300 lines, not in Mathlib).
*(V2) BES(3) from `x>=0`*: `A^x := |x e_1 + W|`, Markov kernel `Q_t(x,dy) = (y/x)(g_t(y-x) - g_t(y+x)) dy` (reduce `|W^2,W^3|^2 ~ Exp` and integrate the first coordinate); Feller continuity in `x`; entrance from 0.
Reflection principle `P_x[tau_0 > t, B_t in dy] = (g_t(y-x) - g_t(y+x)) dy` (vendored BM strong Markov). Hence `E_x[G(B|[0,t]) B_t 1{tau_0>t}]/x = E[G(A^x|[0,t])]` (Doob transform = norm of 3d BM), jointly with the orthogonal coordinate: for `Y = rho X + sqrt(1-rho^2) W'`, a weight depending on `X` only
leaves `W'` an independent BM. This gives the `(A, rho A + sqrt(1-rho^2) B)` form with no Girsanov.
*(V3) Comparison.* If `x_n/sqrt n -> y > 0`: by (3.4), `E^_{x_n}[G(path)] = E_{x_n}[G U(L_{tn}) 1{T>tn}]/U(x_n)`; (V1) gives weak convergence of the free path, the functional `omega |-> G(omega) omega(t) 1{inf omega>0}/y` is continuous BM-a.s.,
`U(L)/sqrt n -> c_U L/sqrt n` (F5e) and uniform integrability from `U(z) <= z+1`, `E L_{tn}^2 <= C n`. Locally uniform in `y` by a sequence argument (extended continuous mapping, no Skorokhod needed).
*(V4) Start segment, tightness.* From H2/F1/Doob: `P^[max_{j<=eps n}(|L^_j|+|R^_j|) >= kappa sqrt n] <= C sqrt(eps)/kappa` ( `|N|` via Doob `L^2`, drift part `<= C_D E[T ^ eps n]`);
`P^[L^_{eps n} < eps sqrt n] <= U(eps sqrt n) P[T>eps n] <= C sqrt(eps)` (K5, F1); oscillation on `[eps n, Tn]` via the h-transform density and Cauchy-Schwarz: `P^_x[osc] <= C (P_x[osc])^{1/2}` for `x >= eps sqrt n`.
*(V5) Identification.* Subsequential limit `mu` exists (tightness); for every `eps`, Markov at `eps n` + (V3) + (V2) show that after time `eps` the limit is Markov with the `(Q_t, orthogonal BM)` semigroup;
as `eps -> 0` the law at time `eps` tends to `delta_0` (V4) and `Q` is Feller, so the fdd of `mu` equal those of `(A, rho A + sqrt(1-rho^2) B)` from 0; fdd determine the law. The paper's Appendix B (checking [DW20] hypotheses, `U = C V`) is not used;
what it checks (`U(x) = E_0 eta_x` and Wald) appears as F5(d).
**Assessment of alternatives.** (a) [DW20]: needs cone-walk machinery, local limit/Green function estimates in a cone; far worse. (c) Skorokhod embedding of `L^`: Dubins embedding for countably supported martingales is not in Mathlib or the vendored BM; the conditional FCLT for the orthogonal part would still need (V3)-like control of `sum g(Delta L^_i)`
(an additive functional of a non-i.i.d. sequence; its mean is `O(sum_j 1/U(L^_j)) = O(sqrt n)`, not `o(sqrt n)` without Blackwell/occupation-measure arguments). Route (b) avoids this because the orthogonal part is exactly independent under the Brownian transform.
Hardest gaps in (b): uniformity of (V3) in the start point and the Feller/entrance argument (V5); both are standard but long. I did not find a shortcut; the route is complete on paper modulo routine measure-theoretic details.

## 7. Packet list (statement sketch, inputs, size in Lean lines)

Part I, `Infrastructure/Walk/Fluct/` (3.4k lines total)
- **FL1** `structure StepLaw (nu : Measure (Z x Z))`: support in `I`, `nu1>0`, `E a = E b = 0`, `E |.|^{2+eta} < infty`; `a <= 1`, `a=1 <-> b=-1`. In: -. ~250.
- **FL2** `wald_one/wald_two (tau bounded stopping time) : E L_tau = 0 /\ E L_tau^2 = sigma^2 E tau`. In: Mathlib optional stopping. ~300.
- **FL3** `reversal_prob`, `first_max_decomp : 1 = sum_{k<=n} a k * b (n-k)`. In: IIDShift, `infinitePi` finite reversal. ~450.
- **FL4** F1 `persistence_le`. In: FL2, FL3. ~400.
- **FL5** F2 `hits_one_ae`. In: Mathlib CLT, optional stopping. ~350.
- **FL6** F3 ladder process, i.i.d. increments. In: StrongMarkov (`iterTime`, `identDistrib_block`). ~350.
- **FL7** F4 Green function constant, law of `H_1`, `E H_1`. In: FL3, FL5, FL6. ~500.
- **FL8** F5 (a)-(f): `U` bounds, subadditivity, renewal equation, Wald/elementary renewal theorem, harmonicity. In: FL6, FL7. ~900.
Part II, `Infrastructure/Walk/CondWalk/` (2.0k)
- **HT1** `hKernel`, `Phat`, prefix density (3.4), uniqueness. In: FL8, DLQG1 `markovTrajectory`. ~500. **HT2** K1-K5. ~450. **HT3** Lemma 3.10. ~350. **HT4** Lemma 4.9 walk side, `A_n,B_n`, `T_m`. ~500 (+ import). **HT5** Lemma 3.14 probability identity. ~200.
Part III, Lemma 3.12 (2.4k, ON the critical path with Parts I-II)
- **TB1** Step 1 reduction `tsum = sum_k E^[1/U(L^_{tau_k})]`, (G) suffices. ~350. **TB2** Doob bound. ~250. **TB3** K4+occupation: `E<N>_n >= v0 n/2`. ~400. **TB4** truncated martingale, 4th moment, Holder, Paley-Zygmund, `P^[N_n<=-c sqrt n/8] >= c3/2`. ~1100 (pure real analysis on martingales; no walk specifics). **TB5** assembly, Lemma 3.12. ~300.
Part IV (1.3k): **BL1** B-comb. ~500. **BL2** pieces, stopping times `N_k^R,N_k^L`, prefix law, equality of laws. ~800 (+ KMSW side elsewhere).
Part V (6.9k, M10): **IP1a** Donsker fdd 500; **IP1b** oscillation (Etemadi) 600; **IP1c** tightness via Ascoli/Prokhorov + cylinder sigma-algebra + limit 700; **IP2** BES3/reflection/Feller 1200; **IP3** V3 comparison 1100; **IP4** V4 tightness of `P^` 900; **IP5** V5 identification 1000; **IP6** statement, Slutsky to step paths, non-vacuity/BM on `R>=0` 700 (plus vendoring Levy-Ciesielski).
**Total**: 28 packets; Parts I-III (critical path for Prop 3.3, with HT4): about 8.5k lines (range 7-11k); Part IV 1.3k; Part V about 7k (range 5.5-9k). Everything: ~17k lines (range 14-21k). For comparison, DLQG1's Lemma 4.12 closure is 14.8k lines.

## 8. Classical inputs and how each is obtained in-project
| input | source | status |
|---|---|---|
| Wald I/II (bounded times) | Mathlib optional stopping | FL2 |
| Wiener-Hopf `E H_1<infty`, ladder law | not needed; explicit `h(j)=P[a<=-j]/nu1` | FL7 (new, elementary) |
| renewal theorem [Fel71 XI] | only elementary renewal theorem | FL8(e) via Wald |
| duality [Fel71 XII.2] | reversal of i.i.d. blocks; first-max decomposition | FL3 |
| [CC08 Lemma 4.1] | harmonicity + optional stopping + subadditivity | HT3 |
| persistence `n^{-1/2}` | upper bound only, elementary | FL4 (lower bound never needed) |
| [BD94 Thm 1] (h-transform) | taken as the DEFINITION (3.3)-(3.4) (paper does the same) | HT1 |
| [Ber93 Thm 2.3/2.4(i)] | combinatorial identity B-comb | BL1 |
| [DW20 Thm 2] | replaced by (V1)-(V5) | Part V |
| Doob maximal ineq., Prokhorov, Ascoli, CLT, Cramer-Wold, Portmanteau | Mathlib (Prokhorov/Ascoli verified present) | import |
| BM existence on `R>=0`, `borel C = cylinder`, Bessel-3, Donsker | absent | IP1-IP6 |
| LLT, Rosenthal, Blackwell | not needed for anything in this spike | -- |

## 9. Numerical sanity checks (`python3 -I tools/ref/walksim.py <check> <A|B>`)
Law A: `omega_{1,2}=1, omega_{2,1}=0.6, omega_{3,1}=0.2` (steps `(1,-1)` 0.357, `(-1,0)` 0.357, `(0,1)` 0.214, `(0,2)` 0.071): `nu1=0.357, sigma_L=0.845, sigma_R=0.926, rho=-0.456, c_U=1`.
Law B: `omega_{a,1}=omega_{1,a}=C a^{-3.6}` (`a>=2`, truncated at 400, renormalised) and `omega_{2,2}=0.3`: `nu1=0.464, sigma_L=sigma_R=1.371, rho=-0.321, c_U=0.493`
(finite `2+eta` moments, `eta<0.6`, third moment infinite before truncation). Truncation means B is a bounded perturbation of the heavy-tailed law; a true heavy-tail run would only slow convergence.
1. Ladder law (exact DP, `t<=1500`): `sum_e g(e) p(-e-j)` vs `P[a<=-j]/nu1`: A `0.9756` vs `1` (ratio equals `g(0)nu1 = 2.732/2.8`, the finite-time deficit); B `0.7134,0.1197,0.0508,0.0265,0.0157` vs `0.7286,0.1239,0.0531,0.0279,0.0167` (ratio 0.97-0.98).
 `g(e)` increases to `1/nu1` (2.80, 2.16) as the time cut grows (`g(0)=2.73, 2.12` at `t<=1500`). The F4 formula is consistent.
2. `U` from the renewal recursion with `h`: harmonicity residual `0` (A, `U(x)=x+1`) and `1.7e-13` (B) for `x<800`; `U(0)=1`; monotone; no subadditivity violation; `(x+1)/mu <= U(x) <= x+1` holds for all `x<=800`;
 `U(x)/x`: B `0.700, 0.555, 0.512, 0.503, 0.498` at `x = 10,50,200,400,800` vs `c_U=0.4934`.
3. Persistence bound F1 (exact DP up to `n=1500`): `P[T>n] sqrt n` = A `0.94`, B `1.16`; ratio to the bound `sigma/(sqrt2 nu1^2 sqrt(n+1))` = A `0.20`, B `0.21-0.26` for all `n` tested (1,5,20,100,400,1000,1500): the bound holds with a factor 4-5 to spare.
4. Prop 4.1 law (MC 4e5 paths, concatenated walk of Lemma 4.13 with floors, `n=3`): max `|MC - nu(p)U(l_n)|` = `1.1e-3` (A), `0.95e-3` (B) on the top 12 prefixes (frequencies `~0.01-0.30`, MC s.e. `~5e-4`); `sum over all admissible p of nu(p)U(l_n) = 1.000000` (harmonicity).
 The discarded excursion is not simulated (its law is irrelevant by strong Markov; it ends a.s.).
5. h-transform identities and signs (`P^` sampled by rejection from `nu` with acceptance `w_x(a)/(1+U(1))`, `n<=400`, 6000 paths): `E^[1/U(L_{n-1})]` vs `P[T>n-1]`: A `0.04749` vs `0.04720`, B `0.05687` vs `0.05720` at `n=400` (agreement to MC error). `d(x)>=0`, `D(x)>=0` verified exactly for `x<200`;
 `sup U(x)d(x) = 0.714 (A), 0.924 (B)`, `sup U(x) D(x) = 0.357 (A), 0.477 (B)` (so `C_d, C_D` are small). `q(x)=Var_{nu^_x}(b)`: A `1.087,1.004,0.962,...,0.863 (x=59)` vs `sigma_R^2=0.857`; B `1.85,...,1.884` vs `1.879` (positive, converging to `sigma_R^2`; `K4` holds with `x1=0` in these laws).
 `E^L_n/sqrt n` at `n=400`: A `1.30` (limit `sigma_L E[BES3_1] = 0.845*1.596 = 1.35`), B `1.88` (limit `2.19`, slow, heavy tail); `E^R_n/sqrt n`: A `-0.647` (limit `rho sigma_R * 1.596 = -0.674`), B `-0.730` (limit `-0.702`). Consistent with Lemma 3.11.
6. Lemma 3.12 identity and block sums (`S(N) = sum_{n in [N/2,N]} P^[A_n n B_n]`): via the `h`-sampler with weights `1/U` (6000 paths) and via the free-walk identity `E#{n in [N/2,N]: A_n, T>n}` (60000 paths):
 A: `N=64,128,256`: (i) `0.297, 0.294, 0.301`, (ii) `0.300, 0.292, 0.303`. B: (i) `0.464, 0.478, 0.484`, (ii) `0.470, 0.490, 0.501`. The two estimators agree within MC error (identity of Step 1) and `S(N)` is flat in `N` (critical, log-divergent sum).
 Tube/G quantities under `P^`: `P^[R^_N <= -sqrt N]` = A `0.37, 0.34, 0.36`, B `0.46, 0.43, 0.44`; `P^[max_{j<=N}L^_j <= 3 sigma_L sqrt N]` = A `0.97, 0.96, 0.96`, B `0.998, 0.997, 0.994`; joint (the event used in (G)) A `0.35, 0.31, 0.33`, B `0.46, 0.43, 0.44`: bounded below uniformly in `N`.
Not simulated: the Part-V convergence statements (no new numerics beyond item 5's means).

## 10. Risks (ranked) and open questions
**Risks.**
1. **Part V size and uniformity (V3/V5).** 5.5-9k lines of path-space analysis (Donsker, Bessel, entrance-law identification) with no Mathlib support beyond Prokhorov/Ascoli; most likely place for slippage. Mitigation: off the critical path (M10); packets IP1-IP6 are independent of Parts I-III.
2. **Volume and bookkeeping in Part III/TB4 and FL3-FL8.** The Lemma 3.12 route is short mathematically but every step (martingale `N`, truncation, conditional expectations under `Kernel.traj`, Doob via `maximal_ineq`, Paley-Zygmund) must be done over the conditioned chain; conditional-expectation API under `markovTrajectory` is the main Lean risk. Mitigation: prove TB4 as an abstract statement about any martingale with the listed moment/QV hypotheses (no walk specifics), then instantiate.
3. **Deviation from the paper's proof route + author-approved statements.** Lemma 3.12 is proved without Lemma 3.11 (D1); Lemma 3.9 with a stronger exact statement (D3); Prop 4.1 without [Ber93] (D4). All statements are unchanged, but the auditors must accept new proofs; also the Lemma 3.11 carrier choice (OQ1).
**Open questions.**
- OQ1 (author): carrier for Lemma 3.11: literal `UniformOnFun`/step path (recommended, DLQG1 pattern) vs interpolated `C(R>=0,R^2)`. Both are provable; the step-path one is the literal paper statement.
- OQ2: does the project want `h(j) = P[a<=-j]/nu1`, `c_U = 2 nu1/sigma_L^2` recorded as extra proved facts (extra graph nodes) -- recommended yes (they are consumed by FL8, BL1).
- OQ3: vendor Levy-Ciesielski only and glue a BM on `R>=0` (recommended), or accept the 14k-line Frozen preamble of the UST Wiener module.
- Not verified in Lean: signatures of `maximal_ineq` and optional-stopping lemmas against the needed forms (statement shapes only); the probes `P1.lean` (Lemma 3.11 statement) and `P2.lean` (kernel, `Kernel.traj`) elaborate (with `sorry` in P2 for the probability-mass proof).
- Not proved here: the KMSW sides of Lemmas 3.8, 4.13 and Lemma 3.14's bead counting (maps team); Part V numerics.
