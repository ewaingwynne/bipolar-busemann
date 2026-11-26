# Spike C: proof design for Prop 2.11 + Appendix A, Lemma 2.14, and the transport of the reflection (Prop 4.1, Arg. 4.9, Lemma 4.10, Prop 1.8, Lemma 4.12), plus measurability

Author: worker SC. Status: design; nothing elaborated in Lean (no probes were needed; no `.lake/probes/spikeC/` exists). Python evidence in
`tools/ref/locallimit.py` (new; imports `kmsw.py`, `walksim.py` read-only), run record in §9. Sources read: PDF pp. 17-20 (Lemma 2.13, 2.14, 2.15), 41-45
(Arg. 4.9, Lemma 4.10, Prop 1.8, Prop 4.1 first statement), 49-52 (Appendix A); `S2.md` (P3, P5, P6, P13, Q1-Q3), `S4.md` (P4-P6, §4), `carriers.md` Rev 2 §§4, 6,
`thm25-design.md` §8, DLQG1 `FiniteAlphabetHoeffding`, `LawInvarianceLimit`, `Prop59LocalLimitPassage`, `UIBOTLocalLimitIdentification2`.
Paper numbering: `n` in `E(n,ℓ,r)` = number of edges of `M_n`; `M_n = stage(ζ)` of the first `n-1` steps of a cone walk (Cor 2.6). `ν*(s) = ν(-s₂,-s₁)`.

## 0. Summary of decisions

| # | Question | Decision |
|---|---|---|
| 1 | Lemma A.1 middle phase | **No LLT.** Keep the paper's bundles for the long hauls (phases 1, 2, 4, 5 of A.5, verbatim, (A.4) for all `k ≥ 0`). Replace phase 3 by: truncation `ν_y` + Chebyshev + pigeonhole box + Hoeffding/union bound (Mathlib) + a **connector lemma** (exact-length deterministic path back to `z`). The exponent window is the paper's, `α ∈ (1/2 + 1/(2+η), 1)`, **unchanged**, and no Rosenthal/Marcinkiewicz-Zygmund/Doob-L^p is needed (they are replaced by truncation at `y = n^γ`, `1/(2+η) < γ < α - 1/2`). Est. 4.7k lines. |
| 2 | Local convergence | Pointwise window-pattern concentration by Hoeffding on non-overlapping blocks (two-letter alphabet, DLQG1 `finiteAlphabetHoeffding` applies; **no truncation of `I` is needed**, Scheffé gives TV), deterministic comparison with window event `G_{K,r}` = "every vertex within distance `r` of the root tail is off the outer cycle of `m_{-K,K}`", `P(G_K) → 1` from (2.10), then `tendsto_iff_localCylinder`. Est. 6k (+1.2k for no sink/source). |
| 3 | Lemma 2.14 | As in the paper, in 5 lines of Lean-level argument (§3); frozen form = law equality on `LocalMap`. Est. 2k. |
| 4 | Transport | **Recommend (ii)**, in the *weak* form: a measurable map `Φ : LocalMap ⇀ (ℤ → Step)` given by three LOCAL rules R1-R3 (§4.2), with `Φ(M(ξ)) = ξ` a.s.; `Ψ := Φ ∘ mirror ∘ M_Ω` is then a measure-preserving coupling with `M_{Ω*}(Ψξ) = mirror M_Ω(ξ)` a.s. **Φ is well defined and local; the rules were tested (§9) on 6960 + 1200 edges, 4 laws + 4 random Ω: 0 failures; mutations fail.** No Spl/a/b/E class-level machinery on `LocalMap` is required; every measurability statement is about walk-built variables. Est. transport total ≈ 18k (vs ≈ 29k for (i)). |
| 5 | Measurability (D) | One pattern: finite-volume approximants (stages, countable-valued, measurable) that are eventually constant on a full-measure event ⇒ `Option LocalMap`-valued variable measurable (`localOfRel` + `measurable_to_localClass_iff`). Applies to `M̂`, `M̂′`, `M̊`, slices. Est. 3.4k. |

Total for spike C: **≈ 36k lines in 22 packets** (§7).

---------------------------------------------------------------------------------------------------------------------------------

## 1. Lemma A.1 and the first statement of Prop 2.11 (design question 1)

### 1.1 Setting and constants
`S(n)` = walk with i.i.d. steps `X ~ ν` (1.8), start `(0,0)`, cone `K = ℤ²_{≥1}`, `Σ := supp ν ⊂ I` (countable). Assumptions used: `E X = 0` (1.4),
`E|X|^{2+η} < ∞` (1.5), `ρ ∈ (-1,0)` (1.3 ⇒ support spans, 0 interior of the hull, S2-P13). Constants exactly as (A.6): `a₁>b₁`, `b₂>a₂` with `ω>0`,
`N = 2 max`, `m = 4N(a₁-b₁)(b₂-a₂) ≥ 16`, `ℓ = r = m+1`, `d` as (A.6). Three steps with positive probability: `E=(1,-1)`, `A=(-b₁+1,a₁-1)` (`x+y=a₁-b₁>0`),
`B=(-b₂+1,a₂-1)` (`x+y=a₂-b₂<0`, `x ≤ -1`). `q₀ := min(ν(E),ν(A),ν(B)) > 0`.

**(A.4)** (positivity for every `n = m+kd`, `k ≥ 0`): literally the paper's phases (1)-(3) of its second paragraph; verified by S2 (7 quadruples) and by the exact DP
of §9 (`k = 0..8`, P > 0 in every case). Lean: explicit step list, partial sums stay in `ℤ²_{≥1}` (finite coordinate bookkeeping), probability `≥ q₀^n`.

### 1.2 Period and connector lemma (new; replaces [Sto67] and LLT)
Let `G := ⟨Σ⟩ ≤ ℤ²`. `p := gcd{T : 0 ∈ T·Σ}` (the sumset `T·Σ` = sums of exactly `T` elements). Claim (well-definedness): for `g ∈ G` all `T` with `g ∈ T·Σ` are congruent
mod `p` (reverse path: `-g ∈ S·Σ` for some `S` because `0` is interior of the hull, so `T+S` and `T'+S` are closed-walk lengths); `ρ(g) := T mod p` is a homomorphism `G → ℤ/p`.
Since the loop (2) of the paper has length `d`, `p | d`.

**Lemma C (connector).** There are a finite `A₀ ⊂ Σ` containing `{E,A,B}` and constants `C₀, F₀ ∈ ℕ` such that: for every `g ∈ G` and every `T ≥ C₀(‖g‖_∞+1)` with
`T ≡ ρ(g) (mod p)`, `g ∈ T·A₀` (a list of exactly `T` steps of `A₀` with sum `g`).
*Proof.* (1) `A₀` := `{E,A,B}` ∪ finitely many support points generating `G` as a group ∪ finitely many support points on closed walks whose lengths have gcd `p`
(both are finite by Noetherianity of `ℤ²` / stabilisation of a gcd). (2) `0 ∈ int conv{E,A,B}` gives integers `n₁,n₂,n₃ ≥ 1` with `n₁E+n₂A+n₃B = 0`;
let `L₀ = n₁+n₂+n₃`. (3) Pick `u,v ∈ A₀` linearly independent, `Λ = ℤu+ℤv`, finite index in `G`; fix coset representatives with fixed representations in `A₀`; for
`g ∈ G`, `g = r_j + αu + βv` with `|α|,|β| ≤ C‖g‖` (Cramer), so `g = Σ_{a∈A₀} c_a a` with `|c_a| ≤ C₁(‖g‖+1)`. (4) Adding `N·(n₁E+n₂A+n₃B) = 0` with `N = max|c_a|` makes all coefficients
non-negative: `g ∈ T₀·A₀` with `T₀ ≤ C₂(‖g‖+1)`, and `T₀ ≡ ρ(g)`. (5) Closed walks in `A₀` of lengths `ℓ₁..ℓ_t` with gcd `p` (loops commute, so append them):
by Schur's lemma every multiple of `p` that is `≥ F₀` is a non-negative combination of the `ℓ_i`; hence `g ∈ T·A₀` for all `T ≥ T₀ + F₀`, `T ≡ T₀`. ∎
Mathlib check needed: Frobenius/Schur for several generators is not in Mathlib (two-generator `Nat.Coprime` version is); prove directly by induction on `t` (about 150 lines).
**Numerical check (§9):** on five laws (`T`: p=3, `C`: p=4, `E`: p=6, `A`, `F`: p=1) exact sumsets for `T ≤ 70`, `‖g‖_∞ ≤ 10`: 0 violations of
"`g ∈ T·Σ ⇒ T ≡ ρ(g)`", and the linear threshold constant `C₀ ≤ 8`.

### 1.3 Middle phase (replaces LLT + Rosenthal), complete with exponents
Fix `α ∈ (1/2 + 1/(2+η), 1)` and `γ` with `1/(2+η) < γ < α - 1/2` (non-empty exactly because of the paper's window). Fix `n = m+kd` with `n ≥ n₀` (below),
`q := ⌊n^α⌋`, `y := ⌊n^γ⌋`, `i := n - m - qd = (k-q)d`. Phases 1, 2, 4, 5 are the paper's (probability `≥ q₀'^{C q}` since they are `O(q)` deterministic steps of `{E,A,B}`),
the walk is at `z = (m/2+1+qm/4, same)` before phase 3 (A.8), distance `≥ qm/4 ≥ 4q` from `∂K` (m ≥ 16).
**Phase 3 replacement.** Let `T := ⌈C₀((K₁+2)√n + 1)⌉` (`K₁` below) and `i' := i - T`. The new phase 3 is: a free segment of `i'` steps from `z` ending at `z + x*` with
sup-norm excursion `< q/2`, then a connector of exactly `T` `A₀`-steps from `z + x*` back to `z`.
* **(M1) truncation.** `B_y = {|X|_∞ ≤ y}`; `ν(B_y^c) ≤ E|X|^{2+η} y^{-(2+η)} ≤ C n^{-γ(2+η)}` and `γ(2+η) > 1`, so `ν(B_y)^{i'} ≥ 1 - i'·ν(B_y^c) ≥ 1/2` for `n ≥ n₀`.
  Let `ν_y := ν(·|B_y)`, mean `m_y = -E[X;|X|>y]/ν(B_y)`, `|m_y| ≤ C y^{-(1+η)}`, covariance `≤ 2E|X|²·Id`-ish for `n ≥ n₀`.
* **(M2) drift.** `i'|m_y| ≤ C n^{1-γ(1+η)} ≤ C n^{1/2}` since `γ(1+η) > (1+η)/(2+η) ≥ 1/2`; hence `≤ q/8` for `n ≥ n₀` (as `α > 1/2`).
* **(M3) pigeonhole (Chebyshev).** `K₁² := 4 E|X|²`. Under `ν_y`, `Var|S^y(i') - i'm_y|² ≤ 2 i' E|X|²`, so `P_{ν_y}[|S^y(i') - i' m_y|₂ ≤ K₁√i'] ≥ 1/2`. The box has at most `(2K₁√i'+1)² ≤ 9K₁² i'` lattice points
  (`K₁ ≥ 1`, `i' ≥ 1`), hence there is `x* ∈ ℤ²` with `P_{ν_y}[S^y(i') = x*] ≥ 1/(18K₁² i')` and `|x*| ≤ K₁√i' + i'|m_y| ≤ (K₁+C)√n`. (Mathlib: Chebyshev `ProbabilityTheory.meas_ge_le_variance_div_sq`, finite pigeonhole.)
* **(M4) no excursion (Hoeffding + union, no maximal inequality).** Each coordinate of `S^y(j) - j m_y` is a sum of independent centred variables with `|·| ≤ 2y`;
  `P[|S^y_c(j) - j m_y| ≥ q/4] ≤ 2 exp(-(q/4)²/(2 j (2y)²)) ≤ 2 exp(-q² / (128 n y²))`, i.e. `≤ 2 exp(-c n^{2α-1-2γ})` with `2α-1-2γ > 0`. Union over `j ≤ i'`, two coordinates:
  `P_{ν_y}[max_j|S^y(j)|_∞ ≥ q/2] ≤ 4 n exp(-c n^{2α-1-2γ}) = o(n^{-1})` (stretched-exponential, beats every polynomial). With (M2): `|S^y(j)|_∞ < q/2` on the complement. (Mathlib: `measure_sum_ge_le_of_iIndepFun`, Hoeffding, at fixed time.)
* **(M5)** `P_ν[S(i') = x*, max_{j≤i'}|S(j)|_∞ < q/2] ≥ ν(B_y)^{i'}(1/(18K₁² i') - 4n e^{-c n^{2α-1-2γ}}) ≥ 1/(40 K₁² n)` for `n ≥ n₁`.
* **(M6) connector.** `g := -x* ∈ G`; `‖g‖ ≤ (K₁+C)√n`, so `T ≥ C₀(‖g‖+1)`. Residue: the free segment is a `Σ`-walk of length `i'` to `x*`, so `ρ(x*) ≡ i'`; `T = i - i' ≡ -i' ≡ ρ(-x*)` because `p | d | i`. Lemma C gives
  a list of `T` steps of `A₀` with sum `-x*`. Positions along it stay within `M₀ T ≤ C'√n` of `z+x*` (`M₀ = max|a|`, a ∈ `A₀`), so every coordinate stays `≥ 4q - q/2 - C'√n - |x*| ≥ 1` for `n ≥ n₂` (again `α > 1/2`). Probability `≥ q₀'^T ≥ exp(-C''√n)`.
* **(M7) assembly.** By independence of the steps (product measure `infinitePi`; finite marginals), `P[(1,r)+S(n) = (ℓ,1), τ > n] ≥ q₀'^{Cq} · (40K₁² n)^{-1} · e^{-C''√n} ≥ c₁ exp(-c₂ n^α)` for `n ≥ n₃ := max(n₀..n₂, (q+T)d+d)`
  (since `√n, log n ≤ n^α`). For the finitely many `n = m+kd < n₃` use (A.4) and shrink `c₁`. **The constants `c₁, c₂` are not explicit in `n`** (S2-P13(b)).
* Remark. The paper needs the *second* exponent of (A.12), `α > 1/2 + 1/(2+η)`; here the same inequality enters as the compatibility of (M1) [`γ > 1/(2+η)`] with (M4) [`γ < α - 1/2`]. Nothing about `η` is lost, and `η > 2` needs no special case.
* Lemma A.1 as stated (A.4)+(A.5) is therefore reproduced **literally**; Remark A.2 is out of scope (R2). No re-route needs author approval beyond AUTO-11 (statement kept).

### 1.4 First statement of Prop 2.11
`n_k := m + kd + 1`, `k ≥ 1`. Event `(1,r)+S(n)=(ℓ,1), τ_{(1,r)}>n` is `E(n+1,ℓ,r)` for the walk `S|_{[0,n]}` (paper p. 51-52; S2-P13 (a): add `τ_x>n` to (A.3)). Lean statement of the packet:
`∃ ℓ r : ℕ+, ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ c₁ c₂ >0, ∃ α ∈ (0,1), ∀ k ≥ 1, c₁ * exp(-c₂ * (n k)^α) ≤ P[E(n k, ℓ, r)]` (as in `carriers.md` §6; `E` through the walk predicate of Cor 2.6).

---------------------------------------------------------------------------------------------------------------------------------

## 2. Local convergence: second and third statements (design question 2)

### 2.1 Objects (`carriers.md` §6)
`ofRoot(A,d) : Option LocalMap` for a finite rooted flagged map; `μ_k := (n_k)^{-1} Σ_{edges e} (law of ofRoot(M_{n_k}, tail dart 2e))` ∈ `ProbabilityMeasure LocalMap`
(law of the pair under Def 1.3 normalised, i.e. `M_{n_k}` = KMSW image of `ζ ~ P[·|E_{n_k}]` by Cor 2.6 + Thm 2.5). Concretely `M_{n} = stage ζ` (first `n-1` steps, edges `λ_0..λ_{n-1}`), root `λ_U`, `U ~ Unif{0..n-1}` independent of `ζ`.
`μ := lawOfPartial (lawZ ν) (ballOfPlane · 0)`.

### 2.2 The window event `G_{K,r}` (state precisely; S2-P6)
For a window `p ∈ Step^{[-K+1,K]}` let `m_p := stage p` started at time `-K` (edges `λ_{-K..K}`, `2K+1` edges; in Lean `stage ξ (-K) (2K)` with `ξ|window = p`, stage ids). Let `outer(m_p)` be the vertices on the external phi-cycle
`UL ∪ UR ∪ LR ∪ LL`. Let `dist_p(v)` be graph distance (all edges, missing ones included) to the tail of `λ_0`.
**`G_{K,r}(p) :⇔ ∀ v, dist_p(v) ≤ r → v ∉ outer(m_p)`**, and `B(p) := ballCls (m_p) r` rooted at the tail dart of `λ_0`. (Decidable on a countable set of windows; `Measurable` for free.)
This is the paper's "`Z|_{[-N,N]}` determines `B(r)`" with the missing sentence of S2-P6(iii) made part of the definition.

**Lemma DC (deterministic comparison; the only place maps enter).**
(i) For every `ξ : ℤ → Step`, every `a ≤ -K`, `a + k ≥ K`: `G_{K,r}(ξ|window) ⇒ IsBallAt r (stage ξ a k) (root λ_0) (B(ξ|window))`.
(ii) Consequently `ballOfPlane ξ 0` satisfies `ball_r = B(ξ|window)` whenever `G_{K,r}` holds (no a.s. needed).
(iii) Finite version: if `K ≤ j ≤ n-1-K` and `G_{K,r}` holds for the window of `ζ` around `j`, then `ball_r(M_n, λ_j) = B(window)` (`M_n` = `stage ζ 0 (n-1)`).
*Proof.* (a) *Monotonicity/embedding*: `stage ξ a' k'` embeds into `stage ξ a k` for `a ≤ a'`, `a'+k' ≤ a+k`, by the identification `ψ` of S2-P2 / `glue_mono` of `carriers.md` §4 (positional matching of the boundary paths of the faces);
for a dart whose vertex is off the outer cycle, `phi` is unchanged by the embedding (KState.step rewrites `phi` only on the new face and on the new outer cycle). This is the M2 lemma of carriers.md (`glue_mono`, ~1.2k lines; it is also what makes `leftOutPlane` an eventual limit).
(b) *Ball from interior* (pure finite combinatorics): if all vertices of `Reach r` of `A` are interior in `A` and `A ↪ A'` preserves `rot`/`edgeInv` on darts at interior vertices, then `Reach r` and the stub ball coincide: induction on `r`
(the vertices at distance `j+1` are the other endpoints of darts at interior distance-`j` vertices; their darts at distance `≤ r` are interior by hypothesis). ∎
**Numerical check (§9):** 242 + 186 comparisons of interior balls against larger windows (4 laws, `r ∈ {1,2}`), **0 violations**; 67 + 166 + 55 comparisons against the **finite cone map** `M_n` (conditioned walk sampled exactly), **0 violations**; negative control: without the interior hypothesis the ball differs in 400/400 cases.

### 2.3 `P(G_{K,r}) → 1` (a.s. exhaustion; this replaces GHS20 Lemma 3.12-3.13)
Let `Osc` = the four oscillation conditions (2.10) (probability one; S2-P3). On `Osc`: every vertex has finite degree (S2-P6(i); Lemma 2.8 classes finite) and every vertex of `M_{-∞,∞}` is off the outer cycle of `m_{-K,K}` for all `K ≥ K₀(v)`.
Proof of the last claim: a vertex first appears at a finite time; it is on `UL`/`UR` of `m_{a,k}` only while "unconsumed", and `UL`, `UR` become `{λ_j}`, `∅` at the infinitely many weak running minima of `L`, `R` (so it leaves them at a finite time);
symmetrically for `LL`, `LR` as `a → -∞` (running minima of `L(-n)`, `R(-n)`); once off the outer cycle it never returns (monotonicity Lemma 2.7(2)(3)). Hence, by induction on `r`, the (finite) radius-`r` ball around `λ_0^-` has all its vertices interior for `K ≥ K₀(ξ,r)`.
So `P(G_{K,r}) ≥ P(K₀(·,r) ≤ K) → 1`. (Slow: `1 - P ≈ K^{-1/2}`; irrelevant for a limit statement; §9 gives 0.2-0.6 at `K = 128`.)
Same lemma yields `ballOfPlane ξ 0 ≠ none` a.s. and the limit being a genuine probability measure on `LocalMap` (no hidden mass).

### 2.4 Window-pattern concentration (replaces [DZ10], [She16], [Che17])
**Lemma LOC-2.** Let `n_k` admissible (`P[E_{n_k}] ≥ c₁ e^{-c₂ n_k^α}`), `w ≥ 1`, `a ∈ Step^w`. Under `ζ ~ P[·|E_{n_k}]`, `U ~ Unif{0..n_k-1}` independent,
`P[ζ-window of width w ending/starting around U equals a | U ∈ [w, n_k-1-w]] → ν^{⊗w}(a)` (for the window `[U-K+1, U+K]`, `w = 2K`).
*Proof.* `F(ζ) := (#windows)^{-1}Σ_j 1[(ζ_{j+1..j+w}) = a]`. For each residue `s < w`, the indicators `B_t^{(s)} = 1[ζ_{s+tw+1..s+tw+w} = a]` are i.i.d. Bernoulli(`ν^w(a)`) **under the unconditioned law**.
By `finiteAlphabetHoeffding` (alphabet `Bool`, `δ>0`, `L ≥ n/w - 2` blocks) `P[|F^{(s)} - ν^w(a)| > δ] ≤ 4 exp(-2δ² (n/w-2))`; a union over `s` gives
`P[|F - ν^w(a)| > δ + 2w/n] ≤ 4w exp(-2δ²(n/w-2))`. Divide by `P[E_n] ≥ c₁ e^{-c₂ n^α}` (`α < 1`): `P[|F-ν^w(a)|>δ+2w/n | E_n] ≤ 4w e^{2δ²}c₁^{-1} exp(c₂ n^α - 2δ² n/w) → 0`.
Since `0 ≤ F ≤ 1`, `|E[F|E_n] - ν^w(a)| ≤ δ + o(1)`, and `P[window at U = a | E_n] = E[F|E_n] + O(w/n)`. ∎
**Corollary (TV).** For fixed `w`, `Σ_a |P[win=a|…] - ν^w(a)| → 0` (Scheffé: the limit mass function is a probability on the countable set `Step^w`; pointwise convergence ⇒ `ℓ¹` convergence).
*No truncation of the alphabet and no LDP are needed*: only the one-point marginal of the empirical measure is used. (DLQG1's finite-alphabet Hoeffding is applied after collapsing `Step^w` to `{a, not a}`.)

### 2.5 Assembly (the three statements)
Fix `r`, a ball class `c`, `ε > 0`, `K` with `ν^{2K}(G_{K,r}^c) < ε` (2.3). Then
`|μ_k(ball_r = c) - μ(ball_r = c)| ≤ |P[win ∈ G∩B^{-1}c | E] - ν^w(G∩B^{-1}c)| + P[U ∉ [K,n-1-K]] + 2ε` by DC(ii),(iii) (on `G` both balls equal `B(win)`), `→ 0` by LOC-2/TV and `K/n_k → 0`.
`ε` arbitrary ⇒ cylinder probabilities converge ⇒ `Tendsto μ_k atTop (𝓝 μ)` by `tendsto_iff_localCylinder` (DLQG1, listing in carriers.md §6).
* **Uniqueness/independence of `(ℓ,r,n_k)`:** the argument uses only the lower bound of `P[E_{n_k}]`; the limit is `μ` which is defined from `ν` only. So every admissible triple gives the same limit. (Statement 3 follows from 2 plus the definition.)
* **"no sink and no source" (S2-Q1):** *not* delivered by this argument; separate packet `LL-Q1` (§7). Outline: `v = λ_i^+` is the head of `λ_i` and the tail of the first `UR` edge present at time `i` (activated, since `UR` empties i.o.), or is the sink of every
  stage `m_{i,t}` (`UR = ∅`) until an east step of type (1b) occurs with `UL[-1]` ending at `v`; each alternative gives an outgoing edge a.s. by `inf R(±n) = -∞`. **Not worked out in full; flagged as a risk.**
* `T2Space (ProbabilityMeasure LocalMap)`: needs `HasOuterApproxClosed LocalMap`; `LocalMap` with `localClassTopology` is an ultrametric-type space (balls countable): one DLQG1-pattern instance (DLQG1 takes it as hypothesis `hclosed`, `LawInvarianceLimit.lean:80`). 300 lines.

---------------------------------------------------------------------------------------------------------------------------------

## 3. Lemma 2.14 (design question 3)

`μ^Ω := lawOfPartial (lawZ ν) (ballOfPlane · 0)`, `μ^{Ω*}` likewise for `ν*`. **IS-1:** `(μ^Ω).map LocalMap.mirror = μ^{Ω*}`.
1. *Mirror on finite weighted maps* (thm25-design §8, mirror-weight lemma): `mirror : Mnlr n ℓ r ≃ Mnlr n r ℓ`, `weightRep Ω* (mirror M) = weightRep Ω M`, `C_{n,ℓ,r}(Ω) = C_{n,r,ℓ}(Ω*)` (face `(a,b) ↦ (b,a)`, `ω*_{b,a} = ω_{a,b}`);
   hence `lawMLR Ω` `.map mirror = lawMLR Ω* (r,ℓ)`. Rooted at the TAIL dart: `mirror` keeps `edgeInv`, `tail`, `root`, inverts `rot`, so `(μ_k^Ω).map mirror = μ_k^{Ω*}` for the uniform-edge laws.
   `ball r (mirror A) = mirror (ball r A)` because `Reach` uses `SameCycle` of `rot`, invariant under inversion (`Equiv.Perm.sameCycle_inv`).
2. *Property (1) for Ω\* along `(r,ℓ)`*: `P_ν[E(n,ℓ,r)] = c^{n-1}C_{n,ℓ,r}(Ω) = c^{n-1}C_{n,r,ℓ}(Ω*) = P_{ν*}[E(n,r,ℓ)]` (Cor 2.6 twice; same `c`). So the same `c₁,c₂,α,(n_k)` work for `(Ω*, r, ℓ)`. Python: exact check on 7857 (walk, Ω) pairs, §9.
3. *Prop 2.11 for both*: `μ_k^Ω → μ^Ω`, `μ_k^{Ω*} → μ^{Ω*}`; `Ω*` satisfies (1.3)-(1.5), (1.9) (§2 of the paper; `Weights.dual`, proved in carriers Rev 1).
4. *Continuity*: `LocalMap.mirror` is a homeomorphism (`ball_r ∘ mirror = mirror_ball ∘ ball_r`, `measurable_of_localClass_comp_eq`, continuity from the cylinder basis), so `(μ_k^Ω).map mirror → (μ^Ω).map mirror` (`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous`).
5. *Uniqueness*: `(μ_k^Ω).map mirror = μ_k^{Ω*} → μ^{Ω*}` and `→ (μ^Ω).map mirror`; `T2Space (ProbabilityMeasure LocalMap)` gives equality (DLQG1 `map_eq_of_tendsto_of_map_eq` pattern, 10 lines; copy with attribution).
No walk-level proof exists (time reversal gives orientation reversal, PLAN §5 I3); this stays a law equality. **Size ≈ 2k** (mirror on `LocalMap` 600, finite mirror+weights 800 [after Thm 2.5], assembly 600).

---------------------------------------------------------------------------------------------------------------------------------

## 4. Transport of the reflection symmetry (design question 4, the main open question)

### 4.1 What the paper's proofs need (S4)
First statement of Prop 4.1: independence of `(M̂_{τ₁,∞}, λ_{τ₁})` and `M̂′_{τ₁,∞}` (then strong Markov + stationarity). Argument 4.9: properties of `M̂_{0,∞}` along `y_k` (left boundary) from those along `x_k` for `Ω*`.
Both consume the identity "mirror of the plane map of `ξ` = plane map of an `Ω*`-walk", with the *geometric* halves/sides of the mirrored plane being functions of independent halves of an `Ω*`-walk.

### 4.2 The key finding: step recovery from the flag-free map is LOCAL
Conventions of `kmsw.py`: darts `2e` (tail→head), `2e+1`; `phi(d)` = next dart of the face on the LEFT of `d`; `σ = α φ^{-1}` is the counterclockwise neighbour at the origin of `d`; the clockwise neighbour is `φ(α d)`;
outgoing darts at a vertex are contiguous. Let `e = λ_n`, `s = tail e`, `T = head e`, and **forget all flags and times** (flag-free rooted map, as a point of `LocalMap`).
* **R1 (step).** `ξ_n = (1,-1)` iff the clockwise neighbour `φ(2e+1)` of `2e` at `s` is a REVERSE (incoming) dart, i.e. `e` is the rightmost outgoing edge at `s`. Otherwise `ξ_n = (-x, y)`, where `F` = face of the dart `2e+1` (the face to the right of `e`),
  `y+1` = number of reverse darts on its `φ`-cycle, `x+1` = number of forward darts.
* **R2 (predecessor).** If `ξ_n` is east: `λ_{n-1}` = the leftmost incoming edge at `s` (first incoming dart met going counterclockwise from `2e` through the outgoing block). If `ξ_n` is a face step: `λ_{n-1}` = the last forward dart of `F` (the dart immediately before the reverse run on the cycle starting at `2e+1`).
* **R3 (successor).** If `φ(2e)` is a reverse dart: `ξ_{n+1}` is a face step and `λ_{n+1}` is the edge of the last reverse dart of the run following `2e` on the face to the left of `e`. Otherwise `ξ_{n+1}` is east and `λ_{n+1}` is the rightmost outgoing edge at `T`.
(These are exactly `peel` of `kmsw_inverse.py` read with `UL`, `UR` replaced by their infinite-volume limits `λ_n ∪ β_n^L` and `β_n^R`: in `m_{-∞,n}` the lower boundary has disappeared, `UR = β_n^R` is the rightmost path from `T`, so case (1a) never occurs and
"outdeg(s) = 1 in `m_{-∞,n}`" becomes "no outgoing edge to the right of `λ_n`"; `consumed` = right boundary of `F`; the `y` missing edges are the `β^R_n`-edges on `∂F`.)
Reasons they hold, to be proved as invariants of `KState` stages (flag-free `phi`), by induction on the step: edges added later at `s` are attached on the left of the upper-left boundary, a new face is added on the left of the consumed `UL` edges and on the right of `λ_j`,
the east edge of case (b) lies on `LR` (external face on its right), case (a) activates `UR[0]` (external face on its right, then covered on the left by `UL`...). Formal proof: ~1.2k lines per rule (case analysis on `KState.step`).
**Evidence (`tools/ref/locallimit.py recover`, §9):** `R1, R2, R3` correct on 6960/6960 edges of random windows (laws A, C, E, F; steps with coordinates ≤ 4, face types up to (5,3)), chain recovery of 29 steps starting from `λ_0` only: 240/240; 100/100 for random Ω with `a_max = 4`;
mutations (left instead of right) wrong on 317/630 resp. 135 edges; the rules hold even for edges within 5 of the window ends (0/1200 failures), i.e. they are exact invariants of finite stage maps, not an infinite-volume phenomenon.

### 4.3 `Φ` and the coupling
`Φ : LocalMap ⇀ (ℤ → Step)`, `Φ(m)_n := R1(shift^n m)`, where `shift : LocalMap ⇀ LocalMap` moves the root by R3 (`n>0`) or R2 (`n<0`; for `n<0` R2 needs the step at the current root, i.e. alternate R1/R2).
All three rules read a finite part of the map: `ball_{R+1}` determines `ball_R(shift m)`, with `R = R(m)` the size of the face `F` at the root (finite on the domain "all faces finite"). 
* **Lemma LOC-meas.** A partial map `f` on `LocalMap` such that for each `r`, `ball_r(f m)` is determined on a measurable domain by `ball_{ρ(m,r)}(m)` for a measurable `ρ : dom → ℕ` is `Measurable` (union over the countably many `(ρ, ball)` patterns, `measurable_to_localClass_iff`). Applies to `shift` and to `Φ_n`, hence `Φ` is measurable for the product σ-algebra of `ℤ → Step` (coordinatewise).
* **WR (walk recovery).** `∀ ξ ∈ Osc ∩ {ballOfPlane ξ 0 ≠ none}`: `Φ(ballOfPlane ξ 0) = ξ`. Proof: R1-R3 at `λ_n` read only darts at `s`, `T` and on `F`; all of them are interior in `stage ξ a k` for `a ≪ 0 ≪ k` (§2.3), so their value in the plane (eventual limit) equals their value in the stage, where R1-R3 are the invariants of §4.2.
  (If a face were infinite, `Φ` is undefined; on `Osc` all faces are finite, `f_t` of type `(y+1,x+1)`.)
* **COUP.** Define `Ψ := Φ ∘ LocalMap.mirror ∘ (ballOfPlane_Ω · 0)` (a.e. defined, measurable). Then (a) `Ψ_* (ν^Z) = (ν*)^Z`; (b) a.s. `ballOfPlane_{Ω*}(Ψ ξ) 0 = mirror(ballOfPlane_Ω ξ 0)`.
  Proof of (a),(b) from IS-1 and WR for `Ω*`: let `G := {m : ballOfPlane_{Ω*}(Φ m) 0 = m}` (measurable: composition of measurable maps + the diagonal of a countably separated space). `μ^{Ω*}(G) = 1` because `Φ(M_{Ω*}(η)) = η` a.s. (WR) gives `M_{Ω*}(Φ(M_{Ω*}η)) = M_{Ω*}(η)`;
  `mirror(M_Ω ξ) ~ μ^{Ω*}` (IS-1), hence in `G` a.s.: this is (b). For (a): `Ψ_*ν^Z = Φ_*(mirror_* μ^Ω) = Φ_* μ^{Ω*} = Φ_*((M_{Ω*})_* (ν*)^Z) = (ν*)^Z`.
  (6 lines of measure theory + `lawOfPartial` bookkeeping; the same ten-line pattern as `LawInvarianceLimit.lean`.)
Note `Ψ` is **not** shift-covariant (the time change `λ_t(ξ) ↦ λ'_{π(t)}(Ψξ)` is random and nonlinear); nothing below uses a shift of `Ψ`.

### 4.4 Comparison of routes
| | (i) class-level operations (S4 IS-2/3/4/5) | (ii) coupling by local recovery (recommended) | (iii) finite-volume Prop 4.1 |
|---|---|---|---|
| New objects on `LocalMap` | `Spl`, `a`, `b`, `†`, class-level predicates `E` (Busemann, q-most geodesics, slices as events on classes) and their measurability | `Φ`, `shift` only (R1-R3, LOC-meas) | none |
| Class-level Busemann/XDP/geodesic definitions | needed (events `E` with `P^_{Ω*}(E)=1`, `†⁻¹E` transported) | not needed: properties stay walk-built; transported by iso-invariance lemmas (§4.6) | needed on finite maps |
| Measurability burden | `Spl`, `a`, `b`, `E` on `LocalMap` (side-of-path is a ∃-search ⇒ measurable but needs "every face lies on exactly one side" for infinite maps) | only `Φ`; the walk-built variables are measurable by §5 | trivial, but |
| Mathematical gap | none | none (rules tested) — but R1-R3 proofs are new (≈ 4k) | **does not close**: halves of a finite `M_n` are conditionally independent given the path, not independent; limiting argument needs the local limit of the *pair* (path, halves) which is Prop 3.7 itself (circular) |
| Lines (transport total) | ≈ 29k (class-level geometry duplicates `LeftFaces`/`leftOut` for classes) | ≈ 18k | — |
(i) is the literal paper route and stays as a **fallback** if the proof of R1-R3 as `KState` invariants fails (the finite statement `peel` is already part of Thm 2.5, so this is unlikely). Neither (i) nor (ii) removes the planar-topology content of S4-P4(d)/IS-3.

### 4.5 Intermediate statements for (ii) (Lean-like; all graph nodes, not anchors; names provisional)
```lean
-- (T1) local rules on flag-free rooted rotation systems (RFMapOn), pure finite combinatorics
def Rule.step  (A : RFMapOn D) : Option Step              -- R1
def Rule.pred  (A : RFMapOn D) : Option D                  -- R2 (new root dart)
def Rule.succ  (A : RFMapOn D) : Option D                  -- R3
theorem rules_stage (ξ) (a k) (n) (hn : a < n ∧ n < a + k) :   -- invariant of KState, flags erased
  Rule.step (flagFree (stage ξ a k) (root λ_n)) = some (ξ n) ∧ Rule.pred … = some (root λ_{n-1}) ∧ Rule.succ … = some (root λ_{n+1})
-- (T2) stabilisation: rules read only darts at s, T, on F: Rule.* of ball_R are Rule.* of the map when F ⊂ ball_R
theorem rule_ball_local (A) (R) (h : faceRight A ⊆ keep R ∧ …) : Rule.step A = Rule.step (ballOn A R)
-- (T3) walk recovery
def shiftRoot : LocalMap ⇀ LocalMap ;  def Phi : LocalMap ⇀ (ℤ → Step)
theorem Phi_measurable : Measurable Phi          -- via LOC-meas
theorem WR : ∀ᵐ ξ ∂(lawZ ν), ∀ m, ballOfPlane ξ 0 = some m → Phi m = ξ
-- (T4) coupling
theorem coup_law : (lawZ ν).map Psi = lawZ ν*         ;  theorem coup_iso : ∀ᵐ ξ, ballOfPlane ν* (Psi ξ) 0 = (ballOfPlane ν ξ 0).map mirror
```
Dependencies: (T1,T2) need `KState` invariants (carriers.md §3) and `ballOn` (§6); WR needs §2.3 (interior exhaustion) and (2.10); COUP needs IS-1.

### 4.6 Isomorphism-invariance lemmas needed (the list, with size)
From `ballOfPlane_{Ω*}(η) 0 = mirror(ballOfPlane_Ω ξ 0)` a.s. (class equality in `LocalMap`):
1. **II-1 rigidity.** Equality of the `LocalMap` points of two connected walk-built plane maps gives a rooted isomorphism `ι : M_Ω(ξ) → mirror M_{Ω*}(η)` of the full (vertex/edge/rotation) structure: the ball isomorphisms are unique (a rooted connected map has at most one root-preserving isomorphism) hence compatible; glue. (≈ 700)
2. **II-2 mirror equivariance of the local notions.** `leftOut(mirror A) = rightOut(A)`, `leftIn ↔ rightIn`, `LeftFaces P ↔ RightFaces P`, directed paths, `ldp/sdp` unchanged (mirror keeps orientation), `q`-most geodesic ↦ `q̄`-most. (≈ 900)
3. **II-3 reachability and quadrant objects.** `ι` carries `M̂_{n,∞}`, `M̂′_{n,∞}`, `β_n`, `x_k`, cut vertices... for the walk `ξ` to the *mirrored geometric counterparts* inside the `Ω*`-plane (`M̂` is defined by reachability from `x_0`, invariant under isomorphism; the leftmost path from `x_1` ↦ the rightmost path from `ι(x_1)`; S4-P5: only as unrooted maps, re-rooting `†` is a local move). (≈ 1500)
4. **II-4 predicates.** The Busemann predicate `Bus(U)` (Def 1.5), existence of `q`-most XDP geodesics/coalescence (Lemma 4.4/4.10), slices `G_k^q, H_k^q`, `M̊^{L,q}` are invariant under isomorphism of (quiver, rotation, marked boundary sequence), with `q ↔ q̄` and left ↔ right. (≈ 1500; these are statements about *iso-invariant* data, to be phrased once on an abstract `RotQuiver` carrier)
5. **II-5 time/geometry dictionary on both sides.** Lemma 2.13 second part (the walk-built halves `M_{n,∞}`, `M_{-∞,n}` are the geometric halves of `β_n^L ∪ λ_n ∪ β_n^R`) and Lemma 4.3 (`λ_{τ₁} = β_0^R(1)`) for `ξ` AND for `η = Ψξ`. Already required by the main line. (shared)
6. **II-6 `GEO` (deterministic, S4 IS-3 in walk language; the content of paper L2780-2810).** On a full-measure event, with `ξ' = Ψξ`: `M̂′_{τ₁,∞}(ξ) = F₁(ξ'|_{(-∞,0]})` and `(M̂_{τ₁,∞}, λ_{τ₁})(ξ) = F₂(ξ'|_{[0,∞)})`, for walk-level functionals `F₁, F₂` built from the walk-built halves `M_{-∞,0}(ξ'), M_{0,∞}(ξ')` (mirror, then: `β^L_{τ₁}` = leftmost path from -∞ to `x_1`, left of ..., re-flagging of `β_{τ₁}`). `F₁, F₂` are measurable by §5 (they are limits of eventually constant finite-volume objects of a walk-built map), so **no class-level `a`, `b` is needed**. The planar content (`β^L_{τ₁}` does not cross `φ(β^L_0) ∪ λ_0 ∪ φ(β^R_0)` and `β_{τ₁}` except at `x_1`; `β_0^R` is weakly right of `β_{τ₁}` ...) is S4-P4(d) verbatim, proved with the combinatorial `LeftFaces`/`RightFaces` and acyclicity. (≈ 4-6k, **the same in route (i)**)
7. **II-7 transport lemma.** For a walk property `R(η)` holding a.s. under `(ν*)^Z` and a deterministic implication `R(Ψξ-data) ⇒ R′(ξ-data)` through II-1…II-4, `R′(ξ)` a.s. under `ν^Z` (`ae_of_map`, one line using COUP (a)). (≈ 200)
8. **II-8 strong Markov bookkeeping** (`τ₁` is a stopping time of `ξ`, `(M̂,…)(θ_{τ₁}ξ)` has the law at 0; same for `ξ'` and `τ̄₁`): vendored `Walk/StrongMarkov` + Lemma 4.3. (shared with the main line)

### 4.7 How each downstream statement uses it
* **Prop 4.1, first statement** (independence). `ξ' = Ψξ`; `U := ξ'|_{(-∞,0]}`, `V := ξ'|_{[0,∞)}` are independent under `(ν*)^Z` (COUP (a), product structure of `infinitePi`). By II-6, `M̂′_{τ₁,∞} = F₁(U)`, `(M̂_{τ₁,∞},λ_{τ₁}) = F₂(V)` a.s. ⇒ independent; strong Markov at `τ₁` (II-8) and stationarity give `n = 0` then all `n`.
* **Argument 4.9 / Lemma 4.10 / Prop 1.8 / Lemma 4.12.** Let `R̄(η)` be one of: Thm 1.6 for `M̂`, Thm 1.7 (i)-(iv), Lemma 4.4 (`q̄`-most geodesics from `x̄_k`, coalescence), Lemma 4.7/4.8 (slices `G^{q̄}_k` i.i.d., Busemann increments), for the quadrant map at `τ̄₁(η)` (strong Markov for `η ~ ν*^Z`, all hold a.s. for `Ω*`). By COUP + II-1…II-4, `ι(M̂_{τ₁,∞}(ξ)) = M̂_{τ̄₁,∞}(η)` as unrooted maps with boundaries swapped (S4-P5), hence `R̄(η)` ⇒ the *left-boundary* version `R(ξ)` for `M̂_{τ₁,∞}(ξ)`, strong Markov at `τ₁` for `ξ` gives it for `M̂_{0,∞}(ξ)`, Lemma 4.2 moves `y_k` into `M_{0,∞}` (S4-P1). The slices `H^q_k` are transported by II-4; **independence of `G^q_k` and `H^q_k` (Lemma 4.12 last claim) is Prop 3.7 (q-most case) applied to `M̂^R, M̂^L`**, not a transport statement. `Y_{-1} =d Y`: change (1) of Thm 1.6 + strong Markov at `τ_{-1}`, no reflection.
* The only reflection input of every item is thus COUP + II-1…II-4; Lemma 2.14 itself is consumed once (IS-1) inside COUP.

---------------------------------------------------------------------------------------------------------------------------------

## 5. Measurability (D) (design question 5)

Pattern **EC (eventually constant).** `f_k : Ω → β` measurable with `β` countable (finite maps/ball classes), `f := lim f_k` where `f_k` is eventually constant, `none` elsewhere: `{f = some b} = ⋃_N ⋂_{k≥N}{f_k = b}` is measurable (`Set.liminf` of measurable sets).
For `Option LocalMap`: by `measurable_to_localClass_iff` it suffices that `{ξ | ballOf… ξ ≠ none ∧ ball_r = c}` is measurable for each `(r,c)`; by the definition `localOfRel R` (carriers.md §6) this set is `{∀ᶠ k, IsBallAt r (stage ξ a k) c}` ∩ `{∃ x, ∀ r', R r' (x r')}`, and the second set is `⋂_{r'}⋃_{c'} {…c'…}` (uniqueness of `c'` for fixed `r'`: two eventually-true statements agree).
For the plane: `{∀ᶠ a atBot, ∀ᶠ k atTop, …}` is `⋃_A ⋂_{a≤-A} ⋃_K ⋂_{k≥K}` of measurable sets (the `ℤ → Step` σ-algebra is the product σ-algebra; `stage ξ a k` depends on finitely many coordinates, takes countably many values, so each `{stage ξ a k ∈ S}` is a countable union of cylinders).
**Statements.**
* `D1`: `ballOfHalf ξ a`, `ballOfPlane ξ n : Option LocalMap` measurable; `lawOfPartial` well defined. (≈ 600, mostly done by the shape of `localOfRel`)
* `D2` (reachability-defined submaps `M̂_{n,∞}`, `M̂′_{n,∞}`, `M̊`): `E(M̂_{0,∞}) = ⋃_k Reach_k` with `Reach_k ⊂ E(stage ξ 0 k)` increasing finite sets (S4 §6: the `final` criterion); the radius-`r` ball of the restricted submap (`IsBallAtSub`, relation, no `Quotient.lift`) is eventually constant a.s. by local finiteness (finite degree on `Osc`). Measurable by EC. (≈ 1200)
* `D3` (geodesics and slices): the first `t` edges of the `q`-most XDP geodesic from `x_k`: for each horizon `N` it is a finite-volume object (`q`-most geodesic in `stage ξ 0 N` from `x_k` to the stage sink... the Lemma 4.4 content is that it is eventually constant in `N` a.s.); `G_k^q`, `H_k^q`, `M̊^{L,q}_{x_k}` are functions of finitely many such (stopping index `θ_k`, a measurable function with values in ℕ by EC). (≈ 1200)
* `D4`: finite-side variables `M^L, M^R, G_k, H_k, D` (first bead): countable-valued, `{X = c} = ⋃_N {τ = N} ∩ {finite function of N steps = c}` (stopping time `τ` measurable), so measurable. (≈ 400)
* `D5`: `Φ`, `shift` (LOC-meas, §4.3) and `LocalMap.mirror`, `reroot` (re-rooting at a ball-determined dart: `†`). (≈ 700, included in §4)
**Honest remark.** What *cannot* be measured by finite approximation is a statement that is false on a positive-probability set of finite stages; each use must name the full-measure event on which the stabilisation holds (the three EC hypotheses: `Osc`, local finiteness, Lemma 4.4 coalescence). Those are exactly the a.s. lemmas the paper proves, so nothing new is assumed.

---------------------------------------------------------------------------------------------------------------------------------

## 6. Exactly where the argument is weakest (honest gaps)

1. **R1-R3 as `KState` invariants** are verified numerically (§9) and explained by the stage dynamics, but the inductive proofs (~3.6k lines) are not written; R3 (successor) is the subtlest. If R3 fails to prove, forward recovery can be replaced by "R2 on the orientation-reversed map" (the finite reversal symmetry of `kmsw.py reversal_tests`), at the cost of one more mirror-type lemma.
2. **Prop 2.11 "no sink and no source"** (S2-Q1) is not proved by this design (§2.5); needed by Lemma 2.15. Outline only.
3. **Lemma A.1 with η arbitrary** is covered, but the `n ≥ n₀` extraction of constants in (M1)-(M7) must be made explicit enough to be uniform in `k`; (A.5) is stated for all `k ≥ 0` with `c₁,c₂` depending only on `Ω, α`.
4. **S4-P4(d)/II-6 (GEO)**: planar topology without a Jordan curve theorem for infinite maps; unchanged by the route. 4-6k lines and the single largest uncertainty after the tube bound.
5. **Rate of `P(G_K) → 1`** is only `K^{-1/2}`; irrelevant for convergence but means no quantitative statement can be extracted.
6. **Uniform-edge root and `n_k` bookkeeping**: `M_n` has `n` edges and `n-1` steps; `E(n+1,ℓ,r)` has `n` steps. Off-by-one errors are likely in the Lean statement of Prop 2.11; the Python `sample_cone_walk` (`N = n-1` steps, `n = N+1` edges) fixes the convention used in all checks.

---------------------------------------------------------------------------------------------------------------------------------

## 7. Packets (Lean-like statements, inputs, size estimates)

Sizes are Lean lines (rough, ±40%). `Needs` = earlier packets / other fronts.

| id | Statement | Needs | Lines |
|---|---|---|---|
| LL-A1 | Period `p`, `ρ`, finite `A₀`, Lemma C (connector), Schur for several generators | `Weights`, `Step` | 1500 |
| LL-A2 | (A.4) and phases 1,2,4,5 of (A.5): explicit step lists, cone, probabilities `≥ q₀^n`, `q₀'^{Cq}` | `lawZ`, `Weights` | 1200 |
| LL-A3 | Middle phase: truncation `ν_y`, drift, Chebyshev + pigeonhole, Hoeffding-union (M1-M6) | Mathlib Hoeffding/Chebyshev | 1300 |
| LL-A4 | Lemma A.1 assembly (M7) + `E(n_k,ℓ,r)` form + Prop 2.11 first statement | LL-A1-3, Cor 2.6 | 700 |
| LL-B1 | `glue_mono`/embedding of stages across starts; interior ⇒ unchanged `phi` | `KState` (carriers §3) | 1500 |
| LL-B2 | `ballOn`/`Reach` locality (b), Lemma DC (i)-(iii), window event `G_{K,r}` | LL-B1, `ballOn` | 1000 |
| LL-B3 | Interior exhaustion on `Osc` (Remark 2.10, Lemma 2.8 classes, §2.3); `P(G_{K,r}) → 1`; `ballOfPlane ≠ none` a.s. | LL-B2, fluctuation oscillation (2.10) | 1500 |
| LL-B4 | LOC-2 (block Hoeffding, two-letter alphabet), Scheffé TV | `finiteAlphabetHoeffding`, LL-A4 | 900 |
| LL-B5 | Assembly of statements 2 and 3 of Prop 2.11; `T2Space (ProbabilityMeasure LocalMap)`; independence of `(ℓ,r,n_k)` | LL-B2-4, `tendsto_iff_localCylinder` | 1100 |
| LL-Q1 | Limit has no sink and no source (S2-Q1) | LL-B3, Lemma 2.8 | 1200 (risk) |
| LL-C1 | `LocalMap.mirror` (continuity, `ball ∘ mirror`), finite uniform-root law mirror | `LocalMap` (carriers §6) | 700 |
| LL-C2 | Weighted mirror: `(μ_k^Ω).map mirror = μ_k^{Ω*}`, `P_ν[E] = P_{ν*}[E]` | Thm 2.5, Cor 2.6, mirror weights (thm25-design §8) | 900 |
| LL-C3 | Lemma 2.14 assembly (IS-1) | LL-C1-2, LL-B5 | 500 |
| LL-T1 | R1, R2, R3 as `KState`/stage invariants (flag-free) | `KState`, face types | 3600 |
| LL-T2 | `Rule.*` locality on `ballOn`, `shiftRoot`, LOC-meas, `Phi` measurable | LL-T1, `LocalMap` | 1500 |
| LL-T3 | WR and COUP (§4.3) | LL-T2, LL-B3, LL-C3 | 1100 |
| LL-T4 | Iso-invariance II-1..II-4 | `RotQuiver`/`LocalMap`, Defs 1.2, 1.5, 2.16 | 4600 |
| LL-T5 | GEO (II-6): the paper's L2780-2810 in walk language | Lemma 2.13, 4.2, 4.3, `LeftFaces` (carriers D7) | 5000 (risk) |
| LL-T6 | Prop 4.1 first statement; Argument 4.9 transport lemma (II-7); Lemma 4.10; Prop 1.8 reflected parts; Lemma 4.12 | LL-T3-5, Prop 3.7, Thm 1.6/1.7, Lemma 4.7 | 2500 |
| LL-D1 | EC lemma, `ballOfHalf/Plane` measurable | carriers §6 | 600 |
| LL-D2 | Measurability of `M̂, M̂′, M̊` | LL-D1, Lemma 4.2/4.3 | 1200 |
| LL-D3 | Measurability of geodesics, slices, finite-side variables | LL-D1, Lemma 4.4 | 1600 |
| **Total** | | | **≈ 35.5k** |
Groups: A (Lemma A.1) 4.7k; B (local limit) 6.0k + Q1 1.2k; C (Lemma 2.14) 2.1k; T (transport) 18.3k; D 3.4k. Route (i) would replace LL-T1-T3 (6.2k) by `Spl`/`a`/`b`/`†`/`E` machinery (≈ 14k) and enlarge LL-T4 by class-level duplicates (+3k), i.e. transport ≈ 29k.
Hardest packets (Fable candidates after a failed Sonnet attempt): LL-T5, LL-T1 (R3), LL-A1 (Schur + coefficient bounds), LL-B1.

---------------------------------------------------------------------------------------------------------------------------------

## 8. Risks (ranked) and open questions

1. LL-T5 (GEO): planar topology of infinite maps without Jordan; identical for both routes; the single biggest unknown. Mitigation: do the finite-window version first (`geodesic.py` pattern) to fix the exact statements.
2. LL-T1 (R1-R3 invariants): empirical evidence is strong (all 4 laws, random Ω, windows ends), proofs not written; `R3` subtle.
3. LL-B1 (`glue_mono`/stage embedding): the Def 2.9 identification of S2-P2 is the carrier's weakest definition; DC (i) is only as good as that lemma.
4. LL-Q1 (no sink/source) not argued in full.
5. Lemma A.1 constant extraction uniform in `k` (Lean bookkeeping, not mathematics).
6. LL-A1: Schur-type lemma + coefficient bounds for the connector need care but are elementary (checked numerically).
7. The decision to prove R1-R3 in Lean for stages makes `KState` carry flag-free `phi` (it already does).
**Open questions for the orchestrator / author.**
* Q-C1 (AUTO candidate): re-route of Lemma A.1's middle phase to the truncation/pigeonhole/connector argument, **statement kept literally** (same `α` window). Matches AUTO-11; no new approval beyond logging.
* Q-C2 (AUTO candidate): transport by the coupling `Ψ` of §4.3; Lemma 2.14 stays the frozen law equality (S4-Q2/Q3 are then moot: no IS-2/IS-4/IS-5 on `LocalMap`).
* Q-C3: is "no sink and no source" part of the frozen Prop 2.11? (It is in the paper's statement; S2-Q1.) If frozen, LL-Q1 is on the critical path of Lemma 2.15.
* Q-C4: `T2Space (ProbabilityMeasure LocalMap)` via metrisability of `localClassTopology` — decide where to place the instance (carriers file or a `LocalMap/Topology` file).

---------------------------------------------------------------------------------------------------------------------------------

## 9. Python checks run (`tools/ref/locallimit.py`, stdlib; imports `kmsw.py`, `walksim.py` read-only)

Commands (from `~/bipolar-busemann`, Python 3.12; all passed, no assertion failed):
```
python3 -I tools/ref/locallimit.py selftest        # real 15.3 s: everything below
python3 -I tools/ref/locallimit.py recover | gk | lemma_a1 | mirror | mirror_recovery   # sub-checks
```
Results (selected lines of the actual output):
* **recover** (R1-R3): `edges 6960 | R1 6960/6960 | R2 6960/6960 | R3 6960/6960 | chain from lambda_0 only (29 steps each): 240/240`; random Ω (`kmsw.random_weights`, `a_max = 4`): chain 100/100; mutations: `R1(left instead of right) wrong on 317/630 edges; R3(leftmost instead of rightmost) wrong on 135`; boundary control: 0/1200 failures within 5 of a window end, 0/591 under the explicit interior hypothesis.
* **G_K comparison**: `242 comparisons of interior balls with larger windows, 0 violations` (laws A, C, E, F, r ∈ {1,2}, K ≤ 32); extra run K ∈ {64,128}: `186 comparisons, 0 violations`; finite cone maps `M_n` (conditioned walk sampled exactly, n = 71, K = 14, laws T, E): `67 comparisons with M_n, 0 violations` (further runs: 166 and 55, 0 violations); negative control `non-interior ... differ in 400/400`. `P(G_{K,1})`: law E 0.02/0.07/0.14/0.39 at K = 4/8/16/32; law A K=64: 0.23, K=128: 0.30; law E K=128: 0.63 (slow, ~K^{-1/2}).
* **lemma_a1**: exponent window table for η ∈ {0.1, 0.5, 1, 2} (`α ∈ (1/2+1/(2+η),1)`, both exponents of (A.12) `< -1` at the midpoint); connector lemma on laws T (p=3), A (1), C (4), E (6), F (1): `congruence violations 0`, threshold constant ≤ 8; pigeonhole (Chebyshev) for laws T, A, C, `i = 40, 120, 240`: `P[|S| ≤ K√i] ≥ 0.858`, `i·max_x P[S(i)=x]` between `0.2274` and `0.8975`, proved bound `1/(18K²) ≥ 0.0093`, all `OK`; exact DP of `P[(1,r)+S(n)=(ℓ,1), τ>n]` (ℓ=r=m+1, n=m+kd): law T (m=16, d=24) n = 16..208: `2.3e-8, 3.1e-5, 8.3e-5, 1.0e-4, 9.4e-5, 6.6e-5, 4.4e-5` with `-log P/n^{0.75}` decreasing `2.20 → 0.18` (consistent with `c₁ e^{-c₂ n^α}`); law C (m = d = 96, parity law, quadruple (3,1,1,3)): n = 96, 192, 288 all positive.
* **mirror**: `finite coupling Psi_n: 7857 (walk, Omega) pairs, P_nu[w] = P_nu*[Psi_n w] exactly` (n ≤ 7, 3 random Ω, bijection `Ψ_n = KMSW*^{-1} ∘ mirror ∘ KMSW`); `P_ν[E(n,ℓ,r)] = P_{ν*}[E(n,r,ℓ)]` exact (kmsw's own `check_dual_probability`, n ≤ 7); mirror closes up on all `(ℓ,r) ↔ (r,ℓ)` classes (2074 maps at n=7).
* **mirror_recovery** (statistical, inconclusive by design): the local rules applied to the MIRROR of window maps give recovered root steps with TV distance to `ν*` of `0.075, 0.044, 0.035, 0.030` for windows `T = 20, 40, 80, 160` (6000/6000/5000/2500 windows; sampling noise ≈ 0.02) and the fraction of non-`ν*`-support recoveries `1.7% → 0.08%`; consecutive recovered steps independent to ±0.01; `pred(succ(e)) = e` in 100% of cases. Consistent with the finite-window boundary bias `~T^{-1/2}`; not an independent test of Lemma 2.14.
Not run: any Lean; any test of "no sink / no source"; any check of the GEO statement (II-6) in finite-window form (recommended as the first step of LL-T5).
