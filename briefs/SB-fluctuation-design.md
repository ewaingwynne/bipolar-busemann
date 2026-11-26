# Brief SB — design spike B: fluctuation theory, the conditioned walk, the tube bound, Lemma 3.11

Goal: a precise, Lean-oriented proof design (`review/plans/fluctuation-design.md`) for the probability-side results of
§3 and §4.5, deciding the route for the hardest step (the "tube" lower bound in Lemma 3.12) and for Lemma 3.11. Ruling
R1 (ERRATA.md): Lemma 3.11 is formalized in full; you decide whether Lemma 3.12 goes through it or through a direct
tube bound. The design is mathematics first: every estimate the route needs must be proved on paper in your document
at the level of detail a Lean worker can follow, with the classical inputs made explicit.

Ownership (the only files you may create/edit):
- `review/plans/fluctuation-design.md`
- `tools/ref/walksim.py` (optional Python simulations, standard library only, `python3 -I`)
- `.lake/probes/spikeB/` (untracked Lean probes to test that key definitions elaborate; delete them at the end)

Setting (paper.txt L208–262, L1391–1470): Z = (L, R) i.i.d. steps of law ν on I = {(1,−1)} ∪ {(−x,y)}; L is upward
skip-free (steps ≤ +1), R downward skip-free (steps ≥ −1); E L = E R = 0, finite (2+η) moments, correlation ρ ∈ (−1,0).
Objects: strict descending ladder process (3.1), renewal function U (3.2), the h-transform P̂ (3.3)–(3.4), the quadrant
walk Ẑ, events A_n, B_n (3.5).

Results to design (read the proofs): Lemma 3.9 (L1768), Lemma 3.10 (L1793), Lemma 3.11 (L1812, App. B L3347–3477),
Lemma 3.12 (L1839) and Prop 3.3 (L1559, L1742–1855) via Lemma 3.8 (L1654) and the renewal structure = [BG25, Lemma 4.9];
[BG25] text: `source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L1911–2192 (Lemmas 4.8–4.12, proof of Prop 4.3 —
note the BG25 proof of Lemma 4.12 only consumes ∃p>0 ∀N: P̂[E_N] ≥ p for the tube event E_N at L2094–2120);
§4.5 law statement of Prop 4.1 (L2817–2843, L3064–3143: [Ber93] Thms 2.3/2.4(i), the duality lemma (4.13)–(4.14));
Lemma 3.14 (L1932–2028, uses (3.4), Lemma 3.10, Markov property at a deterministic time).

What exists (read `review/M0-survey-walks.md` first — do not redo it):
- DLQG1 (`~/ext-src/dlqg1/DirectedDistances/`, read-only) proved BG25 Lemma 4.12 for the 3-step walk through the
  exact Pitman transform (`RandomWalk/BlockBoundAssembly.lean`, `IIDWalkTubeAssembly.lean`, `IIDWalkEndpointCLT.lean`,
  `SuccessSumAssembly.lean`, `RegularRecordBarrier.lean`); the Pitman identity fails for general ν. Its block-chaining
  CLT pattern (Mathlib scalar CLT + Cramér–Wold, product over independent blocks) is reusable as a pattern.
- Mathlib at the pin (`~/bipolar-busemann/.lake/packages/mathlib/Mathlib/`): `infinitePi`, `Kernel.traj`, Doob
  `maximal_ineq`, optional stopping/sampling, Hoeffding, `strong_law_ae`, scalar CLT + `CramerWold`, Lévy continuity.
  Absent: renewal theory, Wald, LLT, Donsker, Bessel, Brownian existence, Prokhorov on path space (verify the last one:
  search for Prokhorov / `isCompact_closure_of_isTightMeasureSet` / Arzelà–Ascoli `ArzelaAscoli`).
- Vendored here: `BipolarBusemann/Infrastructure/Walk/{IIDShift,StrongMarkov}.lean` (strong Markov, i.i.d. blocks for a
  countable step space). Available to vendor later from `~/directed-distance-ust/DirectedUST/Infrastructure/Brownian/`:
  Lévy–Ciesielski BM on [0,1], Wiener measure on `ContPath`, stopping times, BM strong Markov.

Questions your design must answer, each with a worked proof or a precise reduction:
1. Construction of P̂ as a law on `ℕ → ℤ × ℤ` (Markov kernel ν(·)U(x₂)/U(x₁) via `Kernel.traj`), which needs U harmonic
   for the walk killed below 0; prove harmonicity, U(0)=1, subadditivity U(x+y) ≤ U(x)+U(y), monotonicity, and (3.4).
2. Lemma 3.9: E[H₁] < ∞ under finite variance (a duality/ladder-height count; check whether upward skip-freeness of L
   makes the strict ascending ladder heights ≡ 1 and helps), elementary renewal theorem from the strong law. Note the
   paper's Lemma 3.9 states U(x)/x → c_U; check whether (3.6) (Blackwell) is really needed anywhere.
3. Lemma 3.10 via harmonicity + optional stopping (or the paper's route); exact statement.
4. Persistence: P₀[L_j ≥ 0 ∀ j ≤ n] ≍ n^{−1/2} with explicit constants. Candidate elementary route to check in detail:
   optional stopping E[L_n; T>n] = E[−L_T; T ≤ n] ↑ E[H₁]; Wald's second identity E[L²_{T∧n}] = σ² E[T∧n]; the
   last-minimum decomposition Σ_{k≤n} P(T⁺ > k) P(T > n−k) = 1 (duality); upward skip-freeness for the dual side.
   Either complete it or show where it fails.
5. The tube bound: ∃p>0 ∀N ≥ N₀: P̂_{(0,0)}[E_N] ≥ p, with E_N as in BG25 L2094 but for general ν (scale by σ_L, σ_R).
   This needs a 2-D shape estimate under the conditioning (R̂ is correlated with L̂, and ξ = ΔR − βΔL is uncorrelated
   with ΔL but not independent of it). Give a complete route, or show it reduces to Lemma 3.11.
6. Lemma 3.11: choose a proof route for the exact paper statement (convergence in law, topology of uniform convergence
   on compacts, limit (A, ρA + √(1−ρ²)B) with A a 3-d Bessel process), e.g. (a) [DW20]-style, (b) h-transform of the
   unconditioned Donsker limit + meander/Bessel identification, (c) Skorokhod embedding of L plus a conditional FCLT
   for the orthogonal part, (d) other. Say what path-space machinery each needs that Mathlib lacks (tightness on
   C([0,∞)), Prokhorov, Donsker with only 2+η moments, Bessel-3 construction), and estimate sizes. Also decide how to
   STATE Lemma 3.11 in Lean (carrier of paths; DLQG1's `lem_cond_walk_bm` uses `UniformOnFun` + `TendstoInDistribution`,
   see survey B §1.2) and how to construct the limit object (vendored BM).
7. [Ber93] for the law statement of Prop 4.1: the concatenated walk Ẑ (4.9) has law P̂_{(0,0)}; give a self-contained
   proof for upward-skip-free L (finite-prefix densities U(L_n)/U(0)·1{L≥0} ⇒ equality of laws), including the duality
   identity (4.14).
8. The strong Markov / regeneration inputs (Lemma 3.8, BG25 Lemma 4.9 renewal, Lemma 3.14) with general U.

Deliverable `review/plans/fluctuation-design.md` (≤ 700 lines): for each result a numbered list of Lean-sized packets
(statement in Lean-like pseudocode, inputs, proof sketch, size estimate in lines), the classical inputs and how each is
proved in-project, a recommendation (with reasons) on the Lemma 3.12 route and the Lemma 3.11 route, risks ranked,
and open questions. Sanity-check key estimates numerically with `tools/ref/walksim.py` for at least two step laws
(e.g. weights with ω_{1,2}, ω_{2,1}, ω_{3,1} > 0 and a heavy-tailed family with only 2+η moments) and report the numbers.

Stop condition: design written, or 4 hours of work. No tracked Lean files.
