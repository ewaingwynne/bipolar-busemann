# Launch plan: Lean formalization of *Busemann functions for directed distances in bipolar-oriented planar maps*

Status: **ACCEPTED 2026-11-26.** The author chose the recommended option on Q1–Q3 (§11); recorded
as rulings R0–R3 in `ERRATA.md`. Everything else is an orchestrator default under the approval
policy of §10.
Repository: private `https://github.com/ewaingwynne/bipolar-busemann`, local `~/bipolar-busemann`,
default branch `master`.

## 1. Goal and pinned sources

Formalize every numbered definition and result of Borga–Gwynne–Wang, *Busemann functions for
directed distances in bipolar-oriented planar maps* (56 pp., PDF dated 24 Nov 2026), together with the
displayed claims and the [BG25] passages its proofs invoke "verbatim". The release must compile with
**no `sorry`, no `admit`, no custom axioms**: `#print axioms` may show only `propext`,
`Classical.choice`, `Quot.sound`. The only hypotheses allowed are the definitions of the objects, the
standing assumptions (1.3)–(1.5) on the weights Ω, the stated premises, and author rulings.

| File (`source/`, hashes in `source/SHA256SUMS`) | Role |
|---|---|
| `busemann.pdf` (`ea31970c…fb74`) | compiled paper; result numbers follow it |
| `paper.txt` (`pdftotext -layout`, 3567 lines) | line locators `paper.txt:Lx-Ly` |
| `secondary/bg25-arxiv-2510.26123v2/` (PDF, transcript `bg25-v2.txt`, TeX) | [BG25] v2 (13 Nov 2026). Most proofs in §§3–4 are "verbatim as [BG25, …]". The graph and the provers read these passages: `bg25-v2.txt` L1911–2192 (Lemmas 4.8–4.12, proofs of Prop 4.3 and Lemma 4.6), L2193–2622 (§4.3, Prop 4.7 via Lemmas 4.13–4.15), L2739–2886 (§5.2, Lemmas 5.2–5.3, Thm 1.4), L2887–3131 (§5.3, Lemmas 5.4–5.7, Thm 1.7) |
| `secondary/kmsw19-arxiv-1511.04068v2/` | [KMSW19] §2.1–2.2, the proof of the bijection (our Thm 2.5) |
| `secondary/ghs20-arxiv-1711.00723/` | [GHS20] Prop 3.16 and Lemma 3.13 (template for Prop 2.11) |

No TeX source of the paper was supplied (**Q3**). The transcript garbles formulas, so the PDF is
authoritative and every frozen statement is checked against it.

**Erratum candidates noticed while planning** (to be confirmed by the M1 audit):
- The paper mixes [BG25] versions. "[BG25, Definition 3.8]" and "[BG25, Lemma 3.10]" (Remark 2.12)
  use v2 numbering. "[BG25, Lemma 3.8] shall be replaced by Lemma 2.13" (paper.txt:L2317) uses v1
  numbering (v1 Lemma 3.8 = v2 Lemma 3.10). We pin v2 and map v1 references in `ERRATA.md`.
- paper.txt:L1076: `c1 exp(−c2 n_k^{−α})` should read `c1 exp(−c2 n_k^{α})`.
- paper.txt:L987: "{λ0} ∪ β0R (resp. β0L) … of Mn,∞" should read {λn} ∪ βnR (resp. βnL).
- Lemma 4.10 (paper.txt:L2626): "for each k ∈ Z" should read k ∈ Z≥0 (y_k exists only for k ≥ 0).

## 2. Inventory (`paper.txt` lines)

| § | Items |
|---|---|
| 1.1 | **Def 1.1** directed / acyclic / bipolar L102 · **Def 1.2** LDP, SDP (±∞ conventions) L112 |
| 1.2 | face type (a,b) L175 · **Def 1.3** Ω-weighted map M_n, (1.1)-(1.2) L183 · standing assumptions (1.3)-(1.5) L208-228 · I (1.6), c (1.7), ν (1.8) L234-251 · (1.9) mean zero, (2+η)-moments L253 · ρ ∈ (−1,0), γ (1.10) L258 · M_{−∞,∞} as local limit L276 · leftmost/rightmost directed paths L316-333 · β_0^L, β_0^R L334 · **Def 1.4** M_{0,∞} L342 · **Def 1.5** Busemann function along {u_k} L356 |
| 1.3 | boundary vertices x_k L372 · **Thm 1.6** L379 · **Thm 1.7** (i)-(iv) L399 · β_0^V, y_k, β_{−1}^V, z_k L437 · **Prop 1.8** (existence, (i)-(v), Y_{−1} =ᵈ Y) L445-486 |
| 2.1 | **Def 2.1** maps with missing edges L547 · **Def 2.2** four boundaries L573 · **Def 2.3** KMSW procedure L604-679 · Remark 2.4 L680 · **Thm 2.5** KMSW bijection [KMSW19, Thm 2] L702 · E(n,ℓ,r) (2.3) L713 · **Cor 2.6** + the C_{n,ℓ,r} identity L719-781 · **Lemma 2.7** (2.7) L786 · **Lemma 2.8** (2.8) L816 |
| 2.2 | **Def 2.9** infinite KMSW L854 · Remark 2.10 ((2.10), half-plane structure, gluing) L878 · **Prop 2.11** L918 (proof App. A) · Remark 2.12 L943 · M_{a,b}, λ_n L947 · β_n^L, β_n^R L957 · **Lemma 2.13** (2.11) L970 · Ω*, ν* (2.12)-(2.13) L1051 · **Lemma 2.14** reflection symmetry L1068 · **Lemma 2.15** merging of rightmost/leftmost paths L1114 |
| 2.3 | **Def 2.16** (leftmost/rightmost) XDP geodesic L1159 · **Def 2.17** Boltzmann map (2.14) L1179 · **Lemma 2.18** (2.15)-(2.18) L1211 · **Lemma 2.19** conditional independence, bijection Φ, (2.19)-(2.21) L1272 |
| 3.1 | ladder process (3.1) L1401 · renewal function U (3.2) L1415 · h-transform P̂ (3.3)-(3.4) L1427 · **Def 3.1** quadrant map L1455 · construction remark L1493-1531 · **Def 3.2** cut vertex L1548 · **Prop 3.3** L1559 · Remark 3.4 · **Def 3.5** infinite XDP geodesic L1586 · **Lemma 3.6** L1599 · **Prop 3.7** L1610 |
| 3.2 | **Lemma 3.8** (3.5) L1654 · renewal structure = [BG25, Lemma 4.9] L1744 · **Lemma 3.9** (3.6)-(3.7) L1768 · **Lemma 3.10** = [CC08, Lemma 4.1] (3.8)-(3.9) L1793 · **Lemma 3.11** invariance principle (App. B) L1812 · **Lemma 3.12** (3.10) L1839 · proofs of Prop 3.3, Lemma 3.6 L1852 |
| 3.3 | proof of Prop 3.7 = [BG25 §4.3] with five changes L1864 |
| 3.4 | **Def 3.13** bead L1915 · first bead D L1923 · **Lemma 3.14** (3.11)-(3.14) L1932 |
| 4.1 | Remark 4.0 L2073 · β_n (4.1), M̂_{n,∞}, M̂′_{n,∞} L2104-2170 · **Prop 4.1** L2172 · **Lemma 4.2** L2185 · τ_k (4.2) L2237 · **Lemma 4.3** (4.3) L2247 |
| 4.2 | proof of Thm 1.6 = [BG25 §5.2] with four changes L2303 |
| 4.3 | **Lemma 4.4** coalescence L2342 · **Lemma 4.5** L2409 · θ_k (4.4) L2458 · **Def 4.6** slices G_k L2484 · **Lemma 4.7** L2495 · **Lemma 4.8** (4.5) L2501 · proof of Thm 1.7(i)-(iii) L2509 · proof of Thm 1.7(iv) L2520 |
| 4.4 | reflected objects L2546 · **Argument 4.9** L2597 · **Lemma 4.10** L2626 · proof of Prop 1.8 L2634 · (4.6), **Def 4.11** slices H_k L2667 · **Lemma 4.12** L2686 |
| 4.5 | proof of Prop 4.1, first statement L2725-2815 · **Lemma 4.13** (4.7)-(4.12) L2844 · proof of the law statement via [Ber93], (4.13)-(4.14) L3064-3143 |
| A | S, τ_x, D_n (A.1)-(A.3) L3150 · **Lemma A.1** (A.4)-(A.14) L3170 · Remark A.2 · proof of Prop 2.11 (A.15) via [DZ10], [GHS20, Lemma 3.13] L3302 |
| B | proof of Lemma 3.11 via [DW20, Thm 2], (B.1)-(B.10) L3347 |

Counts: about 25 definitions (numbered and displayed) and 37 numbered results (Thms 1.6, 1.7, 2.5,
Cor 2.6, Props 1.8, 2.11, 3.3, 3.7, 4.1, Lemmas 2.7, 2.8, 2.13–2.15, 2.18, 2.19, 3.6, 3.8–3.12, 3.14,
4.2–4.5, 4.7, 4.8, 4.10, 4.12, 4.13, A.1, Argument 4.9). On top of these come the [BG25] lemmas the
proofs reproduce "verbatim" (BG25 Lemmas 4.9, 4.13–4.15, 5.2, 5.3).

**Out of scope by default (Q2):**
- Remark 2.4's claim with omitted proof: infinitely many boundary vertices without outgoing edges
  when ν charges some (−x, y) with x ≥ 2.
- Remarks 2.12, 3.4, 4.0 and A.2, the footnotes, and the LQG heuristics of §1.
- The unproved expectation after Def 3.1 (paper.txt:L1537).

The substantive content of Remark 2.10 and of the construction remark after Def 3.1 is used by
proofs, so it becomes graph nodes.

## 3. Base libraries and toolchain

Surveys: `review/M0-survey-maps.md` (DLQG1 map/KMSW side), `review/M0-survey-walks.md`
(random-walk side, the sibling project, and Mathlib). Both are Sonnet surveys and read-only.

- **Pins:** `leanprover/lean4:v4.36.0-rc2` and Mathlib `9d581dff` (tag `v4.36.0-rc2`). These are the
  pins of DLQG1 and of `~/directed-distance-ust`, whose built Mathlib is hard-linked at no disk cost.
  The project is a **Lean module project**: every file starts with `module`. Lake options are copied
  from DLQG1 (`maxSynthPendingDepth = 3`, `autoImplicit = false`).
- **DLQG1** (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @ `5c4602b`, Apache-2.0, the formalization
  of [BG25], 873k lines) is a **Lake git dependency**. We import only narrow generic modules (about
  10k lines in total):
  - `DirectedPath/*`: quiver `ldp`/`sdp`, extremal paths, the Busemann separator lemma.
  - `PlanarMap.CombinatorialMap` / `DirectedMapWithMissing`, `PlanarMap.MirrorMap` (mirror =
    inverse rotation), `PlanarMap.GeneralEndpointGeodesic` (XDP geodesics on any finite acyclic map),
    `PlanarMap.FiniteBipolarBoundary` (a face-degree-free bipolar carrier) and `PermutationSplice`.
  - `Probability.BSLocalCriterion*` and `BSLocalCylinderMeasurable`: the topology generated by
    ball-class cylinders, and the theorem that convergence of laws ⇔ convergence of all ball-class
    probabilities.
  - `FiniteAlphabetHoeffding`, `CountableMarkovTrajectory`, `IIDHewittSavage`, `CutIndependence`,
    `IndependenceTwoSided`, `ShiftIndependenceInduction`, `RenewalCountDichotomy`,
    `CountableRegenerationAssembly`.

  Every import is closure-checked first, because some 10-line generic lemmas sit in files with
  500-module closures. Such lemmas are copied with an Apache-2.0 attribution header and logged in
  `PROVENANCE.md`.
- **Everything KMSW-specific in DLQG1 is hard-wired to the 3-step walk** (`Fin 3`, triangle faces,
  U(x) = x + 1, the Pitman transform). That covers the stage machine, rotation tables, the bijection,
  the infinite colimit, the Boltzmann space, cut/glue, the quadrant map, and the proofs of Props 4.3,
  4.7 and 5.1. It serves as a **pattern only**. The general-face KMSW library is written fresh; the
  survey estimates 40–70k lines. Two pieces of good news:
  - DLQG1's proof of BG25 Prop 3.9 already has our Appendix A architecture: a sub-exponential lower
    bound, finite-alphabet Hoeffding on window frequencies (no large-deviation theory), a
    deterministic ball-from-window comparison, and the ball criterion.
  - Its BG25 Prop 5.9 (reflection via finite mirror + local limit) is the same proof as our
    Lemma 2.14.
- **`~/directed-distance-ust`** (the author's BGW26a project, same pins) is **not** a Lake dependency.
  It is a private repo, and any of its modules that touches its `Frozen/` preamble drags in 49 DLQG1
  modules. Instead, its small Mathlib-only generic files are vendored with provenance headers:
  - `Walk/StrongMarkov` + `Walk/IIDShift`: strong Markov and i.i.d. blocks for any countable step
    space, 564 lines.
  - `Brownian/{LevyCiesielski,Stopping,StrongMarkov}`: Brownian motion existence and strong Markov,
    needed only for Lemma 3.11.
  - `LimitTheory/HeavyMaxL2`: Kolmogorov's inequality.
- **Mathlib at the pin has** `infinitePi`, `Kernel.traj` (Ionescu-Tulcea), Doob's maximal inequality,
  optional stopping/sampling, Hoeffding, the strong law, the scalar CLT + Cramér–Wold, Lévy
  continuity, and Kolmogorov 0-1. **It lacks** renewal theory, Wald, the local limit theorem,
  Rosenthal, large deviations, Donsker, Bessel processes, and Brownian existence.

## 4. Process (skills `lean-orchestrator`, `build-proof-dependency-graph`, `lean-statement-audit`)

Order: **author-frozen anchors → anchored source graph → Lean proofs → seal + audit**.

1. **Source audit + design (M1).**
   - Fresh Sonnet auditors read the paper slice by slice, refute-first. They check every "verbatim as
     [BG25, …]" claim against the BG25 text in the general setting: BG25 uses triangle-specific facts
     (U(x) = x + 1, three step types, the Pitman transform).
   - Python oracles (`tools/ref/`) enumerate small KMSW maps. They test the Thm 2.5 counts, the
     Cor 2.6 / Lemma 2.18 weights, the finite reflection symmetry, Lemma 2.19 on small maps,
     Lemma 3.14, and the Lemma A.1 constants.
   - Four design spikes, each independently audited, fix the carriers and the proof routes (§5, §6)
     before any anchor is written.
   - Exact Lean declarations are elaborated in untracked probes, and a fresh reviewer compares each
     one with the source.
2. **Freeze (M2).** One public declaration per file in `Frozen/`, one manifest entry each (source
   lines, export, ABI hash, state). Theorem bodies are `by sorry` in state `DRAFT_SORRY`. These are the
   only `sorry`s ever allowed; they are quarantined, and the release gate requires zero of them.
3. **Dependency graph (M3).** `DEPGRAPH.md` + `DEPGRAPH_COVERAGE.md` over the paper and the pinned
   BG25/KMSW19/GHS20 passages. Slice extraction, fresh slice reviewers, a global reviewer and a
   global verifier, then the full linter gate.
4. **Proofs (M4–M10).** Provider modules below the anchors, assigned from the dependency-ready
   frontier, one bounded brief per packet (owned files, allowed inputs, stop condition, hard rules).
5. **Seal + audit.** A seal changes only the proof body (`by exact …`). Then the checker, an
   exact-export compile, `#print axioms`, and an independent refute-first Sonnet audit. An anchor is
   `PROVED` only when all of them pass.
6. **Tooling** is copied from `~/directed-distance-ust/tools` (module-project versions, used in six
   campaigns): `check.sh`, `check_frozen_anchors.py`, `check_lean_modules.py`, `leanprobe.py`,
   `freeze_from_probe.py`, `manifest_add.py`, `seal.py`, `graph_merge.py`, `apply_review.py`,
   `mark_reviewed.py`, `make_inventory.py`, `packet_edit.py`, `check_results.py`, `proof_depgraph.py`.
   The gate checks joint importability.

## 5. Cited inputs and how each is handled

No externals: every cited input is proved in-project, taken from Mathlib/DLQG1, or re-routed with
the statement kept.

| # | Input | Used for | Plan |
|---|---|---|---|
| I1 | KMSW bijection [KMSW19, Thm 2] (our Thm 2.5), for general face types, onto all finite bipolar maps up to isomorphism | Cor 2.6, Lemma 2.18, Lemma 2.19, Prop 2.11, Lemma 2.14 | **prove in-project**. Injectivity by recovering the walk; surjectivity by peeling, following KMSW19 §2.1 and the architecture of DLQG1's triangle proof (forward = stage induction, injective = inverse walk, surjective = contour-order induction) |
| I2 | BS local limit (Prop 2.11): [GHS20, Prop 3.16, Lemma 3.13], large deviations [DZ10], Stone's LLT [Sto67], Rosenthal [Ros70] | Prop 2.11, hence Lemma 2.14 | **prove in-project**, statement kept. Route as in DLQG1's BG25 Prop 3.9: finite-alphabet Hoeffding on a truncation of I replaces [DZ10] (only concentration at a rate ≫ n^α is used); a deterministic ball-from-window comparison replaces [GHS20, Lemma 3.13]; BS convergence via DLQG1's ball criterion. The lower local estimate in Lemma A.1 is either an LLT or an elementary pigeonhole/Kolmogorov argument; spike C decides |
| I3 | Reflection symmetry (Lemma 2.14), proved through uniqueness of the local limit | Lemma 2.15 (leftmost), Lemma 2.19 (rightmost), Prop 4.1, Argument 4.9, Prop 1.8 | as in the paper: weighted finite mirror (face type (a,b) ↦ (b,a), Ω ↦ Ω*) + Prop 2.11 for Ω and Ω*. No walk-level proof exists: time reversal of the walk realizes orientation *reversal*, not the mirror |
| I4 | Walk conditioned to keep L ≥ 0 [BD94, Thm 1] as the Doob h-transform (3.3)-(3.4) | Def 3.1 onward | (3.3)-(3.4) taken literally. The law is the Markov chain with kernel ν·U(x₂)/U(x₁) via `Kernel.traj`, once U is shown harmonic for the killed walk |
| I5 | E[H_1] < ∞ (Wiener–Hopf [Fel71 XVIII.5]), renewal theorem [Fel71 XI.1] | Lemma 3.9 | in-project. E[H_1] < ∞ from finite variance via the duality lemma and a ladder-height count. (3.7) needs only the elementary renewal theorem (strong law), not Blackwell's (3.6) |
| I6 | [CC08, Lemma 4.1] | Lemma 3.10 | in-project: harmonicity and subadditivity of U, optional stopping, Lemma 3.9 |
| I7 | Invariance principle for the conditioned walk [DW20, Thm 2] (our Lemma 3.11, with a Bessel-3 limit) | **only** Lemma 3.12 | **Q1**. BG25's Lemma 4.12 consumes one consequence: a uniform positive lower bound on a diffusive "tube" event (bg25-v2.txt:L2094-2120). DLQG1 proved even that via the exact Pitman transform, which fails for general ν. So the tube bound needs new work either way: persistence P[L ≥ 0 on [0,n]] ≍ n^{−1/2} (an elementary route through optional stopping, Wald's identity, the last-minimum decomposition and the upward skip-freeness of L looks feasible), plus a 2-D shape estimate for the conditioned walk. **This is the largest risk on the probability side**; spike B decides the route |
| I8 | Renewal argument [BG25, Lemma 4.9, proof of Prop 4.3] | Prop 3.3 | in-project. DLQG1's abstract step `ae_infinite_of_geometric_count` is imported; regeneration is redone for general U |
| I9 | [Ber93, Thms 2.3, 2.4(i)] (jumps below the running minimum replaced by +1 jumps give the h-transformed law), duality lemma [Fel71 XII.2] | Prop 4.1 (law statement) | in-project, specialized to upward-skip-free L, which is the case the paper uses. Both laws are characterized by finite-prefix densities U(L_n)/U(x) |
| I10 | Strong Markov for the bi-infinite i.i.d. walk; oscillation (2.10) | everywhere | vendored strong-Markov and i.i.d.-block library (countable step space) |

## 6. Carriers and proposed frozen surface (fixed in M1, approved in one packet)

**Carrier design (M1 spike A, `review/plans/carriers.md`, audited before any anchor):**
- **Steps and walks.** `I` is a subtype of `ℤ × ℤ`. A structure `Weights` carries Ω, η and
  (1.3)-(1.5); ν is defined by (1.8). The probability spaces are `infinitePi` products of ν on
  `ℤ → I` and `ℕ → I`.
- **Finite maps.** Abstract finite bipolar maps are rotation systems with orientation (DLQG1's
  face-degree-free `DirectedMapWithMissing` / `BipolarMapWithBoundaryBase`, if spike A confirms the
  fit), up to isomorphism. On top: face types, the counts f_{a,b}, boundary lengths, and the classes
  M_{n,ℓ,r}, M_{ℓ,r} as countable types. Def 1.3 and Def 2.17 are measures on these countable types.
- **KMSW procedure (Def 2.3).** A literal state machine for general steps (−x, y): active edge, the
  four boundary lists, faces with their left/right boundary paths, missing flags. The rotation system
  is read off the state, and planarity, acyclicity and Lemma 2.7 are proved by induction on the
  procedure. Lemma 2.8, the boundary formulas and the walk-minimum descriptions are lemmas, never
  definitions.
- **Infinite maps (Def 2.9).** Walk-built, the paper's own "separate definition"
  (paper.txt:L947-956) of M_{−∞,∞}, M_{a,b} and λ_n by the infinite KMSW procedure. Edges are
  indexed by ℤ, and vertex identification and rotation are the stabilized finite ones. The
  local-limit characterization is then the content of Prop 2.11.
- **Left/right of a path.** Defined combinatorially: the faces on one side are those reachable from
  the faces adjacent to that side without crossing the path. This gives M_{0,∞} (Def 1.4), M̂_{n,∞},
  M̂′_{n,∞}, M^L/M^R (Lemma 2.19), M̊^{L,q}, M̊^{R,q} (Lemma 4.5) and the slices G_k, H_k
  (Defs 4.6, 4.11), all without the Jordan curve theorem.
- **Map-valued random variables.** Finite maps (M^L, M^R, G_k, H_k, the first bead D) are random
  elements of countable iso-class types. Infinite rooted maps (M̂, M̂′, M̊…) are random elements of the
  space of rooted locally finite map classes, with the topology and σ-algebra generated by the
  radius-r ball classes (DLQG1's `localClassTopology`). For locally finite rooted maps this is the
  Benjamini–Schramm local topology. "Law", "independent" and "converges locally" for maps
  (Props 2.11, 3.7, 4.1, Lemmas 2.14, 4.5, 4.7) are taken in this space. Lemma 2.14's "any
  orientation-reversing homeomorphism" acts on combinatorial maps as the mirror (inverse rotation).
- **Directed paths and distances (Defs 1.2, 2.16, 3.5).** LDP/SDP on the quiver of present directed
  edges (DLQG1's generic `ldp`/`sdp`); leftmost/rightmost through the rotation system.
- **Busemann functions (Def 1.5).** A predicate on U : K → ℤ exactly as in (1.11)-(1.12).
  - Thm 1.6 and the existence parts of Prop 1.8 are ∃! statements on one almost-sure event.
  - Thm 1.7 and Prop 1.8 (i)-(v) quantify over every measurable X that a.s. satisfies the predicate.
    This is the convention of the BGW26a formalization (its ruling AUTO-8).

**Theorem anchors** (about 25 after conjunct splits; splits without a shared witness are AUTO):

| Anchor | Shape |
|---|---|
| Thm 1.6 | for XDP ∈ {LDP, SDP}: a.s. the Busemann function of M_{0,∞} along (x_k)_{k∈ℤ} exists (Def 1.5) |
| Thm 1.7 (i)-(iv) | independent increments; stationarity for k ≥ 1 and for k ≤ 0 separately; the deterministic bounds; X(1) not a.s. constant |
| Prop 1.8 | existence of Y and Y_{−1}; (i)-(iv) for Y; (v) Y independent of X restricted to [0, ∞); Y_{−1} =ᵈ Y |
| Thm 2.5, Cor 2.6 | KMSW bijection for general face types; the conditioned-walk description of M_n and the formula for C_{n,ℓ,r} |
| Prop 2.11 | all three statements: the sub-exponential bound for some ℓ, r, (n_k); local convergence of the uniformly rooted maps; limit law independent of the choices and equal to the walk-built map |
| Lemmas 2.13, 2.14, 2.15 | half-plane structure of M_{n,∞}; reflection symmetry; merging of rightmost/leftmost paths |
| Lemmas 2.18, 2.19 | Boltzmann law of the conditioned walk; conditional independence (leftmost and rightmost, LDP and SDP) |
| Prop 3.3, Lemma 3.6, Prop 3.7 | cut vertices; existence/uniqueness of infinite leftmost/rightmost geodesics; independence of the two sides of the geodesic |
| Lemma 3.11 | invariance principle (if in scope, Q1) |
| Lemma 3.14 | law of the first bead |
| Prop 4.1 | independence of M̂_{n,∞} and M̂′_{n,∞}; M̂_{n,∞} has the law of the quadrant map |
| Lemmas 4.7, 4.12 | geodesic slices independent / identically distributed (these feed the companion papers) |

The remaining lemmas become graph nodes: 2.7, 2.8, 3.8–3.10, 3.12, 4.2–4.5, 4.8, 4.10, 4.13, A.1,
Argument 4.9 and the BG25 lemmas. Their exact Lean forms are written when they are proved, audited
against the source, and mapped in `RESULTS.md`, as in the earlier projects.

## 7. Phases

There are three fronts:
- **A**: finite and infinite map combinatorics.
- **B**: walk probability (fluctuation theory, the conditioned walk).
- **C**: local limit and reflection; it needs A's Thm 2.5 and B's walk tools.

With two agents at a time, two fronts run in parallel.

| Phase | Content | Main risk |
|---|---|---|
| **M0** | Lake project, DLQG1 dependency, hard-linked Mathlib, vendored files, tools, `CLAUDE.md` with hard rules | — |
| **M1** | Source audit in 4 slices (§§1–2.1 + KMSW19 §2; §2.2–2.3 + App. A; §3 + App. B + BG25 §4; §4 + BG25 §5) and Python oracles. Spikes, each audited: A carriers; A′ Thm 2.5 inverse/peeling for general faces; B fluctuation theory (U, h-transform law, [Ber93], persistence, tube bound, Lemma 3.11 route); C Appendix A (lower local estimate, truncated Hoeffding, ball locality). Then anchor probes and a fresh surface review | carrier choice; tube bound |
| **M2** | Freeze; statement packet `review/approvals/M1-M2.md` (**the single planned approval stop**) | — |
| **M3** | Dependency graph (paper + BG25 + KMSW19 passages), slice reviews, global review + verifier, linter gate | "verbatim" proofs hide steps |
| **M4** (A) | KMSW state machine for general faces, rotation system, planarity, Lemmas 2.7, 2.8; abstract bipolar maps; **Thm 2.5** (injectivity + peeling surjectivity), Cor 2.6, Lemma 2.18; finite geodesics (Def 2.16), cut/glue Φ and **Lemma 2.19**, weighted finite mirror | **high**: peeling, planar cut-and-glue |
| **M5** (A) | Infinite KMSW (Def 2.9), Remark 2.10 facts, **Lemma 2.13**, rightmost merging (Lemma 2.15, first half), M_{0,∞}, x_k, β paths, Lemmas 4.2, 4.3, M̂, M̂′, ball locality | infinite-map carrier |
| **M6** (B) | i.i.d. walks on a countable step set, oscillation, ladder process, U, duality; Lemmas 3.9, 3.10; P̂ as a Markov law; tube bound (or Lemma 3.11) → Lemma 3.12 → renewal → **Prop 3.3** via Lemma 3.8; **Lemma 3.14**; [Ber93] splitting | **highest**: tube bound |
| **M7** (C) | Lemma A.1, local limit of the conditioned walk, **Prop 2.11**, **Lemma 2.14**, Lemma 2.15 (leftmost), Lemma 2.19 (rightmost) | large new infrastructure |
| **M8** (A+B) | Lemma 3.6, **Prop 3.7** (BG25 §4.3 generalized), **Prop 4.1** (reflection + Lemma 4.13 + [Ber93]) | conditional laws |
| **M9** (A+B) | **Thm 1.6** (BG25 §5.2), Lemmas 4.4–4.8, **Thm 1.7**, Argument 4.9, Lemma 4.10, **Prop 1.8**, **Lemma 4.12** | reflection bookkeeping |
| **M10** (B) | **Lemma 3.11** in full (Bessel-3 limit, vendored Brownian motion), if Q1 keeps it and Lemma 3.12 did not already go through it | analytic size |
| **M11** | Closure: seals and audits, `RESULTS.md`, dead-code removal, fresh-clone build, README, final report | — |

Rough size: 1.3–2.2·10⁵ Lean lines. The surveys estimate the general-face KMSW library at 40–70k,
the infinite map + local limit + mirror at 30–40k, fluctuation theory + tube bound at 15–30k,
Lemma 3.11 at 15–30k, and the BG25-pattern §§3–4 arguments at 20–30k. For comparison, the BGW26a
campaign took 1.1·10⁵ lines in six days, and DLQG1 needed 8.7·10⁵ for the triangulation case: its
code is a pattern, not something to port. Milestones roll over automatically.

## 8. Agents and budget

- At most **two subagents at once** (Fable counts). Writers, extractors and auditors are Sonnet.
- **Fable** only for an especially hard packet, normally after a Sonnet attempt failed; never two at
  once; resumed with `SendMessage` rather than relaunched. Likely candidates: the tube bound / 2-D
  shape estimate, peeling surjectivity in Thm 2.5, and the cut/glue bijection of Lemma 2.19.
- Hard packets are split into Sonnet-sized briefs: a conditional `X_of_h` helper, a separate prover
  for `h`, and a 3-line provider.
- Every audit uses a fresh agent. Subagents never spawn subagents.

## 9. Risks

1. **Tube bound for the conditioned 2-D walk** (Lemma 3.12, hence Prop 3.3 and everything after).
   The Pitman shortcut used by DLQG1 is unavailable for general ν. Mitigation: spike B first,
   elementary persistence bounds, then either a direct shape estimate or Lemma 3.11 in full. Fable is
   reserved here.
2. **Lemma 2.14 needs the whole local-limit machinery** (Thm 2.5, Prop 2.11), on the critical path
   to Prop 4.1. Mitigation: DLQG1's BG25 Prop 3.9 / 5.9 architecture, ball criterion imported,
   front C started as soon as Thm 2.5 lands.
3. **Planar topology without the Jordan curve theorem** (Lemmas 2.13, 2.19, 4.2, 4.13, Prop 4.1's
   measurability claims, "left/right of a path" everywhere). Mitigation: combinatorial side-of-path
   definitions and induction over the KMSW procedure, fixed in spike A.
4. **"Verbatim as [BG25]" proofs** may rely on triangulation-specific facts. Mitigation: the M1 audit
   checks each one; the graph models the BG25 passages directly.
5. **Errata.** The paper is unrefereed. The M1 audit checks every count and constant: Lemma A.1,
   (2.4)-(2.6), (2.21), (3.11)-(3.14), (4.13)-(4.14), (B.2)-(B.9).
6. **Disk.** 21 GB are free on the shared disk. The DLQG1 import closure (~10k lines) and our build
   fit; large builds are checked with `df` first.

## 10. Approvals, pushes, ledgers

- **Approvals (same policy as the last six projects).** The orchestrator AUTO-approves obvious
  decisions and logs them as `AUTO-n` in `ERRATA.md`:
  - literal transcriptions or convention choices with two fresh ACCEPT reviews;
  - choices that follow earlier rulings or the base formalizations' conventions;
  - local errata with one unambiguous fix;
  - conjunct splits without a shared witness;
  - mechanical companions;
  - re-routes that keep the statement.

  Everything else goes into **one packet per phase**, asked as one clickable question set. The only
  planned stop is the statement surface (M1+M2). AUTO never covers anything weaker than the literal
  source.
- **Pushes** go to the private repo after every milestone commit, without asking. The repo is never
  made public without asking.
- **Ledgers:**
  - `STATUS.md`: anchors, packets, and the fields `DRAFT_ANCHORS`, `UNREGISTERED_SORRIES`,
    `DRAFT_IMPORT_VIOLATIONS`, `SEALED_THIS_TURN`;
  - `ERRATA.md`: rulings `R*`, `AUTO-*`;
  - `RESULTS.md`: paper → Lean;
  - `PROVENANCE.md`: vendored and copied code;
  - `review/`: audits, packets, plans.

## 11. Questions for the author (the only stop before M0)

Answers are recorded as rulings R1–R3 in `ERRATA.md`.

- **Q1. Lemma 3.11** (invariance principle for the conditioned walk, from [DW20]; 15–30k lines).
  The paper uses it only for one tube estimate inside Lemma 3.12. Default: formalize it in full.
  Spike B decides whether Lemma 3.12 goes through it or through a direct tube bound; if it is
  direct, Lemma 3.11 moves to M10, off the critical path. Alternative: prove only the tube estimate
  that Lemma 3.12 consumes, and record Lemma 3.11 as a coverage gap in `RESULTS.md`.
- **Q2. Exclusions.** Default: the list in §2. Alternative: also formalize Remark 2.4's
  omitted-proof claim (a short Borel–Cantelli argument once the infinite map exists).
- **Q3. Source.** Default: work from the PDF and its transcript. If the TeX source exists, adding
  it to `source/` makes formula checks more reliable.

Decided by the orchestrator under §10, with no question asked:
- Thm 2.5, Prop 2.11 and Lemma 2.14 are proved in full (they are on the critical path, and the
  earlier campaigns ruled out externals).
- Walk-built infinite maps; ball-class (Benjamini–Schramm) topology.
- DLQG1 as a Lake dependency with narrow imports; vendoring of the small generic files from
  `~/directed-distance-ust`.
- The "every measurable version" Busemann convention.
