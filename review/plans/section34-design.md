# Spike D: design of Lemma 3.6, Prop 3.7, Lemma 3.14 (quadrant-map geodesics, beads) and of the Section 4 anchors (Prop 4.1, Lemmas 4.7 and 4.12, Thm 1.6, Thm 1.7, Prop 1.8)

Author: design worker SD. Status: design plus numeric oracles. **No Lean was written** and no Lean probe was needed; Lean facts were read from
`BipolarBusemann/{Frozen,Internal,Infrastructure}`, from `Mathlib` and from `.lake/packages/DirectedDistances` (all marked "read"). Python evidence:
`.lake/probes/sd/{sd_checks.py,zhat_indep.py}` (deleted afterwards; reproduced in Appendix A/B). Sources read in full: briefs, `S3.md`, `S4.md`, `local-limit-design.md`
(§4, §7, §8), `maps-side-design.md` (§0, §6, §7), `fluctuation-design.md` (§3-§7), paper L1569-1620, L1855-1930, L2290-2420, all 16 frozen anchor files, the frozen
definitions they use, and all DEPGRAPH nodes reachable from the 16 roots (about 226 nodes outside the sealed material). Conventions follow `kmsw.py`/`geodesic.py`
(darts `2e` forward, `2e+1`; `phi` = next dart of the face on the left; `Info.out_right_to_left`). Numbering of the paper follows the PDF (S4-T1: [BG25, Lemma 3.8] means Lemma 3.10).

## 0. Result in one screen

* **Two frozen statements are not provable as written (details §9, evidence §2 check A).** `IsQMostGeodesic` (frozen) uses `SideEdgesHalf ζ (range p)`, whose
  left and right face sets are the dual-adjacency closures of the faces next to *all* edges of `p`, never crossing `p` and never entering the external face.
  For a start vertex `x` that is **not on the external face** (every interior vertex), the faces around `x` connect the left and the right of `p(0)` without crossing
  `p`, so both closures contain the same core component (the faces around `x`); the clause "all other geodesics lie weakly right of `p`" is (almost) vacuous and `IsQMostGeodesic` collapses to
  `IsInfGeodesic`. Hence `∃! p` in **`lemma_3_6` (∀ x : HalfPlane ζ)** fails whenever some interior `x` has two distinct infinite XDP geodesics (ties), and the
  **H-part of `lemma_4_12`** (first conjunct, `sliceH.isSome`; `qGeodY` is computed at `y_k`, which are interior vertices of `M_{0,∞}`) fails for the same reason.
  The paper's Definition 3.5 has the extra clause "and to the left of the rightmost directed path from `x`", which the frozen docstring wrongly calls implied.
  Finite-map evidence: 2977/2977 (maps ≤ 7 edges) interior-start geodesics have `L ∩ R ≠ ∅`; 0 of 17 684 boundary and 0 of 10 901 source-start ones; in the 441 (7 edges)
  resp. 4177 (8 edges) interior (map, x, XDP) cases with ≥ 2 geodesics the frozen notion is non-unique in 376 resp. 3481 (in the other 65 the geodesic `p` touches the external face again and pinches off a pocket of faces that the other geodesic enters; the side condition excludes only such pockets, never anything in the component of the faces around `x`). A minimal counterexample is the 5-edge map with edges `0→1, 0→1, 0→2, 2→1, 2→1` (two parallel edges out of the interior vertex 2).
  A repair that is correct on all 441 + 4177 + 3742 + 2950 tested cases (boundary and source cases unchanged) is given in §9; it needs an author ruling (frozen file).
* **Everything else is provable as frozen.** All other conjuncts were checked for non-vacuity and for the quantifier structure (§9, items F2-F6). Observation F2: Thm 1.7 and
  Prop 1.8 quantify over *every* measurable `X`/`Y` that a.s. satisfies `IsBusemann`, whose clause "for every admissible sequence" is vacuous if no admissible sequence exists; so the
  SOURCE_GAP node `thm:1.6#common-sequence` is not optional: without it Thm 1.7(i) is false. A one-line proof is available (§5.3).
* **Architecture (decisions D1-D7, §3).** Two worlds (walk `ζ ∼ P̂` and walk `ξ ∼ lawZ`); the bridge between them is the **concatenated-walk coupling `Ẑ`** of Lemma 4.13 (pathwise
  `hatMap (shiftSeq ξ 0) = ballOfHalf (Ẑ ξ)` plus `Ẑ_* lawZ = P̂`), which is *already needed* for the law statement of Prop 4.1; combined with **recovery** `Ẑ = Φ̂(hatMap)` (the LL-T1/T2 rules on a
  half-plane map) it makes `Ẑ` a function of the map, and so removes the need for class-level geodesic functionals on `LocalMap`. Reflection transport is **not redesigned**: packets
  LL-T1..T6 of `local-limit-design.md` are used as they stand (dependencies in §8.2).
* **Size.** 25 new packets, about **38k Lean lines** (§8: G 13.9k incl. the reverse-martingale infrastructure, B 21.3k, W/C 2.5k), plus the LL-T chain (18.3k) and LL-D (3.4k) already planned, plus the CG/IN chains (25k) in progress.
  DLQG1 for the corresponding triangulation results is much larger: `PaperProofs/Section4` 44.4k lines (Thin* 7.7k, SelectedCut* 5.9k, Lemma414* 1.4k), `Section5` 197k lines
  (`GeoInfty*` alone 112k), `KMSW/M0Cut*` 3.5k; it works with measurable *code* spaces, which our carriers avoid. We pattern, never import (closure of every DLQG1 module we would want is in §6).
* **Critical path (§8.3).** §4 is gated by the lemma_2_15_left coupling (LL-T1 → T2 → T3 → IN8 → B2): ≈ 18.8k lines to Thm 1.6, ≈ 24.5k to Lemma 4.12. §3 (Prop 3.7, Lemma 3.14) is
  independent of the reflection and is gated only by the CG chain (CG11/CG12 for Prop 3.7; CG3-CG6 for G3).
* **Top risks (§10).** (1) frozen defect F1 (author), (2) B3 = Lemma 4.13 properties 1-4 and C3 = comparison/iso-invariance bookkeeping on infinite maps (planar, Fable candidates),
  (3) G3 = leftmost geodesic from an interior vertex (planar, depends on the repair), (4) the LL-T gating of all of §4, (5) the class-vs-walk measurability of the sides in Prop 3.7 / Lemma 4.12
  (reverse martingale is not in Mathlib: an `L²` Pythagoras proof is planned), (6) recovery `Ẑ = Φ̂(M̂)` (new, W1).

## 1. What exists, what is consumed (all read)

| item | where | status | used by |
|---|---|---|---|
| quadrant law as `IsQuadrantLaw`, existence/uniqueness, `W.U = renewalU`, Lemma 3.10 `Phat_forever_ge_frozen`, Lemma 3.12 `tsum_Phat_quadA_inter_quadB` | `Internal/Walk/*`, `Infrastructure/Walk/{Fluct,CondWalk}` | **sealed** (`exists_unique_quadrantLaw`) | G0, G2, G8 |
| regeneration `Phat_inter_Fnn`, `Phat_cyl_inter_shift`, K1-K3, `qHat_rstep_ge_le` (domination of `R̂`), K5 occupation | `CondWalk/{Regeneration,Facts,Drift}` | proved | G0, G2 |
| Prop 3.3 (`prop_3_3`), `lemma_3_8_forward`, `ae_L_nonneg`, `ae_infinite_AB`, `QInv`, `lengths_stageN`, `UL_stable` | `Internal/Quadrant/*` (744 lines) | **sealed** (`prop_3_3`); backward half and second statement of Lemma 3.8 **open** | G1 |
| Thm 2.5, Cor 2.6 (product formula), Lemma 2.18 (law of the image of the conditioned walk), Lemma 2.14 (mirror law), Prop 2.11 (3 parts) | `Internal/{KMSW,Mirror,LocalLimit}` | **sealed** | G5, G7, B4, LL-T |
| generic coordinate stopping times, strong Markov (`strongMarkov_inter`), iid blocks (`iIndepFun_block`, `identDistrib_block`, `flatten_block`) | `Infrastructure/Walk/{IIDShift,StrongMarkov}` | proved | G2, B1, B4, B5 |
| ladder process iid, `ladderLaw_eq` (`P[H₁=j]`), `renewalU`, harmonicity; persistence; oscillation `ae_oscZ` | `Infrastructure/Walk/Fluct/*` | proved | B4 (BL1) |
| Hewitt-Savage `iid_sequence_hs_zero_one`; `iIndepFun_of_indepFun_int_cuts`; `iIndepFun_int_of_two_sides`; `iIndepFun_of_head_indep_tail_of_shift`; `indepFun_increment_future_shifted`; `ae_infinite_of_geometric_count`; `CountableMarkovTrajectory`; `PermutationSplice`; `GeneralEndpointGeodesic` | DLQG1 (allowed set, `DLQG1Imports.lean`) | importable | G6, B9, B10 |
| finite leftmost geodesic, restriction, glue, `Lemma 2.19` | `Internal/CutGlue/*` (CG01, CG23 done; CG45, CG67 running) | in progress by another worker | G3, G5 |
| stage embedding `Emb`, `selTime_*`, interior locality, `VertexExh`, `ae_oscZ`, `ae_ballOfPlane_ne_none`, ball locality, mirror homeomorphism | `Internal/{Infinite,LocalLimit,Mirror}` | proved | B1-B3, C3 |
| Lemma 2.13 (IN1-IN6), Lemma 2.15 right (IN7), Lemma 2.15 left (IN8, needs LL-T) | planned in `maps-side-design.md` | **planned** | B1, B2, B6, B7 |
| LL-T1..T6, LL-D1..D3 (reflection transport, measurability) | `local-limit-design.md` §7 | **planned** | B2, B5b, B9, B11, W1, C3 |
| backward (reverse) martingale convergence | Mathlib has Levy *upward* only (`Integrable.tendsto_ae_condExp`, `Probability/Martingale/Convergence.lean:361`; no downward version found) | **absent** | G6 (planned `L²` Pythagoras proof, 500 lines) |
| BL1 (B-comb), BL2 (pieces, prefix law) | `fluctuation-design.md` Part IV | planned, not started (no `bcomb` in the tree) | B4 |

DLQG1 calibration (patterning only, never imported): Lemma 4.13/4.14 `PastMap*`, `SelectedCut*` (5.9k), `Lemma414*` (1.4k); Prop 4.7 `Thin*` (7.7k+); Prop 4.3 `TopologicalCutVertexFinal` (133 lines + `Renewal*`);
Lemma 5.2/5.3 `DirectedContain*` (765); Lemma 5.7 `BusemannCls*` (631); Thm 1.4 `Busemann*`, `KMSW/M0Cut*` (3.5k). The statements there are fixed to 3-step walks and `Fin 3` codes (CLAUDE.md); we copy
nothing but the *shape* of each argument.

## 2. Numeric checks (all run, exact counts)

Scripts in Appendix A (`sd_checks.py`, imports `tools/ref/{kmsw,geodesic,quadrant,walksim}.py` read-only) and B (`zhat_indep.py`). Run from `~/bipolar-busemann` with `python3 -I`.

| id | claim | command | outcome |
|---|---|---|---|
| **A** | frozen `LeftFacesHalf`/`RightFacesHalf` for a path from an **interior** vertex coincide; for boundary/source starts they are disjoint; frozen "q-most" is unique and equals the greedy leftmost/rightmost geodesic for boundary/source starts, not for interior ties | `sd_checks.py A 7` (also `A 5`, `A 8`) | maps ≤ 7 edges: interior (map,x,XDP) 2480: **L∩R ≠ ∅ in 2977/2977** geodesic cases; boundary 12 522: L∩R = ∅ in 17 684/17 684; source 5238: 10 901/10 901. Ties (≥ 2 geodesics): boundary 3742, frozen unique = greedy 3742 (left and right); source 2950, 2950; **interior 441, frozen non-unique 376**, unique = greedy 65. ≤ 8 edges: interior 19 218, ties 4177, **non-unique 3481** (left and right). ≤ 5 edges: interior ties 2, both non-unique. Minimal map: edges `(0→1),(0→2),(2→1),(2→1),(0→1)`, x = 2. |
| **A′** | repaired definition: seeds only from edges of `p` not on the barrier `B` = extreme directed path from `x` (rightmost for leftmost, resp.), adjacency not crossing `p ∪ B` | `sd_checks.py Ap 7`, `Ap 8` | unique and = greedy: boundary 3742/3742, source 2950/2950, **interior 441/441 (≤ 7), 4177/4177 (≤ 8)**, left and right. (First version without removing the barrier edges from the seeds failed on interior ties, 70/441: the seed rule is part of the repair.) |
| **B** | BG25 Lemma 4.6 / (4.10) at **arbitrary start x** (interior included) on the bead chain `M_{0,n_j-1} ⊂ M_{0,n_J-1}` of random quadrant windows (laws A, C, E, F; `P̂` sampled by the h-transform): every path `x→c_J` passes `c_j`; `XDP(x,c_J) = XDP(x,c_j)+XDP(c_j,c_J)`; leftmost/rightmost geodesic to `c_J` has the leftmost/rightmost geodesic to `c_j` as prefix | `sd_checks.py B 1500 70` (52 s) | 3189 windows with ≥ 3 cut vertices, **317 260 (x, j<J) pairs**: cut property 317 260; additivity 317 260 (LDP) and 317 260 (SDP); prefix consistency 317 260 for each of LDP/SDP × left/right. Mutation (compare leftmost to rightmost): 49 271/62 061 (LDP), 43 462/62 061 (SDP) pass, i.e. the check has power. |
| **C** | Lemma 4.8 `X(k)-X(k-1) = θ_k - θ_k^-` (smallest coalescence pair) and Thm 1.7(iii) on the right boundary `x_k`; the reflected statement (Prop 1.8) on the left boundary `y_k`; both XDP, both q | `sd_checks.py C 800 60` | right boundary: **22 597/22 597** per (XDP, q) for the identity and for (iii) (`≤ -1` LDP, `≥ -1` SDP); left boundary: **21 381/21 381** per (XDP, q). Mutation (`-(θ-θ^-)`): LDP 0/8053, SDP 469/8053. |
| **D** | stationarity/independence of `X(k)-X(k-1)`, k = 1..3 under the quadrant law (finite windows, cut vertices of the window; the last cut vertices are only finite-horizon cut vertices, so a bias O(N^{-1/2}) is expected) | `SD_TAIL=3 SD_MINJ=10 sd_checks.py D 25000 220 F SDP` etc. | law A SDP (1563 stable windows, N = 220): `P[incr = -1]` = 0.725, 0.728, 0.734; law F SDP (1813): 0.777, 0.794, 0.796; law F LDP: 0.731, 0.753, 0.741; chi² of (X1,X2), (X2,X3), (X1,X3) (df 16 for SDP): 17.1/29.7/11.8 (A), 8.6/21.8/13.6 (F). With the window end not excluded (N = 70, TAIL 0) the k = 1 vs k = 2 gap is 0.04 (3-6 s.e.) and shrinks with TAIL and N: **finite-window bias, no evidence against Thm 1.7(i)/(ii)**; (X2,X3) at p ≈ 0.02 in the law-A runs is the only borderline value; it is *not* repeated on law F. Treated as plausibility only. |
| **E** | walk-level `Ẑ` is **not** independent of the discarded excursions (so Prop 4.1's independence cannot come from strong Markov on `Ẑ`; the reflection route is necessary, as S4 says) | `zhat_indep.py B 1 80000` | law B, 51 769 windows: chi²(`L̂(3)` of `Ẑ`, exit size `x_1`) = 54.9 (df 9), chi²(first three `L`-steps, `x_1`) = 85.4 (df 39), chi²(hidden height `s_1`, `x_1`) = 55 760 (df 12, power control). Laws A, C, F: `x_1` is constant, the test is vacuous (0 df). |
| refs | Thm 1.7(iv) bead values; Lemma 3.8 | `quadrant.py bead_iv 5`; `quadrant.py lemma38 3000 14 2` | `{'ok': 25, 'a=b=1 gives X(1)=-1': 1, 'SDP: b>a gives X(1)>-1': 10, 'LDP: a>b gives X(1)<-1': 10}`; `{'pairs': 42000, 'cut vertices': 3540, 'second statement ok': 3540}` |

Not checked numerically: the infinite-volume statements (Prop 3.7 independence, Lemma 4.12), the `isSome`/ties probability in the infinite quadrant map (argued in §9), the identity
"increment = `rightLen G_k - leftLen G_k - [k ≥ 1]`" for the slice classes (§5.6, step B10.1; needs one more oracle), recovery `Ẑ = Φ̂(M̂)` (W1).

## 3. Architecture decisions

* **D1 (two worlds).** *ζ-world*: `μ` with `IsQuadrantLaw W 0 μ` on `ℕ → Step`; the quadrant map is `M_{0,∞}(ζ)` (no missing edges a.s., G0). *ξ-world*: `lawZ`, the half-plane map `M_{0,∞}(shiftSeq ξ 0)`
  with missing lower-left edges. Prop 3.7, Lemma 3.6, Lemma 3.14 live in the ζ-world (frozen statements), Lemmas 4.4-4.12 and Thms 1.6, 1.7, Prop 1.8 in the ξ-world.
* **D2 (the bridge `Ẑ`; replaces the class-level functionals of S4-Q2/route (i)).** Let `Zhat : (ℕ → Step) → (ℕ → Step)` be the concatenation (4.9) of the excursions `Z|[N_k^R, N_k^L-1]` (stopping times (4.7)).
  The packets prove, as part of Prop 4.1's law statement and Lemma 4.13:
  - **BR1** `(lawZ.map (Zhat ∘ (shiftSeq · 0))`  satisfies `IsQuadrantLaw W 0` (B-comb, B4); by uniqueness (sealed) it *is* `μ`.
  - **BR2** a.s. `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))` in `Option LocalMap` (Lemma 4.13 last statement, B3), with the edge dictionary `i ↦ j_i` (the `i`-th edge of `M(Ẑ)` is `λ_{j_i}`) kept as data.
  - **BR3** (from BR2 and LL-T4/II-1, rigidity of rooted connected maps) a rooted isomorphism of the quivers+rotations `M̂_{0,∞}(ξ) ≅ M_{0,∞}(Ẑ ξ)`; geodesic/side/slice predicates transport along it (II-4, C3).
  - **RC (recovery, new, W1)** a.s. `Zhat (shiftSeq ξ 0) = Φ̂ (hatMap (shiftSeq ξ 0))` for a measurable partial `Φ̂ : LocalMap ⇀ (ℕ → Step)` (forward rules R1+R3 of `local-limit-design.md` §4.2 on a *one-sided* stage `a = 0`, plus
    the finiteness event of the quadrant walk). Consequence used in B9/B11: every function of `Ẑ` (the sides `M̂^L, M̂^R`, the slices `G_k, H_k`) is a measurable function of the *map* `M̂`, hence independent of `M̂'` as soon as `M̂ ⟂ M̂'` (Prop 4.1 first statement).
  Why this is the cheap route: the paper's "M̂^L, M̂^R are functions of M̂" would otherwise need q-most geodesics, sides and slices defined on `LocalMap` and proved measurable (S4-Q2: the infinite geodesic is **not** ball-determined: it passes
  through all far cut vertices; measurability would need the stabilisation lemma and its a.e. domain). With D2 the only class-level object is `Φ̂`, whose measurability is the LOC-meas lemma of LL-T2.
  Experiment E shows that independence must be asserted for the *map* and not for the walk `Ẑ` relative to the discarded excursions (the exit size `x_1` depends on `Ẑ`); RC is consistent with that
  because the walk `Ẑ` forgets which `(1,-1)` steps were forced; the hidden junctions are exactly the information that `M̂'` carries and `M̂` does not.
* **D3 (finite-level definitions of the geodesic and of the sides).** All infinite objects are limits of finite bead-chain data: `c_1 < c_2 < …` the cut vertices (`T_m` times), `B_m = M̂(T_m)` the finite
  bipolar map (no missing edges, source `x_0`, sink `c_m`; G1). We use the *greedy* characterisation (leftmost good out-edge at every vertex) and prove once (G3) that it equals the face-colouring definition
  (`LeftFaces` of CG3 for finite maps, `SideEdgesHalf` for infinite ones, repaired as in §9). Everything else (prefix consistency, coalescence, `θ`-numbers, slices) is combinatorics on the greedy path.
* **D4 (sides of an infinite path in an infinite map).** `SideEdgesHalf ζ (range p) side` for a path `p` from a boundary vertex localises at cut vertices: if `p` passes the cut vertices `c_m` then the right-side faces between `c_m` and `c_{m+1}` are the right-side faces of
  the finite bead-chain segment (lemma `sides_localise`, G3). This is what turns every infinite statement into a finite one (D3).
* **D5 (independence toolkit).** Independence of a `ℤ`-indexed family is reduced to cut independence with the allowed DLQG1 lemma `iIndepFun_of_indepFun_int_cuts` (Lemma 4.7, Thm 1.7(i)); stationarity is a shift/measure-preserving argument
  with `indepFun_increment_future_shifted` (Prop 1.8(ii) and Thm 1.7(ii) in the form used by BG25); `iIndepFun_int_of_two_sides` handles `k ≥ 1` and `k ≤ 0` separately. Prop 3.7 itself is **not** derived from these: it is a limit argument
  (§4.2).
* **D6 (measurability).** `IndepFun`/`iIndepFun` on `Option LocalMap`, `Option MapWM` need measurable maps. Countable-valued finite objects (`G_k`, `H_k`, `M^L_s`, `M^R_s`, first bead) are measurable by the "finite function of a stopping index" pattern LL-D `D4`;
  `Option LocalMap`-valued ones by LL-D1..D3 (pattern EC: eventually constant finite approximations). New measurability needed beyond LL-D: `X`, `Y` of Thm 1.6/Prop 1.8 (B7: limit of finite differences eventually constant) and the sides `M^L, M^R` as limits of `M^L_s`
  (G6).
* **D7 (stationarity bookkeeping).** Everything in the ξ-world is stated for `shiftSeq ξ 0`; for the random times `τ_k` we use the coordinate stopping time API (`IsCoordStoppingTime`, `strongMarkov_inter`) on the one-sided sequence `shiftSeq ξ 0`
  and the law-preserving shift `measurePreserving_shiftN`; `θ_{τ_k}` produces a *one-sided* sequence, which is all that `hatMap`, `qGeod`, `sliceG` read (S4-P10).

## 4. Section 3 anchors

### 4.1 `lemma_3_6` (BG25 Lemma 4.6; paper: "verbatim, Prop 4.3 → Prop 3.3, Def 3.13 → Def 2.16")

Statement read: `∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p` (HalfPlane ζ = ℕ: every vertex id is eventually created). **Provable as frozen only for `x` on the external face; see §9 (F1) for interior `x`.**
The steps below prove the statement for the paper's Definition 3.5 (= frozen Definition with the barrier repair), and are verbatim the frozen statement when `x` is on the external face.

| step (graph node) | Lean-like statement | inputs | status |
|---|---|---|---|
| S36.1 (`def:3.1#L-to-infinity`, `#inf-R-minus-infty`, `#R-dominated`, `prop:3.7#tauR-finite`; S3-P3/P4) | a.s. `L̂ → ∞`; `inf R̂ = -∞`; every `τ_k^R < ∞`; weak running-minimum times infinitely many | Lemma 3.10 (sealed), `qHat_rstep_ge_le` (coupling `R̂ ≤ R'`), K5 occupation, Wald | N, **G0** |
| S36.2 (`def:3.1#no-missing-edges-source-sink`, `#lower-left-empty`, `#upper-right-empty`, `#left/right-boundary-infinite`, `#lambda0-right-boundary`) | a.s. `M(ζ)` has no missing edges, unique source, no sink; left and right boundary are infinite simple paths; `λ̂_0` first edge of the right boundary | S36.1, Lemma 2.7 (K0), `QInv`, `UL_stable` | N, **G0** |
| S36.3 (`lem:3.8#bwd-case1b`, `#bwd-disconnect`, `#second`; `def:3.2#separating`) | `CutVertex ζ (λ̂_n^-) ↔ n ≥ 1 ∧ A_n ∧ B_n` (backward half); then `M_{0,n-1}` is a finite bipolar map (no missing edges) whose vertices/edges are exactly those on directed paths from the source to `λ̂_n^-`, and removing `λ̂_n^-` disconnects | `lemma_3_8_forward` (sealed with Prop 3.3), Lemma 2.7(1),(4), K-chain (`kmap` planarity) | N, **G1** (1500; oracle `quadrant.py lemma38`: 3540/3540) |
| S36.4 (`bg25:lem4.6#Tm-cutvertices`) | `T_m < ∞` and `λ̂_{T_m}^-` is the `m`-th cut vertex; the `c_m` are distinct and strictly ordered along both boundaries | `prop_3_3` (sealed), S36.3 | P+A (**G1/G2**) |
| S36.5 (new lemma `cut_property`; checked: B, 317 260 pairs) | for `x ∈ V(B_j)`, every directed path (finite or infinite) from `x` passes through `c_j`; XDP is additive: `XDP(x,c_J) = XDP(x,c_j) + XDP(c_j,c_J)` (acyclic, locally finite) | S36.3 | N, **G1** |
| S36.6 (`def:2.16#unique-extreme` for a general start; `bg25:lem4.6#finite-geodesics`) | in the finite bipolar map `B_J` and for `x ∈ V(B_J)`: the set of XDP geodesics from `x` to the sink has a unique element `g^q_J(x)` weakly right (resp. left) of all others, and `g^q_J(x)` is the greedy path (leftmost good out-edge at each vertex) | CG6 `existsUnique_leftmostGeodesic` (source-sink case), CG3/CG4 restriction to the reach-submap `B_x` (descendants of `x`; a bipolar map with source `x`), `PlanarFaceCycleSpace` (allowed) | N, **G3** (2000; Fable candidate) |
| S36.7 (`bg25:lem4.6#consistency`; check B) | for `x ∈ V(B_j)`, `j < J`: `g^q_J(x)` visits `c_j` and its initial segment is `g^q_j(x)`; consequently `g^q_J(x)|_{≤ c_j} = g^q_j(x)` for all `J ≥ j` | S36.5, S36.6 (a more-left geodesic to `c_j` composed with the suffix would be a more-left geodesic to `c_J`) | N, **G3** |
| S36.8 (`bg25:lem4.6#glue`, `bg25:lem4.6#path-visits-cut`) | define `P^q(x)` by gluing `g^q_J(x)`, `J → ∞`; `IsInfGeodesic ζ x P^q(x)`: every subpath `p|[a,b]` is an XDP geodesic (sub-path of a geodesic of `B_J` for large `J`) | S36.5, S36.7, `IsInfGeodesic` is a `∀ a ≤ b`-statement | N, **G4** |
| S36.9 (D4, new `sides_localise`) | for `p = P^q(x)`: `SideEdgesHalf ζ (range p) (!left) ∩ E(B_J) = SideEdges(B_J-version)(p|_{B_J})` (the faces of `M` on the right of `p` between `c_m` and `c_{m+1}` are those of the bead chain; barrier version for interior `x`) | CG3 (`LeftFaces = colouring`), S36.3, `faceSideHalf` = eventual `faceIdOfDart` | N, **G3/G4** |
| S36.10 (leftmost property) | every `IsInfGeodesic ζ x p'` has `p' i ∈ SideEdgesHalf ζ (range p) (!left)` | S36.5 (any infinite geodesic from `x` is a concatenation of geodesic pieces through every `c_m`, `m ≥ m_0`), S36.6, S36.9 | N, **G4** |
| S36.11 (uniqueness `def:3.5#unique-if-exists`) | two q-most geodesics from `x` coincide as functions `ℕ → ℕ` | S36.6 (finite antisymmetry in each piece), S36.5 | N, **G4** |
| S36.12 (`lem:3.6#rightmost-case`) | same statement for `left = false` | **mirror** (`Internal/Mirror`, finite) for the bead pieces or repeat S36.6-S36.11 with `Bool` flipped (the greedy characterisation is symmetric) | N, **G4** |

Notes. (i) S36.6 is the only step that needs planar topology; it is CG-style (face colourings, `outer_cycle_restrict`), restricted to the *descendant submap* of `x`. That submap is a restriction of `B_J` by the two extreme paths from `x`;
CG4's restriction objects are stated for source-to-sink paths, so the reach-submap lemma `reach_bipolar` (new, in G3) extends a source-to-sink path by the leftmost path from the source to `x`. (ii) The quantifier "for every `x`" is a countable a.s. quantifier (`HalfPlane ζ = ℕ`).
(iii) Check A shows the greedy characterisation equals the repaired side definition for *all* tested starts, so G3 is stated once, in the repaired form; for the frozen form it holds exactly when `x` is on the external face.

### 4.2 `prop_3_7` (BG25 §4.3 = Lemma 4.9, 4.13, 4.14, 4.15, Prop 4.7; five stated changes)

Frozen statement: `(∀ᵐ ζ, (qSideMap left xdp true ζ 0).isSome ∧ (… false …).isSome) ∧ IndepFun (qSideMap … true · 0) (qSideMap … false · 0) μ`; `x_0` = source (on the external face), so no defect.
Paper changes and where they land: (1) Lemma 4.9 unchanged, `τ_k^R` finite by S3-P4 → S36.1 (G0). (2) Lemma 4.13 Boltzmann law → Def 2.17: lemma_2_18 (sealed) in S37.4. (3) [BG25 Lemma 3.11] → Lemma 2.18: same. (4) [BG25 Lemma 3.15] → Lemma 2.19 leftmost (rightmost for `q = R`): S37.5.
(5) [BG25 (4.2)] → (3.5): S37.7.

| step (graph node) | Lean-like statement | inputs | status |
|---|---|---|---|
| S37.1 (`bg25:eq4.7`, `eq4.8`, `prop:3.7#tauR-finite`) | `τ_k^R := inf{n : R̂(n) = -k}` a.s. finite, a coordinate-type random time of `ζ`; `m_k := max{m : T_m ≤ τ_k^R}` a.s. finite and `m_k → ∞` (`bg25:eq4.8#mk-to-infinity`) | S36.1, S36.4 | N, **G0/G2** |
| S37.2 (`bg25:lem4.9`, `#char`, `#regeneration`, `eq:3.9`; S3-P9) | `{T_m = n} = (event of F_n, depending on Ẑ|[0,n] only) ∩ B_n`; conditionally on `Ẑ|[0,n]` and `B_n` the future is `P̂_{(0,0)}` shifted (Lemma 3.10 with general `s`, sealed) ⇒ the segments `Z_j = (Ẑ(·+T_{j-1}) - Ẑ(T_{j-1}))|[0,T_j - T_{j-1}]` are i.i.d. (`bg25:eq4.11`) and `Ẑ(T_m)`, `XDP` are additive over them (`eq4.12`, `eq4.10`) | `Phat_inter_Fnn`, `Phat_forever_ge_frozen`, `iIndepFun_block`, DLQG1 `CountableRegenerationAssembly` (allowed) | N, **G2** |
| S37.3 (`bg25:eq4.9`) | `F_k := σ(Ẑ(·+T_{m_k})|[0,∞), XDP_{M̂}(λ̂_0^-, λ̂_{T_{m_k}}^-))` (a σ-algebra on `ℕ → Step`); `F_K ⊂ F_k` for `K > k` (`lem4.15#monotone`: `T_{m_K} - T_{m_k}` and the source of the map built from `Ẑ'` are functions of `Ẑ'`, because `T_{m_k}` is a running-minimum time) | S37.1, S37.2, S36.5 (additivity), `lem:3.8` | N, **G5** |
| S37.4 (`bg25:lem4.13`, `#walk-law`, `#boltzmann`, `#El-r`) | conditionally on the future (`Ẑ(·+T_{m_k})`) and on `Ẑ(T_{m_k}) = (l,-r)`, `Ẑ|[0,T_{m_k}]` is the free walk conditioned on `E(r)` and `L(τ_r) = l` (past/future conditional independence by the Markov property at `τ_r^R`), and `M̂(T_{m_k}) = KMSW(Ẑ|[0,T_{m_k}-1])` is the Boltzmann Ω-map with boundary lengths `(l,r)` | Lemma 2.18 (**sealed**), `Cor 2.6`, S37.2, `iterTime` | N, **G5** |
| S37.5 (`bg25:lem4.14`, `#apply-lem2.19`, `#geodesic-in-submap`) | conditionally on `F_k`, the two sides `(L, R)` of `M̂(T_{m_k})` cut along its leftmost XDP geodesic are independent (Lemma 2.19 leftmost, class level `M^L_{l,h} × M^R_{h,r}`); and the restriction of `P̂` to `M̂(T_{m_k})` is that leftmost geodesic (S36.7) | `lemma_2_19_leftmost/rightmost` (CG11/CG12), S36.7, S37.4 | N, **G5** |
| S37.6 (`bg25:prop4.7#Ms-def`, `#on-Ek-determined`, `bg25:eq4.13#Ek`) | `M^L_s, M^R_s` := vertices of the side that reach the `s`-th vertex of `P̂` by a directed path inside the side (finite; classes in `MapWM`); `E_k(s) := {min(L̂(T_{m_k}), -R̂(T_{m_k})) ≥ s+1}`; on `E_k(s)`, `M^{L}_s ⊂ M^L(T_{m_k})` is *determined* by the finite sides of `M̂(T_{m_k})` (a path to a vertex before the cut vertex cannot pass through it; acyclic) | S36.5, D4, `qSideMap` def | N, **G5** |
| S37.7 (`bg25:eq4.14`, `#martingale-limit`, `#P-Ek-to-1`, `bg25:lem4.15#hewitt-savage`, `#tail-invariance`, `eq4.12`) | `∩_k F_k` is trivial (events of the intersection are invariant under finite permutations of the i.i.d. segments `Z_j`; Hewitt-Savage); `P[E_k(s)] → 1`; with `A = {M^L_s = a}`, `B = {M^R_s = b}`: `P(A ∩ B ∩ E_k) = E[E[1_A|F_k] E[1_B|F_k] 1_{E_k}]`, and `E[1_A|F_k] → P(A)` in `L²` (**reverse martingale in `L²` via the Pythagoras argument, infrastructure RM**) ⇒ `P(A ∩ B) = P(A) P(B)` | `iid_sequence_hs_zero_one` (allowed), RM (new, 500 lines), S37.3-S37.6 | N, **G6** |
| S37.8 (`bg25:prop4.7#s-to-infinity`, `prop:3.7#sides-defined`) | a.s. `qSideMap … ≠ none` (ball limit exists, sides are locally finite rooted maps, no missing edges); `σ(M^L) = σ(M^L_s : s)` mod null (each ball of `M^L` is determined by `M^L_s` for large `s`, conversely `M^L_s` is a measurable function of `M^L`); hence `IndepFun` on `Option LocalMap` | S37.6, S37.7, LL-D1/D3 (EC pattern), `Option LocalMap` σ-algebra of the frozen carriers | N, **G6** |
| S37.9 (`prop:3.7#rightmost-case`) | `left = false`: same with `lemma_2_19_rightmost` and mirror | CG12 | N, **G6** |

Notes. (a) The audit's S3-P11 (independence of the pair `(M^L,M^R)`, not of `(M̂,P̂)`) is the shape of S37.8. (b) `IsQuadrantLaw`-based `μ` is any measure with that property; G5/G6 never use `μ` through a coupling.
(c) The a.s. quantifier "for each `k`, `s`" is countable; the filtration `F_k` is a decreasing sequence, so no time-uniformity is needed. (d) Where BG25 says "by the backward martingale convergence theorem" we use `L²` convergence of `E[·|F_k]` for bounded `1_A`; the Pythagoras proof is ≈ 500 lines.

### 4.3 `lemma_3_14` (first bead; paper L1932-2025; S3-P10, Q4)

Frozen: `μ{firstBead ζ = some ⟦M⟧} = ν(east)^{n - #F} · ∏_{(a,b)} ν(face (b-1) (a-1))^{f_{a,b}(M)}` for every bead `M : Rep n ℓ r`. The exponent bookkeeping matches (3.14): `#E - #F` east steps (the closing `(1,-1)` included), one `ν(1-b,a-1)` per face of type `(a,b)`; single edge `ν_1`, digon `ν(0,0)ν_1`.

| step (graph node) | statement | inputs | status |
|---|---|---|---|
| S314.1 (`lem:3.14#T-def`) | `T := min{n ≥ 1: λ̂_n^- cut vertex ≠ earlier}`; a.s. finite; `firstBead ζ = KMSW(ζ|[0,T-1])` as a class in `MAll` (the `ofRel`/`KSubDM` identification of the frozen `firstBead` with a stage map; the chosen indices `(i,j) = firstCutIdx`) | S36.3, S36.4, frozen `firstBead`, `MAll.ofRel` | N, **G7** |
| S314.2 (`lem:3.14#D-from-T`, `#events-imply-D`, `#D-implies-events`; S3-P10(i)) | `{firstBead = d} = {KMSW(ζ|[0,T-1]) = d} ∩ {step_T = (1,-1)} ∩ {L̂(j) ≥ L̂(T), j ≥ T}`, with the minimality of `T` equivalent to `A_n ∩ B_n` failing for all `n < T` (bead criterion; `quadrant.py bead`: 76 093/76 093) | S36.3, `lemma_2_7`, Lemma 3.8 both halves | N, **G7** |
| S314.3 (`lem:3.14#T-edge-count`) | `T = #E(d)` on the event | Lemma 2.7(1) | N, **G7** |
| S314.4 (`eq:3.12`, `eq:3.13`; typo T1 of S3: the event is `L̂^{(j)} ≥ L̂^{(0)}`) | `P̂[D=d] = P̂[E ∩ step ∩ {L̂ ≥ L̂(T) after T}] = P̂[E ∩ step] · P̂_{Ẑ(T)}[L̂ ≥ L̂(T) forever] = P̂[E ∩ step] / U(L̂(T))` (Markov at the deterministic-length event, Lemma 3.10 with `s = 0`), and `P̂[E ∩ step] = P[E ∩ step ∩ {L ≥ 0 on [0,T]}] · U(L(T))/U(0)` by (3.4) with `U(0)=1`; the two `U`-factors cancel: `P̂[D=d] = P[E ∩ step]` | `Phat_cyl`, `Phat_forever_ge_frozen`, `lintegral_Phat_level` (CondWalk, proved) | N, **G8** |
| S314.5 (`eq:3.14`, `thm:2.5#dictionary`/`#injective`) | `P[E ∩ step] = Σ_{walks w giving d} ν(w) = ν(1,-1)^{#E - #F} ∏_F ν(1-r_F, l_F - 1)`; exactly one walk gives `d` (Thm 2.5 injectivity, sealed); face type `(a,b) ↔ ν(1-b, a-1)` (S1 dictionary) | Thm 2.5, Cor 2.6 (sealed) | N, **G8** |

Non-vacuity packages: (3.4) sum of prefix masses is 1 (HT), and the renewal check `quadrant.py renewal` (1e-14) is an oracle for G8's final identity. `Σ_d P̂[D=d] = 1` follows from Prop 3.3 (not needed by the anchor).

## 5. Section 4 anchors

Conventions: `Zh := Zhat (shiftSeq ξ 0)`; `M̂(ξ) := hatMap (shiftSeq ξ 0)`, `M̂'(ξ) := hatMap' (…)`; `τ_k` of (4.2); "A" = planned elsewhere (name), "N" = new in the packet named, "P" = proved.

### 5.1 Set-up lemmas (graph: `lem:4.3`, `lem:4.2`, `def:4.1#*`, `eq:4.2#tau-exists`; not anchors, consumed by everything)

| step | statement | inputs | status |
|---|---|---|---|
| S41.1 (`lem:4.3#finite`, `#right-induction`, `#left-induction`, `#left-case-2b`; S4-P2) | a.s. `τ_{-k} = T_k` (ladder epochs), `τ_k = inf{n ≥ 0 : R(n) = -k}`, `λ_{τ_k} = β_0^R(k)` for `k ≥ 0`; `x_{-k-1}` is the *west end* `chain[0]` that receives `λ_{T_{k+1}}` (skipped lower-left vertices have no out-edge, `xWest` via `Nat.count`); all `τ_k` are coordinate stopping times of `shiftSeq ξ 0` | Lemma 2.13 boundaries (IN4), Lemma 2.7, `ae_oscZ`, `IsCoordStoppingTime` | N, **B1**; oracle `quadrant.py lemma43` (S4: 38 494 checks) |
| S41.2 (`def:4.1#beta-in-Mn`, `#simple-boundary`, `#flags-and-boundaries`) | `β_n` is the leftmost directed path of `M_{n,∞}` and lies in it; `β_n^L ∪ β_n` simple; `M̂(ξ)` has no missing edges; flags of `β_n^L` and `β_n` in `M̂'` (AUTO-13) | Lemma 2.13 submap (IN6), `prop_2_11_limit_properties` (sealed), Lemma 2.15 left (IN8) for `β_m^L` vs `β_n^L` | N, **B2** |
| S41.3 (`lem:4.2`, `#vertex-is-tail`, `#left-boundary-segment`, `#meets-beta`, `#concatenate`, `#second-claim`, `#edge-level`; S4-P1) | vertices (and edges) of `M̂_{n,∞}` are reachable from `λ_n^-` inside `M̂_{n,∞}`; no directed path of `M_{-∞,∞}` from `λ_n^-` to a vertex of `M̂'_{n,∞} \ β_n`; edge-level form `E(M̂_{n,∞}) = {λ_j : j ≥ n, λ_j^- reachable from λ_n^-}` | S41.2, Lemma 2.15 left (merging of `β_m^L`, `β_n^L`) | N, **B2** |
| S41.4 (`bg25:lem5.2#paths-k-ge-1`, `#paths-k-le-neg1`, `#reachable-hat`, `#law-Mtau`, `#law-hat`; BG25 Lemma 5.2, changes (1),(2)) | for all `k ∈ ℤ`: every directed path of `M_{0,∞}` from `x_k` lies in `M̂_{τ_k,∞}`; `M_{τ_k,∞} =d M_{0,∞}`; `M̂_{τ_k,∞}` has the quadrant law; containment for `k ≥ 1` via "`β^L_{τ_k}` is leftmost to `x_k`, no incoming edges", for `k ≤ -1` via "no edge of `M_{0,τ_k-1}` touches `x_k`" | S41.1-S41.3, S51.4 below (law), strong Markov at `τ_k` | N, **B6** (law part **B5a**) |

### 5.2 `prop_4_1`

Frozen: four conjuncts: (a) `IndepFun (hatMap ∘ shiftSeq · n) (hatMap' ∘ …) lawZ`; (b) a.s. `hatMap' … isSome`; (c) a.s. `∃ x, hatMap … = some x`; (d) ball-class law equality with every `μ` satisfying `IsQuadrantLaw W 0`.

| step (graph node) | statement | inputs | status |
|---|---|---|---|
| S51.1 (`prop:4.1#stationarity-reduction`, `#IS-3prime-shift`; S4-P10) | `hatMap(shiftSeq ξ n)`, `hatMap'(…)` are the same measurable partial functionals `Φ_1,Φ_2` of the one-sided sequence `shiftSeq ξ n`; `shiftSeq` is law-preserving (`measurePreserving_shiftN` + two-sided `ξ ↦ ξ(·+n)` for `lawZ`) ⇒ it suffices to prove (a)-(d) for `n = 0` | `IIDShift`, LL-D1/D2 (measurability of `hatMap`, `hatMap'`) | A (LL-D2), N (**B5a**) |
| S51.2 (`prop:4.1#independence-statement`, `#independence-at-tau1`, `#reflect-independence`, `#IS-1`, `#IS-2`, `#IS-3-*`, `#halves-independent`) | `(M̂_{τ_1,∞}, λ_{τ_1})` ⟂ `M̂'_{τ_1,∞}` via the reflection coupling `Ψ`, Lemma 2.14 (sealed), GEO | **LL-T3 (COUP), LL-T4 (II-1..II-4), LL-T5 (GEO), LL-T6a** | A (LL-T chain; **not redesigned**) |
| S51.3 (`prop:4.1#independence-from-tau1-to-0`; S4-P10) | `(M̂_{0,∞}, λ_0) ⟂ M̂'_{0,∞}`: `τ_1` is an a.s. finite coordinate stopping time (S41.1); the pair at `τ_1` is the same functional of `θ_{τ_1}ξ`, whose law is that of `shiftSeq ξ 0` (`strongMarkov_inter`/`identDistrib_block`); so the law of the pair at `0` equals the law at `τ_1`, whence independence | S41.1, S51.1, S51.2, `Infrastructure/Walk/StrongMarkov` | N, **B5b** (with LL-T6a, 1000 lines in the LL plan) |
| S51.4 (`lem:4.13#built-from-Zhat`, `#induction`, `#P1-step`, `#P2-step`, `#P3-step`, `#P4-step`, `#P3-no-crossing`, `#first-statement`, `#partition-of-times`, `#second-statement`, `eq:4.7..4.12`; S4-P3: Property 2 needs the correct reason, "every edge of the path is the leftmost out-edge of its tail because the face `F_k` lies immediately to its left") | a.s. all `N_k^L, N_k^R` finite (zero mean, non-degenerate: `ae_oscZ` for `L` and for `-R`); Properties 1-4 hold for all `k` by joint induction on stage maps: edges `λ_j`, `N_k^R ≤ j ≤ N_k^L-1`, lie weakly right of `β_0^L ∪ β_0`; the UL boundary of `M_{N_k^R,N_k^L-1}` is part of `β_0`; edges `N_k^L ≤ j ≤ N_{k+1}^R-1` lie weakly left; `ξ_{N_{k+1}^R} = (1,-1)`; hence `S_1 ∪ S_2 = E(M_{0,∞})`, `E(M̂) = S_1`-edges and `M̂_{0,∞} = KMSW(Ẑ)` with edge dictionary `i ↦ j_i` as rotation systems (BR2). (4.7) must be taken literally, with `≤` and `R(N_k^L-1) - 1`: S4 negative controls 4427/1371 mismatches otherwise | S41.1, S41.2, Lemma 2.7, Lemma 2.13 (IN4/IN6), `Emb`/`selTime_*`, `ae_oscZ`; oracle `quadrant.py lemma413` (149 385 edge identifications, 0 mismatches) | N, **B3** (2800; Fable candidate) |
| S51.5 (`prop:4.1#law-pieces-iid`, `#bcomb-weights`, `#bcomb-ladder-law`, `#bcomb-identity`, `#law-route-bcomb`, `#law-R-coordinate`, `#law-reduction`, `#law-statement`; AUTO-10) | BL1: for a skip-free-up path `l` of length `n`, `Σ_{S admissible} ∏ h(f_i - f_{i-1}) = U(l_n)` with `h(j) = P[a ≤ -j]/ν_1` (exact ladder law, `ladderLaw_eq`); BL2: by strong Markov at `N_k^R` the pieces are i.i.d.; a piece started at floor `v` leaves from `w` with probability `ν_1 h(w-v+1)`; the forced step is `(1,-1)` with weight `ν_1 h`; `P[Ẑ|[0,n] = p] = ν(p) U(l_n)` (first coordinate; the `R`-coordinate: `N_k^L` is a stopping time of `L` alone, so `R`-steps of an excursion have law `ν_{R|L}`, and the forced step has `ν_{R|L}(-1|+1) = 1`); **BR1** `(lawZ.map Zh)` satisfies `IsQuadrantLaw W 0` (S4-P7: the floor after a replaced jump is the position after the replacement) | `ladderLaw_eq`, `renewalU`, `sum_stepLaw_mul_renewalU` (harmonicity), `strongMarkov_inter`, `iIndepFun_block`, S51.4 | N, **B4** (BL1 500 + BL2 900 + assembly 600); oracle `quadrant.py lhat` (4.3e-19), `duality` |
| S51.6 (conjuncts (c),(d); `lem:5.2#law-hat`) | from BR1, BR2: `hatMap(shiftSeq ξ 0) = ballOfHalf (Zh)` and `Zh_* lawZ = μ` give (c) and (d) (balls are class functions; `exists_unique_quadrantLaw` identifies the pushforward with any `μ` of the hypothesis); (b) `hatMap'` a.s. `isSome`: `β_0` simple and `M̂'` locally finite (finite degrees on `Osc ∩ VertexExh`) | S51.4, S51.5, LL-D2 | N, **B4/B5a** |

### 5.3 `thm_1_6` (BG25 Thm 1.4 pattern; BG25 Lemmas 5.2, 5.3; paper changes (1)-(4))

| step (graph node) | statement | inputs | status |
|---|---|---|---|
| S16.1 (`bg25:lem5.3#common-right-boundary`, `#cut-vertices-on-common-path`; change (3): Prop 4.3 → Prop 3.3) | for `-K ≤ l ≤ K`: the right boundaries of `M̂_{τ_l,∞}` agree up to finitely many edges; infinitely many cut vertices of `M̂_{τ_{-K},∞}` lie on the common right boundary path; ordered sequence `{v_m}` | S41.4, Prop 3.3 transported to `M̂_{τ_l,∞}` through BR2/BR3 (iso-invariance of `CutVertex`), Lemma 2.13 | N, **B6** |
| S16.2 (`#cut-in-all-l`, `#finite-complement`) | each `v_m` is a cut vertex of every `M̂_{τ_l,∞}` (`β_{τ_l}` cannot cross `β_{τ_k}`); for each `m` only finitely many vertices of `M̂_{τ_l,∞}` are not disconnected from `x_l` by `v_m` (finite bead chain, G1) | S16.1, G1, S36.5 | N, **B6** |
| S16.3 (`thm:1.6#choose-z`, `#finite-distances`, `#define-X`, `#property`; change (4): (1.2) → (1.12)) | `z = z(K) := v_m` for `m` large; `X_K(k) := XDP(x_k,z) - XDP(x_0,z)` finite (reachability in a locally finite acyclic map); every admissible `w` has, for `j` large, all paths `x_l → w_j` through `v_m` (`w_j` is eventually outside the finite exceptional set), so `XDP(x_{k'},w_j) - XDP(x_k,w_j) = XDP(x_{k'},z) - XDP(x_k,z)` by additivity (S36.5) | S16.2, S36.5 | N, **B7** |
| S16.4 (`thm:1.6#uniqueness`, `#all-K`; S3/"source gap") | at most one `U` with `U(0)=0` satisfying `IsBusemann` (needs one admissible `w`, S16.5); `X_K` and `X_{K'}` agree on `[-K,K]`; `X(k) := X_K(k)` for any `K ≥ |k|` | S16.3, S16.5 | N, **B7** |
| S16.5 (`thm:1.6#common-sequence`, SOURCE_GAP) | **there is an admissible sequence for `K = ℤ`**: take `w_j :=` the `j`-th vertex of the right boundary `{λ_0} ∪ β_0^R` (`j ≥ 1`): injective; for `k ≥ 1` `x_k` lies on it; for `k ≤ 0` the rightmost path from `x_k` merges with `β_0^R` (Lemma 2.15 right, IN7: `merge`); alternative: the cut vertices of a fixed `M̂_{τ_{-K_j},∞}` with `K_j → ∞`. The same device gives admissible sequences for `{y_k}`, `{z_k}` (the leftmost path `β_0^V` and the right boundary meet at every cut vertex of `M̂`) | IN7 (`lemma_2_15_right`), Prop 3.3 | N, **B7** |
| S16.6 (anchor conjunct 1: `BusemannExistsAlong xdp univ 0 (shiftSeq ξ 0) (xk …)`) | `xk (shiftSeq ξ 0) k = some _` for all `k ∈ ℤ` (a.s.: every `x_k` exists, `Nat.count` pins the index; Lemma 4.3 gives the `τ_k`) and `IsBusemann` holds for `u = x_·` and `U = X` | S41.1, S16.3-S16.5 | N, **B7** |
| S16.7 (anchor conjunct 2: measurable version) | `X : (ℤ → Step) → ℤ → ℤ` measurable: `X ξ k` is the eventual value of `XDP(x_k, c_m) - XDP(x_0, c_m)` as `m → ∞`, a limit of measurable `ℤ`-valued functions that is eventually constant on the a.s. event; define `X` by `limsup` (junk outside the event) | LL-D3 pattern EC, S16.4 | N, **B7** (+500) |

Notes. (a) `IsBusemann` quantifies over *every* admissible `w`; S16.3 is stated for all of them at once on the a.s. event of S16.1-S16.2 (the event does not depend on `w`). (b) Thm 1.6 needs only the **law** statement of Prop 4.1 (S51.4-S51.6, B3-B5a), not the independence
(B5b); it is gated by LL-T3 only through S41.3 (merging of `β_m^L`). (c) Check B (317 260 pairs) is the finite oracle for S36.5/S16.3.

### 5.4 Lemmas 4.4, 4.5, 4.7, 4.8 (BG25 Lemmas 5.4-5.7) and `lemma_4_7`

| step (graph node) | statement | inputs | status |
|---|---|---|---|
| S44.1 (`lem:4.4#unique-in-hat`, `#unique-in-M0inf`; S4-P8(ii)) | a.s. for all `k ∈ ℤ`: unique q-most XDP geodesic `P^q_{x_k}` in `M_{0,∞}`; it is the q-most geodesic of the quadrant map `M̂_{τ_k,∞}` (Lemma 3.6 at the *source* of the quadrant map, via BR3); comparison: all geodesics from `x_k` lie in `M̂_{τ_k,∞}` (S41.4) and the frozen sides in `M_{0,∞}` and in `M̂_{τ_k,∞}` agree (`x_k` is on the external face of both; region comparison, C3) | G4, S41.4, C3, BR3 | N, **B8/C3** |
| S44.2 (`lem:4.4#visit-cut-vertices`, `#suffix-property`; S4-P9) | `P^q_{x_k}` visits every `v_m`; **suffix property**: a suffix of the q-most geodesic from `x` is the q-most geodesic from any vertex on it; hence two q-most geodesics coincide after the first common vertex; coalescence `θ_k, θ_{k'}` | S16.2, S36.7 | N, **B8** |
| S44.3 (`eq:4.4#smallest-numbers`, `def:thetaX`; S4-P9(iii)) | the valid pairs `{(a_0+s, b_0+s) : s ≥ 0}` (distinct vertices on a path in an acyclic map), so a componentwise-minimal pair exists: `coalescence?` is `some`; it is `(θ_k^-, θ_k)` = number of edges to the first common vertex | S44.2 | N, **B8** |
| S44.4 (`lem:4.8`; `bg25` Lemma 5.7; check C: 22 597 + 21 381) | `X(k) - X(k-1) = θ_k - θ_k^-` for all `k ∈ ℤ`: pick `w_j = P^q_{x_0}(j)`, `j` large, which lies on `P^q_{x_k}` and `P^q_{x_{k-1}}`; `XDP(x_k,w_j) = θ_k + (j - θ_0)`; additivity along the geodesic; any admissible-sequence representative gives the same difference (S16.3) | S16.3, S44.2, S44.3, S36.5, `IsInfGeodesic` (subpath geodesic) | N, **B8** |
| S44.5 (`lem:4.5#four-tuple`, `#triple-independence`, `#pair-independence`, `#past-future-independence`, `#case-k-ge-0`, `#case-k-le-0`; `prop:3.7`) | for every `k ∈ ℤ`, the sides `M̊^{L,q}_{x_k}`, `M̊^{R,q}_{x_k}` of `P^q_{x_k}` in `M_{0,∞}` are independent; `k ≥ 0`: `M̊^R = M̂^R_{τ_k}`, `M̊^L` = glue of `M_{0,τ_k-1}`, `M̂^L_{τ_k}`, `M̂'_{τ_k}`; `k ≤ 0`: `M̊^L` = glue of `M̂'_{τ_k}` and `M̂^L_{τ_k}`, `M̊^R` = `M_{0,τ_k}` ∪ `M̂^R_{τ_k}`. **Independence skeleton (no gluing map needed):** the four σ-algebras `σ(ξ|[0,τ_k])`, `σ(M̂^L)`, `σ(M̂^R)`, `σ(M̂')` are mutually independent: past ⟂ future (strong Markov, `strongMarkov_inter`), `M̂ ⟂ M̂'` (S51.2/S51.3 at `τ_k`), `M̂^L ⟂ M̂^R` (Prop 3.7 applied to `Zh` through BR1) and the pair `(M̂^L, M̂^R)` is a function of `M̂` (**RC**, W1); then `{G_j}_{j≤k}` is a function of the first, second and fourth, `{G_j}_{j>k}` of the third | G6, B5b, W1, S41.4, LL-T6a | N, **B9** |
| S44.6 (`lem:4.7#determined-by-sides`; S4-P8) | a.s. `{G^q_j}_{j ≤ k}` is determined by `M̊^L_{x_k}` and `{G^q_j}_{j > k}` by `M̊^R_{x_k}`: (i) `P^q_{x_j}` is weakly left (`j ≤ k`) resp. right of `P^q_{x_k}` (non-crossing + suffix property); (ii) distances and q-most geodesics computed inside the side equal those in `M_{0,∞}` (a detour through the other side cannot be longer, resp. shorter, than the geodesic segment it replaces); (iii) the slice `G_j` is the finite union of faces between `P_{x_{j-1}}[1,θ^-]` and `P_{x_j}[1,θ]` | S44.2, S44.3, C3 | N, **B9/C3** |
| S44.7 (`lem:4.7#independence`) | cut independence `{G_j}_{j≤k} ⟂ {G_j}_{j≥k+1}` for every `k`, hence `iIndepFun (fun k => sliceG …) lawZ` (`iIndepFun_of_indepFun_int_cuts`, DLQG1 allowed) | S44.5, S44.6, measurability (LL-D3, countable-valued finite classes) | N, **B9** |
| S44.8 (`lem:4.7#stationarity`) | `G_k`, `k ≥ 1`, all have the law of `G_1`; `G_k`, `k ≤ 0`, the law of `G_0`: `G_k` is determined by `M̊^L_{x_k}` and `M̊^R_{x_{k-1}}`, and for `k ≥ 1` this pair is the same functional of `M̂^R_{τ_{k-1}}`/`M̂^L_{τ_k}` independently of `k` (previous boundary vertex *with an outgoing edge*, S4 table 5.6); equality of laws via S41.4 (`M̂_{τ_k,∞} =d` quadrant) and the Zh coupling | S44.5, S41.4, BR1, BR2 | N, **B9** |
| S44.9 (anchor conjunct 1: `sliceG isSome` a.s.) | `qGeod … k` exists (S44.1), `coalescence? = some` (S44.3), `sliceMap` is determined (`MapWM.ofRel` class exists: finite union of faces; class lemma from the CG iso-invariance packet CG0) | S44.1-S44.3, CG0 | N, **B8/B9** |

### 5.5 `thm_1_7_i` … `thm_1_7_iv` (BG25 §5.3; hypotheses `hX`, `hB` of the anchor)

| step | statement | inputs | status |
|---|---|---|---|
| S17.0 (uniqueness of `X`) | any measurable `X'` with `hB` is a.s. equal to the `X` of Thm 1.6 (S16.4: at most one `U` with `U(0)=0`; needs one admissible `w`, S16.5); so all four items hold for every such `X'` | S16.4, S16.5 | N, **B10** |
| S17.1 (`thm:1.7#increment-function-of-slice`) | `X(k)-X(k-1) = F_k(G^L_k)` with `F_k : MapWM → ℤ` measurable: `θ_k - θ_k^- = rightLen - leftLen - [k ≥ 1]` of the slice class (for `k ≥ 1` the external face of `G_k` also contains the boundary edge `x_{k-1}→x_k` on its right; for `k ≤ 0` the lower-left boundary edges are missing and not counted). **Needs one more finite oracle** to pin the constant (not run; flagged) | S44.4, frozen `leftLen/rightLen` (present edges only) | N, **B10** |
| S17.2 (i) | `iIndepFun (fun k ξ => X ξ k - X ξ (k-1))` from Lemma 4.7 (`q = L`) | S44.7, S17.1 | **B10** |
| S17.3 (ii) | `IdentDistrib` for `k ≥ 1` and for `k ≤ 0` from S44.8 | S44.8, S17.1 | **B10** |
| S17.4 (iii; `thm:1.7.iii#edge`) | for `k ≥ 1` the edge `x_{k-1} → x_k` is an edge of `M_{0,∞}` (`β_0^R(k-1)` and `λ_0`, S41.1); LDP: `LDP(x_{k-1},w) ≥ 1 + LDP(x_k,w)`; SDP: `SDP(x_{k-1},w) ≤ 1 + SDP(x_k,w)`; check C: 22 597/22 597 | S41.1, S16.3 | N, **B10** |
| S17.5 (iv; `thm:1.7.iv#X1-single-edge`, `#bead-positive`, `#weights-witness`, `#X1-bead-values`; paper L2545-2570) | the support of `X(1)` is not a singleton: (1) on `{firstBead = single edge}` every directed path from `x_0` starts with `λ_0` (Lemma 4.2 edge-level), so `X(1) = -1`, and `P̂[…] = ν_1 > 0` (Lemma 3.14, with Prop 4.1 transferring the event from the quadrant map to `M̂`); (2) (1.3)+(1.4) give weights `ω_{a_1,b_1}, ω_{a_2,b_2} > 0` with `a_1 > b_1 ≥ 1` and `b_2 > a_2 ≥ 1` (`Σ(a-b)ω = 0` from the two sums in (1.4), plus (1.3)), whence beads `d_i` (a single face of type `(a_i,b_i)`, `#E = a_i + b_i`) of positive first-bead probability; on `{D = d_1}`: LDP `X(1) = b_1 - 1 - max(a_1,b_1) < -1`; on `{D = d_2}`: SDP `X(1) = b_2 - 1 - min(a_2,b_2) > -1`; LDP needs `d_1`, SDP `d_2`, so `X(1)` takes `-1` and a second value. Oracle `quadrant.py bead_iv 5`: 25 ok, 10 + 10 sign checks | `lemma_3_14` (G8), S41.3/S41.4, Prop 4.1 (d), S16.3 | N, **B10** |

### 5.6 Argument 4.9 and `prop_1_8_*` (reflection; LL-T6b is the transport packet, **not redesigned**)

Skeleton (`arg:4.9#*`, S4-P5/P6, S4-Q3): IS-4/IS-5 as in `local-limit-design.md` §4.5-§4.7 (COUP `Ψ`, II-1..II-7). What this document adds is the list of **S34 obligations on the consumer side**:

| step | statement | inputs | status |
|---|---|---|---|
| S18.0 | **for every `W : Weights`** (hence for `W*`, `claim:2.13#dual-properties`): the quadrant-level restatement of Thm 1.6, Lemma 4.4, 4.7, 4.8, Thm 1.7(i)-(iv) at `τ_1`: for the right-boundary data `x_k`, `k ≥ 1` of `M̂_{τ_1,∞}(ξ)` (i.e. `x_{1+j}`) the Busemann increments, q-most geodesics `P^q`, slices `G^q_k` computed in `M̂_{τ_1,∞}` equal those computed in `M_{0,∞}` (S41.4) and have the laws of the unshifted objects (`measurePreserving_shiftN`, strong Markov at `τ_1`) | B1-B10, C3 | N, **B12** (1000) |
| S18.1 (`arg:4.9#reflect-dictionary`, `#q-flip`) | dictionary under `dagger`: `x̄_k ↔ y_{k-1}`, `q ↔ q̄`, `P̅^{q̄}_{x̄_k}` ↔ `P^q_{y_k}`, slices `Ḡ_k ↔ H_k` (reverse boundary) | II-4 (LL-T4), COUP | A (LL-T6b) |
| S18.2 (`lem:4.10`, `eq:4.6`, `def:sliceH`) | unique q-most geodesics `P^q_{y_k}` and coalescence for `y_k`, `k ≥ 0`, **in the sense of the repaired definition** (§9); smallest numbers `θ̄_k^-, θ̄_k` | S18.0, S18.1, repair F1 | A (LL-T6b) + F1 |
| S18.3 (`prop:1.8.exists_y`, `.i`-`.iv`, `arg:4.9#strong-markov-back`, `arg:4.9#paths-from-y-in-hat`) | existence (and measurable version) of `Y` along `y_k`, `k ≥ 0`, and (i)-(iv) as the reflected Thm 1.6/1.7 (the Busemann property along `y_k` is stated by the anchor in `M_{0,∞}`; every directed path from `y_k` lies in `M̂_{0,∞}` (S41.3)); note that the anchors `prop_1_8_exists_y/i..iv` do **not** mention geodesics from `y_k`, so they are unaffected by F1 | S18.0, II-4, LL-T6b | A (LL-T6b) |
| S18.4 (`prop:1.8.exists_z`, `#hat-tau-minus-1`, `#paths-from-z`, `prop:1.8.law_z`, `#identify`) | `Y_{-1}` along `z_k` (`β_{-1}^V = β_{τ_{-1}}`) exists and `=d Y`: `Y_{-1}` is the same functional of `M̂_{τ_{-1},∞}` as `Y` of `M̂_{0,∞}` (strong Markov at `τ_{-1} = T_1`, S41.1) plus change (1) of Thm 1.6 for `z_k` | S41.1, S41.4, S18.3, `identDistrib` through `θ_{T_1}` | A (LL-T6b) + N (**B12**) |
| S18.5 (`prop:1.8.v`, `#apply-prop-3.7`, `#sides-of-P0`, `#geodesics-in-hat`, `#X-determined`, `#Y-determined`) | `Y ⟂ X|[0,∞)`: (i) `P^q_{x_k}`, `k ≥ 0`, lie in `M̂_{0,∞}` weakly right of `P^q_{x_0} = P^q_{y_0}`, `P^q_{y_k}` weakly left (non-crossing + suffix property); (ii) distance comparison inside `M̂^R` resp. `M̂^L` (S4-P8(ii), C3); (iii) `X|[0,∞)` is a function of the `G_k` (S44.4, S17.1), `Y` a function of the `H_k`; (iv) `(G_k)_{k≥1}` is a function of `M̂^R` and `(H_k)` of `M̂^L` (via `Ẑ`: the slices are functions of `Zh`, S44.5 skeleton); (v) `M̂^L ⟂ M̂^R` (Prop 3.7 through BR1). The H-part needs the repaired `IsQMostGeodesic` (F1) at the vertices `y_k`; the anchor `prop_1_8_v` itself does not mention it | G6, S44.4, C3, RC (W1), S18.2 | N, **B11** |

### 5.7 `lemma_4_12`

| step (graph node) | statement | inputs | status |
|---|---|---|---|
| S412.1 (`lem:4.12#slices-defined`) | a.s. `sliceG`, `sliceH` defined for `k ≥ 1`: `sliceG` from S44.9; `sliceH`: `qGeodY … k = some` for `y_k` (**requires the repaired definition**; false as frozen with positive probability, F1), `coalescence?` from (4.6) | S18.2, F1 | N, **B11** |
| S412.2 (`#G-iid`) | `G^q_k`, `k ≥ 1`, i.i.d.: Lemma 4.7 (S44.7, S44.8) | B9 | A |
| S412.3 (`#H-iid`) | `H^q_k`, `k ≥ 1`, i.i.d.: reflected Lemma 4.7 (S18.0-S18.2: `H_k = Ḡ_k` in the reflected world) | LL-T6b | A |
| S412.4 (`#independence-sides`, `#slices-on-sides`; S4-P8, Prop 3.7 premise = graph SOURCE_GAP) | `{G^q_k}_{k≥1} ⟂ {H^q_k}_{k≥1}`: both are functions of the *sides* of `P^q_{x_0}` in `M̂_{0,∞}` (S18.5 (i)-(iv)) and the sides are independent by Prop 3.7 (premise: Prop 4.1 law, BR1-BR3) | S18.5, G6, W1 | N, **B11** |

## 6. Probability infrastructure: what is needed and what exists

| need | used in | status / location |
|---|---|---|
| strong Markov at a coordinate stopping time `τ` (one-sided iid sequence): `strongMarkov_inter`, `iterTime`, iid blocks `iIndepFun_block`, `identDistrib_block`, `flatten_block`, `measure_blocksEvent` | S37.2 (segments `Z_j`), S41.1/S51.3/S51.5 (`τ_k`, `N_k^R`), S44.5 | **exists** `Infrastructure/Walk/StrongMarkov.lean` (443 lines), `IIDShift.lean` (125) |
| two-sided iid `ℤ → Step` (`lawZ`) and one-sided shifts at deterministic and random times | all of §4 | `shiftN`, `measurePreserving_shiftN` exist; the two-sided bookkeeping (law-preserving `ξ ↦ ξ(n+·)`, restriction to `[0,∞)`) is small and new (B5a, ≈ 150 lines) |
| Markov/regeneration of `P̂`: `Phat_inter_Fnn`, `Phat_cyl_inter_shift`, Lemma 3.10 for general `s`, `lintegral_Phat_level` | S37.2, S314.4 | **exists** `CondWalk/*` |
| ladder process iid, `ladderLaw_eq`, harmonicity, `renewalU` | BL1/BL2 (B4) | **exists** `Fluct/{Ladder,LadderLaw,Renewal,Harmonic}` |
| Hewitt-Savage | S37.7 | **exists** DLQG1 `iid_sequence_hs_zero_one` (allowed; the segments `Z_j` take values in the countable type `List Step`) |
| reverse (backward) martingale / decreasing-σ-algebra convergence of `E[·|F_k]` | S37.7 | **absent in Mathlib** (only Levy upward). Plan RM: for bounded `f`, `P_k f := E[f|F_k]` (Mathlib `condExpL2`, orthogonal projection) with `F_{k+1} ⊂ F_k`; `P_l P_k = P_l` so `‖P_k f - P_l f‖² = ‖P_k f‖² - ‖P_l f‖²` (Pythagoras), `‖P_k f‖` decreasing, hence Cauchy in `L²`; the limit lies in `⋂ range P_k = L²(⋂ F_k)`, so is `E[f|⋂F_k]` (orthogonality of the difference to each `L²(F_k)`), which is constant by tail triviality. ≈ 500 lines; only `L²` convergence is needed (the a.s. statement of BG25 is not). |
| conditional independence `E[1_A 1_B 1_{E_k} | F_k] = E[1_A|F_k]E[1_B|F_k]1_{E_k}` | S37.5 | no new theory: the past is countable-valued, so write it in **kernel/product form**: `P(Past = θ ∧ Fut ∈ B ∧ …) = π_{l,r}(θ)·P(Fut ∈ B ∧ …)` from Lemma 4.13/Lemma 2.18 (explicit law of the past given `(l,r)`), then Lemma 2.19's finite product law `μ_{M}(L=a,R=b) = μ(a|h)μ(b|h)μ(h)`; avoids `condDistrib` (DLQG1's `SelectedCut*` is 5.9k lines for this) |
| independence from cuts, two-sided families, head-vs-future with shift | S44.7, S17.2, Prop 1.8(i)(ii) | **exists** DLQG1 `CutIndependence`, `IndependenceTwoSided`, `ShiftIndependenceInduction` (allowed set) |
| `ae_infinite_of_geometric_count` | already used by P33 | exists |
| measurability of `Option LocalMap`/`Option MapWM` valued random variables, EC pattern | S37.8, S44.7, S16.7 | LL-D1..D3 **planned** (`local-limit-design.md` §5); extra: `X`, `Y` (B7), `M^L_s, M^R_s` (G6) |
| sealed laws: `exists_unique_quadrantLaw`, Lemma 2.18, Cor 2.6, Thm 2.5, Lemma 2.14 | S51.5, S37.4, S314.5 | sealed |

DLQG1 imports proposed beyond the allowed set: **none** (checked with `tools/closure/clos.py`: `Probability.ConditionalMap` 1 module/48 lines, `WeightedHalfBlockMass` 2/226, `DirectedPath.Extremal` 4/424,
`IndependenceTwoSided` 2/349 are all small, but none is needed once the kernel form above is used).

## 7. BG25 ledger ("verbatim") and the paper's stated changes

| BG25 step | paper change / S3-S4 finding | graph nodes | packet |
|---|---|---|---|
| Lemma 4.6 (infinite leftmost geodesic from every `x`; visits cut vertices; `P̂_m` coincide) | Prop 4.3 → Prop 3.3, Def 3.13 → 2.16; needs "no sink/no missing edges" (S3-P3/Q2) and the interior-start definition (F1) | `bg25:lem4.6#*`, `lem:3.6`, `def:IsQMostGeodesic` | G0, G1, G3, G4 |
| Lemma 4.9 (renewal of `T_m`) | unchanged, but needs Lemma 3.10 for general `s` (S3-P9: sealed `Phat_forever_ge_frozen`) | `bg25:lem4.9#*` | G2 |
| (4.7) `τ_k^R`, `m_k` | change (1); finiteness by domination, not "i.i.d." (S3-P4) | `bg25:eq4.7/4.8`, `prop:3.7#tauR-finite` | G0, G2 |
| Lemma 4.13 (law of past given future; Boltzmann) | changes (2),(3): Def 2.17, Lemma 2.18 | `bg25:lem4.13#*` | G5 |
| Lemma 4.14 (conditional independence of sides) | change (4): Lemma 2.19 | `bg25:lem4.14#*` | G5 |
| Lemma 4.15 (`F_K ⊂ F_k`, Hewitt-Savage) | change (5): (4.2) → (3.5) | `bg25:lem4.15#*` | G5, G6 |
| Prop 4.7 (limit, backward martingale) | none (we use `L²`) | `bg25:prop4.7#*`, `bg25:eq4.14` | G6, RM |
| Lemma 5.2 (`M̂_{τ_k,∞} =d` quadrant; containment) | changes (1),(2): Lemma 4.3, Prop 4.1, "Lemma 2.13" (S4-T1) | `bg25:lem5.2#*` | B1, B2, B5a, B6 |
| Lemma 5.3 (common cut vertices) | change (3): Prop 3.3 | `bg25:lem5.3#*` | B6 |
| Thm 1.4 proof (5.4), uniqueness, `K → ∞` | change (4): (1.2) → (1.12); **SOURCE_GAP** common admissible sequence (§5.3 S16.5) | `thm:1.6#*` | B7 |
| Lemmas 5.4-5.7 (geodesics, four-tuple, slices, increment formula) | none stated; S4-P8, P9 need three one-line arguments (suffix property, detour, smallest numbers) | `lem:4.4#*`, `lem:4.5#*`, `lem:4.7#*`, `lem:4.8#*` | B8, B9, C3 |
| BG25 Lemma 5.12-5.15 (`Ẑ'` half, Lemma 5.14 joint law) | **not** used: replaced by the reflection argument (paper) | — | LL-T |
| Thm 1.7(i)-(iii) (BG25 §5.3) | none; (iv) new (paper L2545-2570) | `thm:1.7.*` | B10 |

## 8. Packets

### 8.1 Packet table (Sonnet-sized; Lean lines ±40%; "FC" = Fable candidate, only after a failed Sonnet attempt)

`G*` = §3 (quadrant map), `B*` = §4, `W*`, `C*`, `RM` = bridges and infrastructure. "LL-Tn" etc. are the packets of `local-limit-design.md` §7; "CGn", "INn" of `maps-side-design.md` §6; "FL/HT/TB/BL" of `fluctuation-design.md` §7.

| id | content (graph nodes) | feeds anchors | needs | lines |
|---|---|---|---|---|
| **G0** | S36.1-S36.2: `L̂ → ∞`, `inf R̂ = -∞`, `τ_k^R < ∞`, no missing edges, unique source, no sink, infinite boundaries, `λ̂_0` first right-boundary edge | 3.6, 3.7, 3.14, 4.x | HT (K3′ `qHat_rstep_ge_le`, K5, Lemma 3.10: done), K0 (done), `Internal/Quadrant/{Len,QInv,Forward}` | 1300 |
| **G1** | S36.3-S36.5: Lemma 3.8 backward half and second statement; bead chain `M_{0,n_j-1}`; cut property; XDP additivity | 3.6, 3.7, 3.14 | G0, K1K3 (planarity), K0 | 1500 |
| **G2** | S37.2 (+S37.1): `T_m`, `{T_m=n}` characterisation, regeneration, iid segments `Z_j`, additivity of `Ẑ(T_m)` | 3.7, 3.14 | G1, `Phat_inter_Fnn`, `StrongMarkov`, DLQG1 `CountableRegenerationAssembly` | 1100 |
| **G3** (FC) | S36.6, S36.7, S36.9: finite leftmost/rightmost XDP geodesic from an interior vertex to the sink of `B_J` (reach-submap bipolar, greedy characterisation = side definition (repaired)), prefix consistency, `sides_localise` | 3.6, 3.7 | CG3 (side colouring), CG4 (restriction), CG6 (`existsUnique_leftmostGeodesic`), G1 | 2000 |
| **G4** | S36.8, S36.10-S36.12: infinite geodesic by gluing; `IsInfGeodesic`; q-most; uniqueness; rightmost | **`lemma_3_6`** | G1, G3, `prop_3_3` | 1100 |
| **G5** | S37.3-S37.6: `F_k`, `m_k`, Lemma 4.13/4.14 for the quadrant law, `E_k(s)`, `M^L_s, M^R_s` | 3.7 | G2, G3, G4, **CG11/CG12** (`lemma_2_19_leftmost/rightmost` providers), Lemma 2.18 (sealed) | 2200 |
| **RM** | reverse martingale in `L²` (Pythagoras), tail-trivial limit | 3.7 | Mathlib `condExpL2` | 500 |
| **G6** | S37.7-S37.9: Hewitt-Savage tail triviality, `P[E_k]→1`, finite-`s` independence, `s → ∞`, σ-algebra identification, `IndepFun` on `Option LocalMap`, `isSome` | **`prop_3_7`** (both q) | G5, RM, LL-D1/D3 (measurability), `iid_sequence_hs_zero_one` | 1800 |
| **G7** | S314.1-S314.3: `firstBead` = stage map `M_{0,T-1}`, bead criterion, `T = #E(d)` | 3.14 | G1, G2, Thm 2.5 (sealed) | 1500 |
| **G8** | S314.4-S314.5: probability identity and face weights | **`lemma_3_14`** | G7, `Phat_forever_ge_frozen`, Cor 2.6 | 900 |
| **B1** | S41.1: Lemma 4.3, `τ_k` coordinate stopping times, `xk` dictionary | 4.x | **IN4** (`lemma_2_13_boundaries`), `ae_oscZ`, Lemma 2.7 | 1300 |
| **B2** | S41.2-S41.3: `β_n ⊂ M_{n,∞}`, flags, Lemma 4.2 (vertex and edge level) | 4.x | **IN6, IN7, IN8** (IN8 needs LL-T1..T3), `prop_2_11_limit_properties` | 1800 |
| **B3** (FC) | S51.4: Lemma 4.13 KMSW side, properties 1-4, partition of times, `M̂ = KMSW(Ẑ)` with edge dictionary (BR2) | 4.1 (c),(d); 4.x | B1, B2, G0, `Emb`/`selTime_*`, `ae_oscZ` | 2800 |
| **B4** | S51.5-S51.6: BL1 (B-comb), BL2 (iid pieces, prefix law), `Ẑ_*lawZ = μ` (BR1), conjuncts (c),(d) | **`prop_4_1`** (b),(c),(d) | B3, `ladderLaw_eq`, `StrongMarkov`, `exists_unique_quadrantLaw` | 2000 |
| **B5a** | S51.1: stationarity reduction, two-sided bookkeeping, strong-Markov law transfer at `τ_k` (`M̂_{τ_k,∞} =d` quadrant) | 4.1, 1.6, 4.x | B1, B4, LL-D2 | 800 |
| **B6** | S41.4, S16.1-S16.2: BG25 Lemmas 5.2, 5.3: containment, common cut vertices, finite complements | 1.6, 4.4 | B2, B5a, G1, BR3 (II-1) | 1800 |
| **B7** | S16.3-S16.7: Busemann function `X`, uniqueness, common sequence, `K → ∞`, measurable version | **`thm_1_6`** | B6, G1 (additivity), IN7 (merging, for S16.5), LL-D3 | 2300 |
| **B8** | S44.1-S44.4, S44.9: Lemma 4.4, suffix property, `coalescence?`, Lemma 4.8 | 4.7, 1.7 | G4, B6, B7, C3 | 1700 |
| **W1** | RC: forward recovery `Φ̂`, `Φ̂(ballOfHalf ζ) = ζ`, `Ẑ = Φ̂(M̂)` | 4.7, 4.12 | LL-T1, LL-T2 (R1/R3 and LOC-meas), B3/B4 (BR2), G0, `ae_vertexExh` | 700 |
| **C3** (FC) | S44.1 (comparison), S44.6, S18.5(ii): iso-invariance of `qGeod`/`qSideMap`/`sliceG`/`sliceH`/`Busemann` along BR3 and along sub-map inclusions `M̂ ⊂ M_{0,∞}`; detour and region comparison | 4.4-4.12 | LL-T4 (II-1, II-4), B2, B6, G3 | 1800 |
| **B9** | S44.5-S44.8: Lemma 4.5 (four-tuple), Lemma 4.7 | **`lemma_4_7`** | G6, B5b (= S51.3, inside **LL-T6a**), B8, C3, W1, `iIndepFun_of_indepFun_int_cuts` | 2200 |
| **B10** | S17.0-S17.5: Thm 1.7 (i)-(iv) | **`thm_1_7_i..iv`** | B7, B9, G8, B2 | 1800 |
| **B12** | S18.0, S18.4: quadrant-level restatement at `τ_1`, `τ_{-1}`; shift identity for `z_k` | 1.8 | B7-B10, C3, B1 | 1000 |
| **B11** | S18.5, S412.1, S412.4: sides of `P_{x_0}` in `M̂`, Lemma 4.12 (G⟂H), Prop 1.8(v) | **`lemma_4_12`**, **`prop_1_8_v`** | G6, B8, B9, C3, W1, **LL-T6b**, repair F1 | 1800 |
| *LL-T6a* | Prop 4.1 first statement (S51.2, S51.3) | **`prop_4_1`** (a) | LL-T3, T4, T5, B1, B2, B5a | 900 (in the LL plan) |
| *LL-T6b* | Arg 4.9 transport (II-7), Lemma 4.10, `prop_1_8_exists_y/z`, `prop_1_8_i..iv`, `prop_1_8_law_z`, H-iid (S412.3) | **`prop_1_8_*`** (except v), `lemma_4_12` (H-iid) | LL-T4, T6a, B7-B10, B12 | 1600 (in the LL plan) |
| **Total (new, this document)** | G 13.9k + B 21.3k + W/C 2.5k | | | **≈ 37.7k** |

Dependency summary on LL-T packets: **B2** needs LL-T1, T2, T3 (via `lemma_2_15_left`, IN8); **B6/B7/B8** inherit that and need no other LL-T packet; **W1** needs LL-T1, T2 (rules R1, R3 and LOC-meas), not T3-T6;
**C3** needs LL-T4 (II-1, II-4); **B9** needs LL-T6a (hence T3, T4, T5); **B11, B12, Prop 1.8** need LL-T6b. In the other direction LL-T5 (GEO) and LL-T6a *consume* B1, B2 (Lemmas 4.2, 4.3) and B5a. §3 (G0-G8) needs no LL-T packet at all.
The LL plan's LL-T6 (2500 lines) is split as T6a/T6b above; nothing in LL-T is redesigned.

### 8.2 Order and parallelism

* Front W (walk side, no maps dependence): G0 → G1 (needs K-chain, done) → G2 → G7 → G8 (**`lemma_3_14` in ≈ 6.3k lines, no CG/IN/LL dependence: the earliest anchor of this document**); RM in parallel (500).
* Front A (CG chain, other worker): CG3-CG6 → **G3** → G4 (**`lemma_3_6`**) → G5 (needs CG11/CG12) → G6 (**`prop_3_7`**).
* Front M (IN chain, other worker + LL-T): IN4 → B1; IN6, IN7, (LL-T1 → T2 → T3 → IN8) → B2 → B3 → B4 → B5a → B6 → B7 (**`thm_1_6`**) → B8 → B9 → B10 (**`thm_1_7_*`**) → B12 → B11 (**`lemma_4_12`, `prop_1_8_v`**); LL-T4 (parallel) → C3; LL-T5 after B2; LL-T6a after T5, B5a; LL-T6b after B10.
* At most two agents: the cheapest pairing is (front W then front A) with (front M); G3, B3, C3 are the Fable candidates (one at a time).

### 8.3 Critical path (lines in thousands)

* To `thm_1_6`: LL-T1 3.6 → T2 1.5 → T3 1.1 → IN8 1.5 → B2 1.8 → B3 2.8 → B4 2.0 → B5a 0.8 → B6 1.8 → B7 2.3 = **18.8k**. To `lemma_4_7`/`thm_1_7`: + B8 1.7 + B9 2.2 (+ B10 1.8) ≈ **22.7k / 24.5k**. To `lemma_4_12`, `prop_1_8_v`: + B11 1.8 (LL-T6b in parallel) ≈ **24.5k**. Parallel to B3-B8 (11.4k) run LL-T5 5.0 + T6a 0.9 (+ T4 4.6 earlier): they are **not** on the critical path.
* §3: `lemma_3_14` ≈ 6.3k (independent). `lemma_3_6` = CG6 (≈ 6.7k into the CG chain) + G3 2.0 + G4 1.1. `prop_3_7` = CG11 (≈ 13.6k) + G5 2.2 + G6 1.8 ≈ 17.6k elapsed (G0-G4, RM run alongside).
* Option to shorten §4 by ≈ 6.2k lines: if the use of Lemma 2.15 *left* in S41.3 (`lem:4.2#left-boundary-segment`, merging of `β_m^L` and `β_n^L`) can be replaced by a statement about only the specific pair `(β_m, β_n)` available from Lemma 2.13 and the right case, B2 and everything after it would no longer wait for LL-T1..T3. This is **not claimed**; a probe (read-only, one worker, one day) should read S41.3's proof against `maps-side-design` §5.2 first.

## 9. Statements that are not provable as frozen, and other statement-level findings

**F1 (finding for the author; R4 ruling needed). `IsQMostGeodesic` is degenerate at interior start vertices.**
* *What.* `IsQMostGeodesic left X ζ x p := IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈ SideEdgesHalf ζ (range p) (!left)`, with `SideEdgesHalf` built from `LeftFacesHalf/RightFacesHalf`
  (`FaceAdjHalf` across edges not in `range p`, seeds from the faces next to every edge of `p`, external face excluded). If `x` is not incident to the external face, the dual cycle of faces around `x` joins the left and the right
  of `p(0)` without crossing `p` (every other edge at `x` is not in `range p`, as `p` is simple and starts at `x`), so both closures contain the same *core component* of `M \ range p` (the faces around `x`). The side condition then holds for every infinite XDP geodesic from `x`
  whose edges are adjacent to the core; it can exclude a geodesic only when that geodesic enters a *pocket* which `p` pinches off by touching the external face again (65 of the 441 tested interior tie cases).
* *Consequence.* For interior `x`, `IsQMostGeodesic` is `IsInfGeodesic` up to the pocket exclusion just described, so `∃! p` asserts (essentially) that the infinite XDP geodesic from `x` is unique as a function `ℕ → ℕ`; this fails when the quadrant map has, with positive probability, an interior vertex with two distinct infinite XDP geodesics
  (e.g. two parallel edges from `x` to a common head and weights with `ω_{1,1} > 0`; for other weights, ties of equal length through a square face). So **`lemma_3_6` (`∀ x : HalfPlane ζ`) is false for such `W`** and **`lemma_4_12`, first conjunct and every use of `sliceH`** is false for such `W`: `qGeodY` evaluates `qGeodFrom` at `y_k` (`k ≥ 1`), which is an interior vertex of `M_{0,∞}`
  with positive probability, giving `none`. (Boundary starts are fine: for `x` on the external face the external face lies on the long arc around `x`, the two arcs between the faces left and right of `p(0)` are both blocked, and the closure sides are disjoint.)
  The paper's Definition 3.5 adds "and to the left of the rightmost directed path in `m` from `x` to `∞`"; the frozen docstring says this clause is implied, which is true for boundary starts and false otherwise.
* *Evidence (§2 A, A′).* Finite model with the same closures: interior starts have `L ∩ R ≠ ∅` in 2977/2977 geodesic cases (≤ 7 edges), boundary and source starts in 0 of 28 585; ties: boundary 3742 and source 2950 always unique and equal to the greedy leftmost/rightmost path; interior 441 (≤ 7 edges), 4177 (≤ 8 edges): frozen version non-unique in 376 resp. 3481.
  The infinite statement (positive probability of an interior tie among the vertices of `M̂`, resp. among the `y_k`) is an *argument*, not machine-checked; it needs only one weight system `W` for which it holds to refute the `∀ W` statement.
* *Repair (verified in the same finite model; author to decide).* Replace `SideEdgesHalf ζ (range p) (!left)` in `IsQMostGeodesic` by a barrier version: let `B` := the infinite rightmost (for `left = true`; leftmost for `left = false`) directed path from `x` (`rightPathHalf`-style iteration of the extreme out-edge, a function `ℕ → ℕ`);
  take the faces on the right of the edges of `p` **not in `B`**, close under dual adjacency across edges not in `range p ∪ range B`, and take the side edges of that set (plus `range p`). Finite check A′: unique and equal to greedy in 3742/3742 boundary, 2950/2950 source, 441/441 and 4177/4177 interior tie cases. The change touches the frozen definition
  `IsQMostGeodesic` (and its dependants `qGeodFrom`, `qGeod`, `qGeodY`, `sliceG`, `sliceH`, `thetaX`, `coalescence?`-users, the statements of `lemma_3_6`, `lemma_4_7`, `lemma_4_12`, `prop_3_7`, and the manifest hashes); no theorem statement changes. Cheaper alternatives: (R-b) restrict `lemma_3_6` to
  `x ∈ {λ̂_0^-} ∪ left/right boundary vertices` and compute `qGeodY` in the quadrant map `M̂_{0,∞}` (where `y_k` are left-boundary vertices) instead of `M_{0,∞}`; this keeps `IsQMostGeodesic` but moves `y_k` into a different ambient map (`sliceH` changes); (R-c) delete the `H` conjuncts of `lemma_4_12` and prove the paper's claim only for `G`.
  Recommendation: (R-a) the barrier definition. The proof design here (G3, §4.1) is written for the repaired definition and specialises to the frozen one for boundary starts.

**F2 (observation, no change). `IsBusemann` is vacuous without admissible sequences.** `IsBusemann X K h0 u U := U 0 = 0 ∧ ∀ w, Admissible K u w → …`. If no admissible `w` existed, every function with `U 0 = 0` would be a "Busemann function" and `thm_1_7_i` (independence for *every* measurable `X` with `hB`) would be false.
The SOURCE_GAP `thm:1.6#common-sequence` is therefore a necessary lemma (S16.5); it is provable (right boundary, or cut vertices), so the anchors are fine.

**F3 (observation). `thm_1_6` conjunct 2 and `thm_1_7_*`, `prop_1_8_*`** are consistent: `X` is determined a.s. (S16.4/S17.0), so "every measurable `X`" is the same as the measurable version of conjunct 2. `thm_1_7_iv`/`prop_1_8_iv` need exactly one value `≠ -1` besides `-1`; the weights witness uses (1.3)+(1.4) only.

**F4 (checked, fine). `lemma_3_14`** exponent `n - ∑ᶠ faceCount` and the face weight `ν {face (b-1) (a-1)} = ν(1-b, a-1)` match (3.14) and S1's dictionary; single edge `ν_1`, digon `ν(0,0) ν_1`.

**F5 (checked, fine). `prop_3_7`** uses `xk ζ 0 = λ̂_0^-` (source, on the external face), so it is not affected by F1; `qSideMap` takes the half-plane map built from the quadrant walk `ζ`, which has no missing edges a.s. (G0).

**F6 (checked, fine). `lemma_4_7`** only uses `qGeod` at `x_k`, `k ∈ ℤ`, all on the external face of `M_{0,∞}`; the four conjuncts match the paper (S4 table 2). `lemma_4_12` conjuncts for `G` are fine; only the `H` conjuncts are affected by F1.

## 10. Risks (ranked) and open questions

1. **F1 and its consequences (author).** Without a ruling the H-part of Lemma 4.12 and Lemma 3.6 for interior vertices cannot be formalized as frozen. Proofs of Prop 1.8 (i)-(iv),(law_z) do not need it; Prop 1.8(v) as a *statement* does not either, but its proof route through `H_k` does (S18.5), so under (R-b)/(R-c) it would need a direct argument (`Y` is a function of `M̂^L`: sketch in S18.5 (iii)-(iv) with distances only, no geodesic from `y_k`).
2. **B3 (Lemma 4.13 on infinite stage maps) and C3 (comparison/iso-invariance).** Planar bookkeeping on infinite maps without Jordan: the largest uncertainty after LL-T5 (same flavour as S4-P3, P4(d)). Mitigation: finite-window oracle first (`quadrant.py lemma413` already exists, 0 mismatches), prove properties 1-4 as invariants of the stage maps with the *correct* reason for property 2 (every edge of the path is the leftmost out-edge of its tail).
3. **Gating by LL-T1..T3 (≈ 6.2k + IN8 1.5k) of all of §4** through `lemma_2_15_left` (S41.3). See §8.3 for the probe that could remove it.
4. **G3 (leftmost geodesic from an interior vertex).** Needs the reach-submap to be a bipolar map (CG4 restriction for source-to-sink paths only) and the greedy = side characterisation; CG3/CG4/CG6 must exist first. Fallback: the extension trick (prepend the leftmost source-to-`x` path), which gives the characterisation for the source-to-sink paths through `x` and then a short argument.
5. **Class vs walk measurability in G6/B9/B11** (D2, D6). The sides and slices are measurable functions of `Ẑ`, hence of `M̂` only via RC (W1); if W1 fails, the fallback is the class-level route of S4 (IS-2/IS-3) which is ≈ 29k lines in the LL estimate (not recommended). RC is *consistent* with experiment E (the walk `Ẑ` forgets the forced steps), but it implies that `Ẑ` is independent of `M̂'`; a direct finite test of that implication (Ẑ-statistics vs `M̂'`-statistics, e.g. the face sizes along `β_0`) is cheap and should be run before W1 starts.
6. **Conditional independence in kernel form (G5)**: Lemma 4.13/2.18/2.19 must be combined without `condDistrib`; the combinatorial bookkeeping (past discrete, future a sequence, `h` = XDP length of the past map) is the delicate part (DLQG1 uses 5.9k lines).
7. **Reverse martingale (RM)**: 500 lines estimated; elementary, but `condExpL2` API.
8. **S17.1 constant** (`rightLen - leftLen - [k ≥ 1]` of the slice class): not checked numerically; one more finite oracle needed (cheap, with `quadrant.py` windows and `geodesic.py` `Info`).
9. **Thm 1.6 uses "for every admissible sequence"** (S16.3): the event of S16.1-S16.2 must not depend on `w` (it does not); `IsBusemann` as stated is about `XDP.fin?` (finite distances) in the quiver of *present* edges (`HalfPlane ζ`), so missing edges are not used, matching M̂.
10. Window bias in check D (§2) is a property of the test, not of the claim; an exact test would need the infinite map.

Open questions for the orchestrator / author (one packet at the next phase boundary):
* **Q-D1 (author):** ruling on F1 (R-a recommended).
* **Q-D2 (AUTO candidate):** adopt D2 (Ẑ coupling + RC) as the route of the §4 transfer (re-route that keeps every statement; replaces the class-level functionals of S4-Q2 for the non-reflection steps).
* **Q-D3:** split LL-T6 into T6a/T6b as in §8.1; confirm that LL-D3 covers measurability of `M^L_s, M^R_s` and of the Busemann `X`.
* **Q-D4:** schedule the one-day probe of §8.3 (does S41.3 really need merging of leftmost paths?).
* **Q-D5:** `lemma_3_14` first (all inputs exist or are in front W): a quick win and the first §3/§4-adjacent anchor to seal.

## Appendix A: `sd_checks.py` (evidence §2 A, A′, B, C, D; run as `python3 -I sd_checks.py <A|Ap|B|C|D> args` from `~/bipolar-busemann`, file was in `.lake/probes/sd/`)

```python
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

```

## Appendix B: `zhat_indep.py` (evidence §2 E; `python3 -I zhat_indep.py B 1 80000`)

```python
import sys, os, random, math
from collections import Counter
sys.path.insert(0, os.path.expanduser('~/bipolar-busemann/tools/ref'))
import walksim
law = walksim.Law(sys.argv[1]); rng = random.Random(int(sys.argv[2])); M = int(sys.argv[3]); N = 600
rows = []
for _ in range(M):
    z = [law.sample(rng) for _ in range(N)]
    L = [0]; R = [0]
    for a, b in z: L.append(L[-1] + a); R.append(R[-1] + b)      # L[n] = L after n steps; step n is z[n-1]
    # (4.7): N1R=0 ; NkL = min{n>NkR: L(n) <= L(NkR)-1}; N_{k+1}R = min{n>NkL: R(n) = R(NkL - 1) - 1}
    NR = [0]; NL = []
    ok = True
    for k in range(3):
        a = NR[-1]
        nl = next((n for n in range(a + 1, N + 1) if L[n] <= L[a] - 1), None)
        if nl is None: ok = False; break
        NL.append(nl)
        nr = next((n for n in range(nl + 1, N + 1) if R[n] == R[nl - 1] - 1), None)
        if nr is None: ok = False; break
        NR.append(nr)
    if not ok: continue
    zhat = list(z[0:NL[0] - 1])
    for k in (1, 2):
        zhat += z[NR[k] - 1: NL[k] - 1]
    if len(zhat) < 6: continue
    x1 = -z[NL[0] - 1][0]                          # exit step magnitude (x of the face step)
    s1 = L[NL[0] - 1]                              # height of the first excursion at exit (hidden in Zhat)
    A = tuple(zhat[i][0] for i in range(3)) + (sum(b for a, b in zhat[:3]),)
    rows.append((A, min(x1, 4), s1))
n = len(rows); print('samples', n)
def chi(pairs):
    ct = Counter(pairs); ra = Counter(); rb = Counter()
    for (a, b), c in ct.items(): ra[a] += c; rb[b] += c
    t = 0.0
    for a in ra:
        for b in rb:
            e = ra[a] * rb[b] / len(pairs); t += (ct.get((a, b), 0) - e) ** 2 / e if e > 5 else 0
    return t, (len(ra) - 1) * (len(rb) - 1)
Ac = [(sum(a[:3]) if True else 0) for a, _, _ in rows]
print('Zhat statistic (L-hat(3)) vs exit size x1 (capped 4):', chi([(min(max(sum(r[0][:3]), -1), 4), r[1]) for r in rows]))
print('Zhat 4-tuple (first 3 L-steps) vs x1:', chi([(r[0][:3], r[1]) for r in rows]))
print('hidden s1 (capped 4) vs x1  [expected dependent: power control]:', chi([(min(r[2], 4), r[1]) for r in rows]))
print('Zhat statistic L-hat(3) vs hidden s1:', chi([(min(max(sum(r[0][:3]), -1), 4), min(r[2], 4)) for r in rows]))
```
