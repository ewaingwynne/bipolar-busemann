# AU-M1-defs: independent definitions audit of the statement surface

Auditor: fresh Sonnet agent, 2026-11-26. Target: `.lake/probes/surface/Surface.lean`, sha256
`c920567252072780d45022e71759541b6a7c86e91eec4a8db4ea0772e766f625` (recomputed, matches). Definitions = everything before line 2082
(first `theorem`): 265 declarations (def / structure / abbrev / instance / inductive), including the 23 of Part 3.
Method: refute-first re-derivation from the PDF/transcript (Defs 1.1-1.5, 2.1-2.3, 2.9, 2.16, 2.17, Lemmas 2.13/2.19, (3.1)-(3.5), Defs 3.1-3.5, 3.13,
(4.1)-(4.6), Defs 4.6/4.11, Fig. 10), the DLQG1 carriers (`ldp`, `sdp`, `mapQuiver`, `IsOuter`, `faceSucc`), and Lean probes (all deleted).
Hard rules observed: no commit, no subagent, no background process left, `.lake/probes/surface/` untouched.

## 1. Verdict table by group

| group | lines | defs | ACCEPT | ACCEPT-WITH-FIX | REJECT |
|---|---|---|---|---|---|
| G1 steps, weights, laws, walks | 37-181 | 18 | 18 | 0 | 0 |
| G2 finite maps, classes, weights, Boltzmann laws | 183-466 | 33 | 30 | 3 (`faceType`, `faceCount`, `weightRep`) | 0 |
| G3 KMSW machine, cone walks, events | 468-663 | 24 | 24 (conditional on I1) | 0 | 0 |
| G4 XDP, finite geodesics, sides, restriction, parts, bead | 665-815 | 22 | 22 (conditional on I5) | 0 | 0 |
| G5 infinite stages, quivers, Glue/Vtx, x_k, leftmost/rightmost rules, beta, y/z, plane/half sides | 817-1225 | 71 | 71 (conditional on I1, I2, I7) | 0 | 0 |
| G6 local topology, ball classes, LocalMap, mirror, KSub/KSubDM, `ofRel`/`localOfRel`, `ballOf*`, quadrant cut vertex, first bead | 1227-1710 | 48 | 48 (conditional on I4, I8) | 0 | 0 |
| G7 ladder, U, IsQuadrantLaw, A_n/B_n, tau_k, inf. geodesics, theta, slices, M^, M^', Busemann predicate | 1711-1895 | 26 | 25 (conditional on I6, I8) | 1 (`hatMap'`) | 0 |
| G8 Part 3: BusemannAlong, IsPlaneLaw, LocalMap predicates, `lawMnRooted`, rightmost parts, boundary times, Lemma 3.11 objects | 1900-2080 | 23 | 21 | 2 (`ulTimes`, `urTimes`) | 0 |
| total | | 265 | 259 | 6 | 0 |

No REJECT. Every `Classical.choose` is from a unique element (see section 4). The AU-carriers / AU-carriers-2 blockers were applied: `LocalMap` has no `none` point and
is `BallClass`-valued, `ofRooted` is total, `xWest`/`xEast` use `Nat.count` (no default), the leftmost rule is the corrected one, `rightPart?` exists with the
corrected outer clause, the plane limits are guarded by `a ≤ j`, `lawOfPartial` is gone (cylinder laws, AUTO-9), `ConeWalk` excludes `n = 0`.

## 2. ACCEPT-WITH-FIX items (exact fix text)

All six are mandatory before the file is frozen (they are public meanings off the locus the paper defines).

**F1 `faceType`, `faceCount`, `weightRep` (valid-locus-only on a public carrier).** `faceType M d` counts `¬tail` darts, which is wrong for every map with a missing edge
(both darts of a missing edge are non-tail); the docstring only fences it. They are exported on all `DirectedMapWithMissing (Fin N)`. Fix: restrict `weightRep` (the only
consumer, through `weight`) to representatives and hide the other two:
```lean
private def faceType ... (unchanged body)          -- or rename to faceTypeNoMissing
private def faceCount ...
def weightRep (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} (M : Rep n ℓ r) : ℝ≥0 :=
  ∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M.1 p.1 p.2
```
and adapt `weight` (`Quotient.lift (fun M => weightRep ω M)`), `Weights.massRep` (`weightRep W.ω M`). If privacy conflicts with the one-declaration freezing
layout, instead add the hypothesis to the exported `faceType`/`faceCount` (`(hM : ∀ d, ¬ M.missing d)`) and do the same in `weightRep`. Face types of stage maps stay in
`KState.faceTypes` (unchanged).

**F2 `ulTimes`, `urTimes` (junk for `n < a`).** `(n - a).toNat = 0` silently answers `stage ξ a 0` for `n < a`. The anchors only use `a ≤ n`, but the definitions are public.
Fix: take the offset, so there is no truncation:
```lean
def ulTimes (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Set ℤ :=      -- ∂^L M_{a,a+k}
  {t | ∃ e ∈ (stage ξ a k).UL, planeEdgeTime ξ a k e = some t}
def urTimes (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Set ℤ :=      -- ∂^R M_{a,a+k}
  {t | ∃ e ∈ (stage ξ a k).UR, evLim (fun k' => planeEdgeTime ξ a k' e) = some t}
```
and in `lemma_2_13_boundaries` read `ulTimes ξ a (n - a).toNat` under the existing guard `a ≤ n` (or quantify `∀ k : ℕ`, `n = a + k`). Alternatively
`if a ≤ n then ... else ∅`.

**F3 `hatMap'` (reading choice not in the paper, not yet an AUTO).** The paper (L2148-2170) keeps the edges of `β_n` PRESENT in `M̂'_{n,∞}` (only the edges of
`β_n^L` are missing). Lean flags `β_n` missing (`Xm := betaEdgesHalf ζ`), rooted at `β_n(1)`. This is the S4-Q1 convention, proposed in `S4.md` but never logged in
`ERRATA.md` as AUTO or ruling. I checked it is harmless for Prop 4.1: the flagged `M̂'` is a measurable function of the paper's map with its external face
(the right boundary is recoverable), and forgetting flags is measurable, so independence of `(M̂, flagged M̂')` is the same statement up to measurable bijection.
Fix: log it as `AUTO-13` (or put it in the M1-M2 packet) with the text: "`M̂'_{n,∞}` is rooted at the tail dart of `β_n(1)`, and the edges of `β_n` are flagged missing
(marks the external face, which `LocalMap` has no slot for); equivalent to the paper's object up to a measurable bijection." No code change.

Everything else needs no text change; the conditions it depends on are the before-sealing invariants below.

## 3. Before-sealing invariants (must be PROVED, not assumed, before the dependent anchor is sealed)

| id | invariant | needed by |
|---|---|---|
| I1 | `KState.wf` is preserved by `step` (`wf_step`), `wf init`; hence the `getD`/`headD`/`getLast?.getD` defaults in `edge`, `active`, `stepFace` and `ls.getD`, `chain.getD` are unreachable | every `stageN`/`stage` consumer (`lamId`, `endId`, `edgeEnd`, `xk`, Thm 1.6) |
| I2 | on every reachable state `leftOut/rightOut` are `some` at each vertex with a present out dart, and `leftIn/rightIn` at each vertex with a present in dart (and equal the paper's rule at vertices with an incoming edge; S1-Q2 at boundary vertices) | `leftOutHalf`, `yVtx`, `zVtx`, `β_n`, Lemma 2.15 |
| I3 | existence of the double limits (`evLim`, `evLimBot`) holds a.s. exactly under (2.10); the value is then the unique eventual value (`evLim_eq_some`, proved by `Classical.choose` on a unique element) | `lrEntry`, `ulEntry`, `edgeEnd`, plane limits |
| I4 | `ballCls (ballOn A (r+1)) r = ballCls A r`, `localOfRel_unique`, `ballCls_iso`, `cls_eq_iff`; `LocalMap` is exactly the projective limit (compat holds so DLQG1 `tendsto_iff_localCylinder` applies) | `LocalMap`, `ballOfHalf`, `ballOfPlane`, Prop 2.11 |
| I5 | L1 existence and uniqueness of the leftmost/rightmost XDP geodesic of every `M ∈ M_{ℓ,r}`; L2 `leftPart?`, `rightPart?`, `leftPartOfRightmost?`, `rightPartOfRightmost?`, `geodLen?` are `some` for EVERY class (all `∃!` hold); L4 representative independence; `DIso` facts | Lemma 2.19 |
| I6 | `0 < U x < ⊤` for all `x ∈ ℝ≥0` (renewal theory; `U 0 = 1` and `ladderH ≥ k` are proved in my probe), so the `ℝ≥0∞` division in `IsQuadrantLaw` is genuine; harmonicity of `U` for the killed walk (`∑_s ν(s) U(x+s_L) 1{x+s_L ≥ 0} = U(x)`); `∃!` in `exists_unique_quadrantLaw` | Props 3.3, 3.7, Lemmas 3.6, 3.14 |
| I7 | `leftOutPlane`, `rightOutPlane`, `leftInPlane`, `rightInPlane` are invariant under `Glue` (representative independence of vertices `(j,σ)`); `glue_mono`; (M1), (M2) start-independence | Lemma 2.13, 2.15, `betaL/R/V` |
| I8 | a.s. `isSome` of the partial extractors: `xk` (Thm 1.6), `yVtx`, `zVtx`, `qGeodFrom` (Lemma 4.4), `sliceG`, `sliceH`, `qSideMap`, `hatMap`, `hatMap'`, `firstBead`, `ballOfHalf`, `ballOfPlane`. **A constant-`none` implementation satisfies Lemma 4.7, 4.12, Prop 3.7 as stated (independence / equal law of `Option`-valued variables)**, so these lemmas pin the definition only if `isSome` is proved. Recommended: also carry `∀ᵐ ζ, (…).isSome` as a conjunct in those anchors (open question 2 of ANCHORS.md), or prove it as a named lemma before sealing and cite it in the graph | Lemmas 4.4-4.7, 4.12, Props 3.7, 4.1 |
| I9 | measurability of the cylinder events in `Weights.IsPlaneLaw` (`{ξ \| ∃ x, ballOfPlane ξ 0 = some x ∧ x.ball r = c}`) and in the `IsQuadrantLaw` cylinders, and of `{ζ \| ∃ h, ladderH ζ k = some h ∧ h ≤ x}` in `Weights.U` (otherwise `Measure` evaluates an outer measure); `IsPlaneLaw` alone does not say `μ` is a probability measure, anchors must keep that hypothesis | Prop 2.11, Lemma 2.14 |
| I10 | `lawMn`, `lawMLR` are zero measures when `C = 0` (and `lawMLR` when `C = ⊤`): anchors keep `0 < massMn` / `0 < massMLR`; prove `massMLR < ⊤` (Lemma 2.18) and `massMn < ⊤` | Cor 2.6, Lemmas 2.18, 2.19 |
| I11 | planarity and acyclicity of stage maps (so `KSub`/`KSubDM` produce valid `RFMap`/`DirectedMapWithMissing`, in particular `missing_outer` for slices), `KState.step` preserves them | `sliceMap`, `firstBead`, `hatMap'` |
| I12 | `LocalMap.IsLocallyPlanar` of `ballOfPlane ξ 0` and `IsInfinite` (the walk-built map is planar; `LocalMap ⊋` planar maps) | Prop 2.11 (properties) |
| I13 | the coalescence `θ_k^- ≥ 1` (acyclicity), so the marked dart `2 * p 0` of `sliceG/sliceH` always lies in the slice; the slices of `P_{y_{k-1}}`, `P_{y_k}` have `p` to the right of `q` (Fig. 10, checked) | Lemmas 4.7, 4.12 |

## 4. Choice and default audit (`getD`, `headD`, `toNat`, `Classical.choose`, `dite`)

| location | what | verdict |
|---|---|---|
| `KState.edge`, `active`, `stepFace` (`getD`, `headD`, `getLast?.getD`) | total-function conventions | unreachable on `wf` states (I1); not a public meaning (`step` documented "unspecified off wf") |
| `evLim`, `evLimBot` | `choose` of `∃ c, ∀ᶠ k, f k = some c` | unique value (`atTop`/`atBot` non-trivial): legitimate; `none` = no eventual value, an honest "undefined" |
| `xWest`, `xEast` | `choose` of `∃ t, P t ∧ Nat.count P t = i` | unique `t` (count strictly increasing on `P`): legitimate |
| `localOfRel`, `MapWM.ofRel`, `MAll.ofRel`, `leftPart?` ×4, `geodLen?`, `qGeodFrom` | `if h : ∃! … then some h.choose else none` | choice only from `∃!`; `none` carries no invented value but see I5/I8 |
| `coalescence?` | `choose` of "least pair" | unique (antisymmetry of the componentwise order) |
| `XDPKind.fin?` | `choose n` with `dist = (n : ℕ∞)` | unique (injective cast) |
| `descTime`, `tauK`, `firstCutIdx` | `Nat.find` | minimum: legitimate |
| `Glue`, `planeLim`, `faceSidePlane`, `IsQuadrantLaw` `(·).toNat` | truncation | guarded (`a ≤ min …`, `if a ≤ j`, the `if ∀ j ≤ …, 0 ≤ …` branch); I checked each guard |
| `ulTimes`, `urTimes` | `(n - a).toNat` | unguarded for `n < a`: F2 |
| `Weights.lawMn/lawMLR` | `C⁻¹ •` with `0⁻¹ = ⊤`, `⊤⁻¹ = 0` | zero measure off `0 < C < ⊤`: no explicit branch, anchors carry the premise (I10) |
| `diffusiveWalk`, `Weights.rho` | division by `0` | only `n → ∞`, `σ_L σ_R > 0`; harmless |
| `LocalMap.ofRooted` | total | fine (AU-carriers-2 F1 applied) |

## 5. Source checks requested by the brief

* **`IsQuadrantLaw` = (3.3)/(3.4).** (3.3) is the h-transform kernel `p̂((x1,y1),(x2,y2)) = U(x2)/U(x1) ν(x2-x1, y2-y1)` on `Z≥0 × Z`; (3.4) the weighting of the `P_z`-law of `Z|[0,n]` by
  `U(L(n))/U(x) · 1{L(j) ≥ 0 ∀ j ≤ n}`. The cylinder formula `∏ν(w_i) · U(x + L_w(n))/U(x) · 1{x + L_w(j) ≥ 0 ∀ j ≤ |w|}` is exactly (3.4) (the `y`-start is irrelevant to the steps),
  includes `j = 0` and the empty word. The `Weights.U` cast `(x + L).toNat` is guarded by that very condition. Probe: for any `μ` with `IsQuadrantLaw W x μ`, `U x ∈ (0,⊤)` gives `μ univ = 1` (compiled).
* **`Weights.U` = (3.2).** `∑_{k ≥ 0} P_0[H_k ≤ x]`, `H_k = -L(T_k)`, `T_{k+1} = min{j > T_k : L(j) < -H_k}` ((3.1), strict descending, `L(j) < L(T_k)`). Probe (compiled, all `W`): `descTime`/`ladderH` on the walk
  `face 1 0, east, east, …` give `T_1 = 1`, `H_1 = 1`; `ladderH ζ k = some h → k ≤ h`; **`W.U 0 = 1`** (the paper's "U(0) = 1" after (3.2)).
* **`lawMnRooted` = "rooted at a uniformly chosen edge".** Per class `c`: weight `ω(c)`, average over the `Nat.card` labelled representatives, then `n⁻¹` on each of the `n` tail darts of present edges. Total mass per class is 1 (`n` tail darts of a
  rigid map give `n` distinct rooted classes), so this is `C⁻¹ ∑_c ω(c) · Unif(edges of c)`, root = tail dart (AUTO-6); it needs neither rigidity nor a chosen representative. Not exercised numerically (see section 7).
* **Busemann predicate = Def 1.5 + AUTO-5.** (1) `Admissible`: injective `w : ℕ+ → V`, `∀ k ∈ K, ∀ᶠ j, Nonempty (Path (u k) (w j))` = "distinct vertices, `u_k` joined to `w_j` for all large `j`"; (2) `IsBusemann`: `U 0 = 0` and for every admissible `w`
  and `k, k'`, `∀ᶠ j`, both XDP values finite and `U k' - U k = XDP(u_k', w_j) - XDP(u_k, w_j)`; `BusemannExists`: `(∃ w, Admissible) ∧ ∃! U` (the guard `∃ w` is needed, else `∃!` fails vacuously). Quantifier order and the "sufficiently large `j`
  depends on `(w, k, k')`" scoping match. `XDPKind.dist`: `ldp` (sup over quiver paths, `⊥` no path, `⊤` unbounded) and `sdp` (inf, `⊤` no path) are Def 1.2 on the quiver of PRESENT edges (`mapQuiver`, `HalfPlane` quiver). `BusemannAlong`
  adds "all `x_k` exist" (AUTO-8) with `u` read through the vertex ids; values off `K` are never used.
* **`Weights`, steps, laws.** (1.3), (1.4) (`∑ (a-1) ω = ∑ (b-1) ω = 1`, `a` first index in `sum_left`), (1.5), (1.7) (`c` in `ℝ≥0∞`), (1.8) `ν(-x,y) = c ω_{y+1,x+1}`, (2.12)-(2.13) duals: literal, and `IsProbabilityMeasure W.nu` is proved.
* **Def 1.1/1.3 carriers.** `IsBipolar`: Def 1.1 says "at most one source and at most one sink"; for finite acyclic maps with an edge this is exactly one of each, so `exists_source/exists_sink` (existence + uniqueness) is equivalent. `leftLen`/`rightLen`
  = present forward/backward darts on the external-face orbit = `∂^L`, `∂^R` (Def 2.2); face type `(#bwd, #fwd)` = `(a,b)` (checked on the diamond below and on `M3`, step `(-1,0)` gives `(1,2)`).
* **Def 2.16/2.17, Lemma 2.19.** `IsLeftmostGeodesic` = every XDP geodesic lies in the closed right side (Def 2.16; the other two bounding paths are implied for source-to-sink). (2.14) `lawMLR` = `C⁻¹ c^{s(m)} ∏ ω^{f}`. `IsLeftPart`/`IsRightPart` (+ rightmost
  variants) = restriction to the closed left/right side with the external face merged as required (checked below).
* **(3.5), Def 3.5, 3.13, (4.1)-(4.6).** `quadA`/`quadB` literal ((3.5), `n = 0`: whole space). `IsQMostGeodesic` (the clause "left of the rightmost path from `x`" is implied since every geodesic is a directed path from `x`), `IsBead` (no common vertices other than source/sink),
  `tauK` (4.2), `coalescence?` ((4.4)/(4.6), index shift by one is consistent), `sliceG` (right of `P_{x_{k-1}}`, left of `P_{x_k}`), `sliceH` (left of `P_{y_{k-1}}`, right of `P_{y_k}`: confirmed against Fig. 10, `H_2` between `P_{y_1}` and `P_{y_2}`).

## 6. Untested layers exercised (probes in `.lake/probes/auD/`, deleted)

1. **Finite sides, geodesics, restriction, parts (diamond `s→u→t`, `s→v→t`, 8 darts, outer face left of the `u`-path).** Compiled, sorry-free:
   `faceType Dm 1 = (2,2)`, `leftLen = rightLen = 2`; `LeftFaces Dm [0,2] = ∅`, `RightFaces Dm [0,2] = {inner face}`, `LeftFaces Dm [4,6] = {inner face}`, `RightFaces Dm [4,6] = ∅`;
   `SideDarts [0,2] true = {0,1,2,3}`, `SideDarts [0,2] false = all 8`, `SideDarts [4,6] false = {4,…,7}`; a rank-function lemma gives `ldp = sdp = 2` on the real `mapQuiver`, so `IsXDPGeodesic Dm X [0,2]` and `[4,6]` for both `X`;
   `IsLeftmostGeodesic Dm X [0,2]`, `¬ IsLeftmostGeodesic Dm X [4,6]`, `¬ IsRightmostGeodesic Dm X [0,2]` (correct left/right orientation); `IsRestriction Dm Pth ι` for the two-edge path `Pth` with `range ι = SideDarts true` and the `M^L` outer clause (`M^L` = path), and
   `IsRestriction Dm Dm id` with the `M^R` outer clause (`M^R` = diamond). Not done: `IsBipolar` of `Dm` (numVertices/numFaces by `decide` would not reduce), hence the final `Rep`/`MAll` equalities and the `∃!` of `leftPart?` itself (I5).
2. **Infinite side/slice layer, finite-stage analogue (`faceIdOfDart`, `leftOut`, `FaceAdjHalf`, `SideEdgesHalf` re-implemented over `KState`, 12 random walks of 60 steps).** For `P` = leftmost path from `λ_0^-`: edges right of `P` = edges whose tail is reachable from `λ_0^-` (Lemma 4.2),
   right ∩ left = `P`, right ∪ left = all present edges, in 12 of 12 walks (`hatMap`/`hatMap'` region logic). Slices: for each early lower-right edge `x_{k-1}→x_k` (15 walks of 120 steps, ~85 slices) `sliceMap`'s edge set = (edges reachable from `x_{k-1}`) minus (reachable from `x_k` not on `q`) minus the common tail;
   all but 3 agree, and the 3 exceptions are truncation artifacts (`q` empty or `q`'s first edge still on the stage's upper-left boundary: checked individually).
3. **Leftmost/rightmost rules and orientation.** 300 random walks, steps up to `(-5,5)`: `wf` true on all, `leftOut/rightOut/leftIn/rightIn` exist at every vertex that has out/in darts, and `leftOut` equals the paper's rule (left neighbour skipping missing darts is incoming) at all 13,143 vertices
   with an incoming dart. `leftIn` orientation: on 3,304 vertices the backward `leftIn` path ends weakly west of the backward `rightIn` path along the lower-left chain (strictly on 1,961), matching "time reversals travel west and south".
4. **KMSW state machine vs `tools/ref/kmsw.py demo`** on a 14-step walk including `(-5,2)` (case (b), `x > |UL|-1`) and `(0,3)`: `UL`, `UR`, `LR`, `LL`, `active`, all 66 `phi` values identical.
5. **`ladderT`/`descTime`/`ladderH`/`Weights.U`:** section 5 (`U 0 = 1`, `ladderH ≥ k`, first-ladder examples).
6. Re-used from the writers' notes (not re-run): `M1`/`M3` face types, `IsMnLR 1 1 1`, `KIso` on `runSteps []`.

## 7. Could not audit / residual risks

* `RFMapOn.ball`, `ballCls`, `RestrictRel`, `LocalMap`, `mirror`, `KSub`, `KSubDM`, `ballOfSub/Half/Plane`, `localOfRel`: read and checked against BG25 Def 3.8 via AU-carriers-2, but I did not compute any ball class equality or instantiate a `KSub`/`KSubDM`
  (Fintype/`Classical` instances of the ball subtype were not stress-tested); the infinite limits (`∀ᶠ k`, `∀ᶠ a`) can only be argued, not evaluated. The finite-stage analogue of item 2 is the only evidence for the region logic of `hatMap`, `hatMap'`, `qSideMap`, `sliceG/H`, `firstBead`.
* `Weights.lawMnRooted`, `Weights.sigmaL/sigmaR/rho`, `diffusiveWalk`, `conditionedLimitPath`, the `UniformOnFun` instances: read against Lemma 3.11 / Prop 2.11, not exercised.
* `IsBipolar` for the diamond and the `Rep` membership of `M^L`, `M^R`, so `leftPart?` itself is not evaluated (I5).
* `firstBead`, `CutVertex`, `firstCutIdx`: read only (first bead region: faces left of the right boundary segment, not crossing either segment: correct by inspection, the single-edge bead is consistent).
* The paper never says the external face of an infinite map; every infinite-object marking (`2*p 0`, `2*p 0 + 1`, flags on `β_n`) is a reading choice recorded in `S4-Q1` (F3).
* The anchors (theorems) are the other auditor's; the cross-cutting finding for them is I8.
