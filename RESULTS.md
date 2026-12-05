# RESULTS — paper → Lean

Borga–Gwynne–Wang, *Busemann functions for directed distances in bipolar-oriented planar maps* (source pin:
`source/SHA256SUMS`, `paper.txt` sha256 `fbd40995…26e0`; result numbers follow the compiled PDF `source/busemann.pdf`;
locators `paper.txt:Lx-Ly`). Lean 4 `v4.36.0-rc2`, Mathlib `9d581dff` (`lake-manifest.json`), dependency DLQG1
(`jacopoborga/DLQG1-bipolar-triangulations-Lean` @ `5c4602b`, Apache-2.0, Lake dependency `DirectedDistances`, consumed
read-only by import over a narrow import set). Secondary sources used for proofs: [BG25] v2 (arXiv 2510.26123), [KMSW19] v2
(arXiv 1511.04068, proof of Thm 2.5), [GHS20] (arXiv 1711.00723).

**Status: 33 of 35 theorem anchors are sealed and audited PROVED; 2 are pending (`prop_1_8_v`, `lemma_4_12`: still
`DRAFT_SORRY`, under proof).** Each sealed anchor has no `sorry`, no external, and the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), and was checked by a fresh statement audit (`lean-statement-audit`: pinned ABI and closure
hashes, independent reconstruction from the source, inhabitation, seal diff, axioms, EXCESS 0). This file is a draft written
while the two pending anchors are open: the table, the status line and §6 must be updated when they seal.

## 1. The results

Each anchor is one declaration in `BipolarBusemann/Frozen/Anchors/<File>.lean`, bound by `frozen-anchor-manifest.json`
(state `SEALED`, kind `theorem`). After the author-approved freeze (R4, `review/approvals/M1-M2.md`) the only change to a
sealed anchor file is the proof body `by exact BipolarBusemann.Internal.<name> …` (provider under `Internal/Anchors/`, body
at most 3 lines / 240 bytes). The manifest id has the form `thm.<file>.v<n>`; `v1` is the original freeze, `v2` the R5
successor (corrected locator, or a closure re-hash) and `v3` the R6 successor (see §2). Where two anchors share a seal
commit or an audit file, the cells repeat. "Seal" is the commit that sealed the anchor (`STATUS.md`, `SEALED_THEOREMS`).

| Paper result | Lean anchor | Source locator | Status | Audit file |
|---|---|---|---|---|
| Thm 1.6 (the boundary vertices `x_k`, `k ∈ ℤ`, exist and the Busemann function along them exists; measurable version) | `BipolarBusemann.thm_1_6` | L379-382 | PROVED (seal 196a8ad) | `review/audits/AU-T16-thm16.md` |
| Thm 1.7 (i) independence of the increments of `X` | `BipolarBusemann.thm_1_7_i` | L399-415 | PROVED (seal 49fa98f) | `review/audits/AU-L47.md` |
| Thm 1.7 (ii) stationarity (identical laws of increments for `k ≥ 1`, and for `k ≤ 0`) | `BipolarBusemann.thm_1_7_ii` | L399-415 | PROVED (seal 49fa98f) | `review/audits/AU-L47.md` |
| Thm 1.7 (iii) `X(k) − X(k−1) ≤ −1` (LDP), `≥ −1` (SDP) | `BipolarBusemann.thm_1_7_iii` | L399-415 | PROVED (seal 1acb7ac) | `review/audits/AU-T17-thm17-iii-iv.md` |
| Thm 1.7 (iv) the support of the law of `X(1)` is not a singleton | `BipolarBusemann.thm_1_7_iv` | L399-415 | PROVED (seal 1acb7ac) | `review/audits/AU-T17-thm17-iii-iv.md` |
| Prop 1.8, existence for `{y_k}` (leftmost path `β_0^V`; Busemann function `Y` exists, measurable version) | `BipolarBusemann.prop_1_8_exists_y` | L445-452 | PROVED (seal 07f0618) | `review/audits/AU-P18a-prop18-y.md` |
| Prop 1.8 (i) independence of the increments of `Y` | `BipolarBusemann.prop_1_8_i` | L445-452 | PROVED (seal a74c00d) | `review/audits/AU-L47.md` |
| Prop 1.8 (ii) stationarity of the increments of `Y` | `BipolarBusemann.prop_1_8_ii` | L452 | PROVED (seal a74c00d) | `review/audits/AU-L47.md` |
| Prop 1.8 (iii) `Y(k) − Y(k−1) ≤ −1` (LDP), `≥ −1` (SDP) | `BipolarBusemann.prop_1_8_iii` (`.v2`) | L456-457 | PROVED (seal 6b34b4e) | `review/audits/AU-P18a-prop18-y.md` |
| Prop 1.8 (iv) the support of the law of `Y(1)` is not a singleton | `BipolarBusemann.prop_1_8_iv` (`.v2`) | L480 | PROVED (seal 6b34b4e) | `review/audits/AU-P18a-prop18-y.md` |
| Prop 1.8 (v) `Y` is independent of `X|[0,∞)` | `prop_1_8_v` (`.v2`; short name, not yet a proved declaration) | L482 | **PENDING** (`DRAFT_SORRY`) | — |
| Prop 1.8, existence for `{z_k}` (`β_{-1}^V`; Busemann function `Y_{-1}` exists) | `BipolarBusemann.prop_1_8_exists_z` | L484-486 | PROVED (seal d295207) | `review/audits/AU-P18b-prop18-z.md` |
| Prop 1.8, last claim `Y_{-1} =ᵈ Y` | `BipolarBusemann.prop_1_8_law_z` | L484-486 | PROVED (seal d295207) | `review/audits/AU-P18b-prop18-z.md` |
| Thm 2.5 (KMSW bijection: cone walks ↔ maps `M_{n,ℓ,r}`) | `BipolarBusemann.thm_2_5` | L702-708 | PROVED (seal 737854f) | `review/audits/AU-K-thm25.md` |
| Cor 2.6 (law of the KMSW image of a cone walk is `lawMn`; `C_{n,ℓ,r} = P[E]/c^{n−1}`) | `BipolarBusemann.cor_2_6` | L719-735 | PROVED (seal a88016a) | `review/audits/AU-K8-cor26-lemma218.md` |
| Prop 2.11, first statement (`P[E(n_k,ℓ,r)] ≥ c₁ exp(−c₂ n_k^α)`; E-cand-2) | `BipolarBusemann.prop_2_11_exists` | L918-926 | PROVED (seal 6d78a27) | `review/audits/AU-LA-prop211.md` |
| Prop 2.11, second statement (Benjamini–Schramm convergence to the law of `(M_{−∞,∞}, λ_0)`) | `BipolarBusemann.prop_2_11_limit` (`.v2`) | L925-933 | PROVED (seal 6bc8a8b) | `review/audits/AU-LB-prop211-limit.md` |
| Prop 2.11, third statement (infinite, locally planar, acyclic, no source, no sink) | `BipolarBusemann.prop_2_11_limit_properties` | L927-929 | PROVED (seal 68a5fa9) | `review/audits/AU-LC-prop211-properties.md` |
| Lemma 2.13, first part (boundaries `∂M_{n,j}`, `∂M_{−j,n}` increase to `β_n^L`, `β_n^R`) | `BipolarBusemann.lemma_2_13_boundaries` | L970-978 | PROVED (seal 4074145) | `review/audits/AU-IN-lemma213b.md` |
| Lemma 2.13, second part (`M_{n,∞}`, `M_{−∞,n}` are submaps left/right of the path) | `BipolarBusemann.lemma_2_13_submap` | L979-985 | PROVED (seal d2b39b5) | `review/audits/AU-IN2-lemma213s.md` |
| Lemma 2.14 (reflection maps the `Ω`-law of `M_{−∞,∞}` to the `Ω*`-law) | `BipolarBusemann.lemma_2_14` | L1068-1070 | PROVED (seal 77af79d) | `review/audits/AU-LR-lemma214.md` |
| Lemma 2.15, rightmost case (rightmost paths from any two vertices merge) | `BipolarBusemann.lemma_2_15_right` | L1114-1118 | PROVED (seal 7bdc875) | `review/audits/AU-IN7-lemma215r.md` |
| Lemma 2.15, leftmost case | `BipolarBusemann.lemma_2_15_left` | L1114-1118 | PROVED (seal 556a063) | `review/audits/AU-IN8-lemma215l.md` |
| Lemma 2.18 (law (2.16) of the KMSW image `M(r)`; `C_r ∈ (0,1)`) | `BipolarBusemann.lemma_2_18` (`.v2`) | L1211-1236 | PROVED (seal a88016a) | `review/audits/AU-K8-cor26-lemma218.md` |
| Lemma 2.19, leftmost case (`M^L`, `M^R` conditionally independent given `|P|`) | `BipolarBusemann.lemma_2_19_leftmost` | L1272-1285 | PROVED (seal 1412040) | `review/audits/AU-CG-lemma219.md` |
| Lemma 2.19, rightmost case | `BipolarBusemann.lemma_2_19_rightmost` (`.v2`) | L1272-1279 | PROVED (seal 1412040) | `review/audits/AU-CG-lemma219.md` |
| Def 3.1 / (3.3)-(3.4) (non-vacuity: the law `P̂_{(x,y)}` of the conditioned walk exists and is unique) | `BipolarBusemann.exists_unique_quadrantLaw` | L1427-1446 | PROVED (seal b0f4ef4) | `review/audits/AU-W1-quadrant-law.md` |
| Prop 3.3 (infinitely many cut vertices of the quadrant map) | `BipolarBusemann.prop_3_3` | L1559-1562 | PROVED (seal 17c8dea) | `review/audits/AU-Q-prop33.md` |
| Lemma 3.6 (unique leftmost / rightmost XDP geodesic to ∞ in the quadrant map) | `BipolarBusemann.lemma_3_6` (`.v3`) | L1599-1603 | PROVED (seal 8f41ab4) | `review/audits/AU-G4-lemma36.md` |
| Prop 3.7 (the sides `M̂^L`, `M̂^R` of the quadrant map are independent) | `BipolarBusemann.prop_3_7` (`.v3`) | L1610-1620 | PROVED (seal ff2cc12) | `review/audits/AU-G6-prop37.md` |
| Lemma 3.11 (invariance principle: Bessel limit of the conditioned walk) | `BipolarBusemann.lemma_3_11` | L1812-1820 | PROVED (seal 2b20155) | `review/audits/AU-IP-lemma311.md` |
| Lemma 3.14 (law of the first bead of the quadrant map) | `BipolarBusemann.lemma_3_14` | L1932-1938 | PROVED (seal d88b3d2) | `review/audits/AU-B-lemma314.md` |
| Prop 4.1 (`M̂_{n,∞}` and `M̂'_{n,∞}` independent; `M̂_{n,∞}` has the quadrant law) | `BipolarBusemann.prop_4_1` | L2172-2176 | PROVED (seal 89670d1) | `review/audits/AU-P41-prop41.md` |
| Lemma 4.7 (slices `G^q_k` independent; i.i.d. for `k ≥ 1` and for `k ≤ 0`) | `BipolarBusemann.lemma_4_7` (`.v3`) | L2495-2497 | PROVED (seal edc3cad) | `review/audits/AU-L47.md` |
| Lemma 4.12 (slices `G^q_k`, `H^q_k`, `k ≥ 1`, are i.i.d., and the two families are independent) | `lemma_4_12` (`.v3`; short name, not yet a proved declaration) | L2686-2688 | **PENDING** (`DRAFT_SORRY`) | — |

Count: 35 theorem anchors (manifest `kind = theorem`): 33 SEALED, 2 DRAFT_SORRY. Several paper results are split into
several anchors (Thm 1.7 into 4, Prop 1.8 into 8, Prop 2.11 into 3, Lemma 2.13 into 2, Lemma 2.15 into 2, Lemma 2.19 into 2).
The two pending anchors are quarantined: no sealed module imports them or their providers (gate counters
`DRAFT_IMPORT_VIOLATIONS: 0`, `UNREGISTERED_SORRIES: 0`). The names `prop_1_8_v` and `lemma_4_12` appear without the
`BipolarBusemann.` prefix on purpose, so that `tools/check_results.py` (which `#print axioms` every fully qualified name
in this file) is not asked to certify a `sorry`-carrying declaration.

The 269 sealed frozen definitions of the statement surface (`BipolarBusemann/Frozen/**` outside `Anchors/`, one declaration per
file) were audited at M1 (`review/audits/AU-M1-defs.md`, `review/audits/AU-M1-anchors.md`, carriers
`review/audits/AU-carriers.md`, `review/audits/AU-carriers-2.md`); every anchor audit re-checked that its definition closure
is byte-identical to the frozen one.

## 2. Frozen surface and rulings

* **`surface-v1` (M2, ruling R4).** The author approved the statement surface of `review/approvals/M1-M2.md` exactly as is
  (probe sha256 `ca0e162d…8a9`: 265 definitions, 35 theorem anchors; manifest 300 entries). All three strengthenings were
  kept: S-a (measurable Busemann versions), S-b (all `x_k` exist), S-c (a.s.-defined map-valued objects, explicit edge
  identification in Lemma 2.13). The standing instructions are R0 and the Q1-Q3 defaults R1-R3 in `ERRATA.md`.
* **R5 re-freeze (`surface-v2`, commit 0f3ea9f; packet `review/approvals/M5-surface-amendment.md`).** `IsQMostGeodesic` was
  repaired to the literal Definition 3.5 (the barrier of the rightmost/leftmost path from `x`) and `sliceH` to the literal
  Definition 4.11 (barrier-difference region, AUTO-23); dependants `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG`,
  `qSideMap` re-frozen; the stale locators M-1/M-2 were corrected in the same pass. Reviews R5b-1/R5b-2
  (`review/audits/R5b-review-1.md`, `review/audits/R5b-review-2.md`) accepted. Manifest 304 entries. No theorem statement's
  wording changed; the successors are the `.v2` entries.
* **R6 re-freeze (`surface-v3`, commit 2ac4754; packet `review/approvals/M6-isinfgeodesic.md`).** `IsInfGeodesic` took
  `X.dist` at `V := ℕ` (the ascription `(u : HalfPlane ζ)` was a no-op, so the order category on `ℕ` was used) and was
  unsatisfiable, so `lemma_3_6` was false as frozen (`review/evidence/R6-lemma_3_6_false.lean`). Repair: import
  `instQuiverHalfPlane` and write `XDPKind.dist (V := HalfPlane ζ) X u v`. Versioned successors: `def.IsInfGeodesic.v2`; `.v3`
  for `IsQMostGeodesic`, `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG`, `sliceH`, `qSideMap`, `lemma_3_6`, `prop_3_7`,
  `lemma_4_7`, `lemma_4_12` (bytes unchanged, closures re-hashed). Byte audit: one file, two lines. No sealed theorem was
  affected. New gate step `tools/quiver_scan.py` (0 findings).
* **Gate: `CHECK_TRACKED=1 tools/check.sh`.** Builds the tracked modules only (draft providers excluded), then checks module
  headers (every file a `module`), the frozen-anchor guard and elaborated ABI hashes of every manifest entry, the
  external-dependency closure (`EXTERNALS OK`: an anchor depending on an unproved external fails), the quiver-instance scan of
  the frozen surface (`QUIVER SCAN OK`), and forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
  `unsafe`, heartbeat overrides, …). Last full pass: ABI OK 304, `ALL CHECKS PASSED` at each seal.
* **Metadata errata M-1, M-2** (stale locators in docstrings/manifest, no statement change) were repaired by R5 as above.

## 3. Definitions

The frozen definitions live in `BipolarBusemann/Frozen/<Group>/`; counts are sealed manifest entries.

| Group | # | Content |
|---|---|---|
| `Walk` | 18 | `Step`, `Weights` (Def 1.3: `c`, `ν`, `ν*`/`dual`), walk laws `lawN`, `lawZ`, partial sums |
| `Maps` | 36 | finite maps and isomorphism classes `Mnlr`, `MLR`, `MAll`, `MapWM`, bipolar predicates, weights and Boltzmann laws `lawMn`, `lawMLR` |
| `KMSW` | 43 | KMSW procedure (`KState`, `step`, `runSteps`, cycles, cone walks `ConeWalk`, events `E(n,ℓ,r)`) and left/right in/out selectors |
| `Geodesic` | 26 | XDP distance and geodesics, leftmost/rightmost, faces left/right of a path, beads, left/right parts |
| `Infinite` | 75 | stage maps and eventual limits (`evLim`), `M_{−∞,∞}`, `M_{0,∞}`, boundary vertices `x_k`, `y_k`, `z_k`, leftmost/rightmost paths |
| `Local` | 40 | rooted maps with flags, ball classes, `LocalMap` and its Benjamini–Schramm topology, `IsPlaneLaw`, `lawMnRooted` |
| `Quadrant` | 18 | `IsQuadrantLaw` (`P̂`), `tauK`, `IsInfGeodesic`, `IsQMostGeodesic`, slices `sliceG`, `sliceH`, `qSideMap`, `hatMap`, `hatMap'` |
| `Busemann` | 6 | `Admissible`, `IsBusemann`, `BusemannExists`, `BusemannAlong` (Def 1.5, deterministic) |
| `Diffusive` | 7 | `sigmaL`, `sigmaR`, `rho`, `diffusiveWalk`, `conditionedLimitPath` (Lemma 3.11 limit space) |

## 4. Errata and author rulings (`ERRATA.md`)

* **R0-R3** (standing instructions; Lemma 3.11 formalized in full; exclusions: Remarks 2.4, 2.12, 3.4, 4.0, A.2, footnotes and
  §1 heuristics out of scope; work from the PDF and `paper.txt`). **R4** (surface), **R5**, **R6** as in §2.
* **AUTO-1 ... AUTO-31** are logged orchestrator decisions (each with fresh reviews or following an earlier ruling; the author
  may veto retroactively). Reading choices that shape statements: AUTO-1 (`Step` inductive), AUTO-3 (`M_{0,∞}` is the walk-built
  map), AUTO-4 (Lemma 2.14 acts as the mirror on combinatorial maps), AUTO-5 (the Busemann predicate is deterministic and takes
  `U : K → ℤ`; "stationary" means identically distributed), AUTO-6 and AUTO-9 (laws on `LocalMap` via cylinders, `IsPlaneLaw`),
  AUTO-7 (`c < ∞` read as `0 < c ≤ 1`), AUTO-8 (Thm 1.6 includes existence of every `x_k`), AUTO-12 (Lemma 2.19 premise
  `C_{ℓ,r} > 0`), AUTO-13 (rooting and flags of `M̂'`), AUTO-14 (a.s. `isSome` conjuncts for map-valued anchors).
* **Source errata** (all confirmed by the M1 source audit): E-cand-1 (`paper.txt:L2317`, "[BG25, Lemma 3.8]" is v1 numbering; the
  v2 item is replaced by Lemma 2.13), E-cand-2 (`paper.txt:L1076`, exponent `n_k^α`, not `n_k^{−α}`; reflected in
  `prop_2_11_exists`), E-cand-3 (`paper.txt:L987`, the boundary description in the Lemma 2.13 discussion), E-cand-4
  (`paper.txt:L2626`, Lemma 4.10: `k ∈ ℤ≥0`). Audit findings S1-S4 (`review/source-audit/S1.md` ... `S4.md`): 0 false
  statements, with the extras recorded there.
* **Strengthenings of the printed statements** (R4 S-a/S-b/S-c): measurable versions of the Busemann functions, existence of
  all `x_k`, a.s.-defined map-valued objects; Lemma 2.13 states the positional edge identification explicitly.

## 5. Notable design corrections (internal routes; nothing frozen changed)

* **AUTO-27 (Q-D4).** Lemma 4.2 needs no use of Lemma 2.15 (left); B2 uses deterministic `β^L` facts. `lemma_2_15_left` stays an
  anchor in its own right. The DEPGRAPH edges to `lem:2.15.left` over-approximate and are left as is.
* **AUTO-28 (LL-T4d1).** The design's `MirrorPlaneIso.betaR_betaV` / `betaV_betaR` were false as written (the mirror keeps
  `tail`, so the image of `β_n^V` is the rightmost path from `(tm n, false)`). The true forms `betaV_rightPath`, `betaR_leftPath`,
  `betaL_rightInPath` are proved; the structure is named `MirrorSel`, with incoming-selector constancy added.
* **AUTO-29 (BD-G2).** `noLeak_hat` cannot be stated from `CmpCtx` and `hout` alone; it also needs the a.s. property
  `BeadGood (Zhat (shiftSeq ξ n))`. Proved instead: `noLeak_hat_of_barrier` with `hg`, with a.s. assemblies discharging `hg`.
* **AUTO-30 (prop41-design D4).** `μ.map f S ≤ μ (f⁻¹' S)` for an arbitrary `S` is false (Mathlib's `le_map_apply` goes the
  other way); consumers use measurable sets.
* **AUTO-31 (BALLDET-F, 2026-12-04).** The uniform ball-level determination `BallDet` (radius `R(r,ℓ)` uniform over walks) is
  false for clauses 1-2 because weights allow faces of unbounded left degree (a paper argument, not machine-checked). Lemma 4.5
  is re-routed to the pointwise determination (`lemma45_of_glue_loc`, from pointwise `h1`, `h2`; clause 3 by `glue3_det`), which
  is true; this unblocked `lemma_4_7`.
* **HGReindex / pinch finding (STATUS, 2026-12-04; internal only).** The planned internal route for `lemma_4_12` through
  `sliceG` on quadrant walks (HGReindex, with GBaseHat) is false: quadrant cut vertices lie on both rays, and the dual-connectivity
  `LeftFacesHalf` cannot cross the external corner at a pinch, so `sliceG` on quadrant walks loses faces. The frozen `sliceH`
  is the repaired barrier-difference region (R5, AUTO-23) and does contain the pinch faces, so there is no frozen defect; only the
  internal route is dead. The new route proves the transport directly through colour / closed-curve region characterisations
  plus the mirror, and gets `G ⟂ H` and `prop_1_8_v` from the side-determination package (SideMirror, `slices_determined`).

## 6. Pending anchors

`prop_1_8_v` (Prop 1.8 (v), L482, manifest `thm.prop_1_8_v.v2`) and `lemma_4_12` (Lemma 4.12, L2686-2688, manifest
`thm.lemma_4_12.v3`) are `DRAFT_SORRY`. As of 2026-12-04 the conditional forms `lemma_4_12_final` (hypotheses `hT`, `hS`) and
`prop_1_8_v_final` (hypothesis `hS`) are landed, with `hS` = `SideMirror` (quadrant side-class mirror, shared item) and `hT` =
`HTransport` in progress. Neither is claimed as proved. They will be sealed and audited like the others, and then the status
line, the two rows of §1 and this section are updated.

## 7. Reuse and provenance

`PROVENANCE.md` lists every vendored or adapted file. From the author's `~/directed-distance-ust` formalization (private repo
`ewaingwynne/directed-distance-ust` @ `49cf5c9`, same Mathlib pin, author's own code, namespaces renamed): the walk files
`Infrastructure/Walk/{IIDShift,StrongMarkov}` and the Brownian files `Infrastructure/Brownian/{Stopping,StrongMarkov,Rotation,
Schauder,SchauderCovariance,GaussianMax,GaussianLimit,LevyCiesielski,Wiener}` (the last with the frozen `IsBrownianRealOn`
structure inlined as a plain definition), used for Lemma 3.11. From DLQG1 (Apache-2.0, @ `5c4602b`): the narrow allowed import
set (`Infrastructure/DLQG1Imports.lean`, extended by AUTO-15 and AUTO-20); `Internal/CutGlue/SeparationCover.lean` is
rewritten from scratch on the general-face carrier following `PlanarPathCut*`, and `seam_reach_lifts` in
`Internal/CutGlue/SeamAcyclic.lean` is copied verbatim from `PlanarPathGlueBasePackage.lean` (AUTO-21), each with an attribution
header. DLQG1's `PlanarPathCut*`/`PlanarPathGlue*` modules are otherwise not importable (AUTO-21). Everything else is proved in this
project; no external axioms or citations in the Lean code (R0: no `sorry` in the final code).

## 8. How to check

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake exe cache get                      # Mathlib cache
CHECK_TRACKED=1 tools/check.sh          # gate: tracked build, module headers, ABI hashes, externals, quiver scan, forbidden constructs
python3 -I tools/check_results.py       # every fully qualified `BipolarBusemann.…` name in this file exists, standard axioms only
python3 -I tools/leanprobe.py axioms MODULE DECL   # axioms of one anchor
```

`lake build` builds every module under `BipolarBusemann/` by glob (there is no root aggregator, because it would import draft
anchors), so with the two drafts present use the `CHECK_TRACKED=1` form. Tags: `surface-v1`, `surface-v2`, `surface-v3`
(frozen surface), `depgraph-v1` (dependency graph, `DEPGRAPH.md`).
