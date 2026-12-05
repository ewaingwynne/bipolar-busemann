# AU-L47: audit of sealed anchors `lemma_4_7.v3`, `thm_1_7_i.v1`, `thm_1_7_ii.v1`, `prop_1_8_i.v1`, `prop_1_8_ii.v1`

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-12-04. Baseline `2ac4754` (tag `surface-v3`).

## Verdict lines

| Anchor | DECLARATION_FIDELITY | Five-bin | Inhabitation | SEAL | AXIOMS | STATUS |
|---|---|---|---|---|---|---|
| `BipolarBusemann.lemma_4_7` | PASS | S1 / ST1 / T1 / R0 / EXCESS 0 | PASS | PASS | PASS (`propext`, `Classical.choice`, `Quot.sound`) | PROVED |
| `BipolarBusemann.thm_1_7_i` | PASS | S2 / ST1 / T2 / R1 / EXCESS 0 | PASS | PASS | PASS | PROVED |
| `BipolarBusemann.thm_1_7_ii` | PASS | S2 / ST1 / T2 / R1 / EXCESS 0 | PASS | PASS | PASS | PROVED |
| `BipolarBusemann.prop_1_8_i` | PASS | S2 / ST1 / T2 / R1 / EXCESS 0 | PASS | PASS | PASS | PROVED |
| `BipolarBusemann.prop_1_8_ii` | PASS | S2 / ST1 / T2 / R1 / EXCESS 0 | PASS | PASS | PASS | PROVED |

(S = SOURCE, ST = STANDING, T = TYPING, R = RULED. Expanded tables in section 3.)

## 1. Pin

- Manifest ids, all state SEALED: `thm.lemma_4_7.v3` (L2495-2497, R6), `thm.thm_1_7_i.v1`, `thm.thm_1_7_ii.v1` (L399-415),
  `thm.prop_1_8_i.v1` (L445-452), `thm.prop_1_8_ii.v1` (L452). Revision `paper.txt sha256:fbd40995...`.
- `leanprobe abi` equals the manifest `abi_sha256` for all five: lemma_4_7 `c3322215...`, thm_1_7_i `822bac13...`, thm_1_7_ii `c959167d...`,
  prop_1_8_i `a13c11ee...`, prop_1_8_ii `47bfffc7...`.
- Seal: for each frozen file, `git diff 2ac4754 HEAD` is exactly one line, `by sorry` became `by exact BipolarBusemann.Internal.<name> ...`.
  I recomputed prefix/suffix hashes with the `tools/seal.py` slicing rule; all ten match the manifest.
- Build: `lake build` of the 5 `Internal.Anchors.*` and 5 `Frozen.Anchors.*` modules, success (lint warnings only). No full build was run.
- `leanprobe axioms` for all five: `[propext, Classical.choice, Quot.sound]`, `nonstandard: []`.
- `python3 -I tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.
- Shared definitions with unchanged bytes are bound to AU-T16, AU-T17, AU-P18a: `BusemannAlong`, `Admissible`, `IsBusemann`, `xk`, `yVtx`, `shiftSeq`,
  `Weights`, `lawZ`. New in this audit, read in full: `sliceG`, `sliceMap`, `qGeod`, `thetaX`, `coalescence?`, `IsQMostGeodesic`,
  `IsInfGeodesic`, `RightFacesHalf`, `LeftFacesHalf`, `faceSideHalf`, `FaceAdjHalf`, `BetweenEdgesHalf`, `MapWM`, the `Option MapWM` measurable space.

## 2. Reconstruction and adversarial checks

Sources: paper.txt L2455-2497 and PDF page 40 (rendered as an image: Figure 9, Definition 4.6, Lemma 4.7 match the transcript), Theorem 1.7 L399-415,
Proposition 1.8 L440-490.

### lemma_4_7

- **`sliceG` is the paper's `G^q_k`.** `sliceG left X ζ k` takes `p = P^q_{x_{k-1}}`, `q = P^q_{x_k}`, the smallest `θ = coalescence? p q`, and
  `sliceMap ζ p q θ (RightFacesHalf (range p) ∩ LeftFacesHalf (range q)) (2 * p 0)`.
  - Orientation: `x_{k-1}` is west of `x_k`, so the slice is right of `p` and left of `q`. This matches Figure 9 (`G^q_{-1}` lies between the orange paths from
    `x_{-2}` and `x_{-1}`, `G^q_4` is a single boundary edge).
  - Indices: `coalescence?` uses `p (t+θ.1) = q (t+θ.2)` for `t ≥ 0` on 0-indexed edge ids, which is (4.4) with `t ≥ 1` on 1-indexed edges. It takes the
    componentwise-least pair, `none` if no least pair exists. `sliceMap` takes the first `θ.1` edges of `p` and the first `θ.2` edges of `q`, that is
    `P[1, θ^-]` and `P[1, θ]`, plus all edges bounding the region faces. Missing boundary edges stay missing.
  - Face set: `faceSideHalf` returns `none` on the external face, and `FaceAdjHalf` only joins non-external faces across edges not in the path. So
    `RightFacesHalf` and `LeftFacesHalf` never cross the external face or the path, and the intersection of the right region of `p` with the left region of
    `q` is the bounded region between them. The tail after coalescence is excluded because it belongs to both paths and is never crossed. Neither set can
    leak around the boundary through the external face. The barrier clause of `IsQMostGeodesic` is implied for starts on the boundary, and `x_k` is on the
    boundary, so v3 is faithful here.
  - Root and external face: `2 * p 0` is the first edge of `P_{x_{k-1}}`, an edge of the slice (`θ^- ≥ 1`, AU-M1-defs I13, proved inside
    `ae_sliceG_isSome`). The marked external face is the face on its left, outside the slice (S4-Q1). A convention choice, as in AU-M1-defs F3, not a
    defect.
  - `pp.explicit` of `sliceG` (compiled): no carrier surprises, plain `Option.bind` chain.
- **`iIndepFun` over `ℤ`.** The family is `fun (k : ℤ) ξ => sliceG ...` into `Option MapWM`. The instance on `Option MapWM` is `⊤` (compiled:
  `(inferInstance : MeasurableSpace (Option MapWM)) = ⊤ := rfl`), and `MapWM` is countable (compiled `Countable MapWM`). So this is the full-family discrete
  independence of countably valued variables, equal to the paper's "independent". It is not pairwise independence. The domain carries the pi σ-algebra on
  `ℤ → Step` with the product-form law `W.lawZ`.
- **Stationarity.** Two `IdentDistrib` families: every `k ≥ 1` against `k = 1`, every `k ≤ 0` against `k = 0`. This is the paper's "all have the same law" for
  `k ≥ 1` and for `k ≤ 0`, as printed. Equality of laws is on a discrete countable target, so it is equality of the pmf. Pushforward AE-measurability is not
  an issue: the `IdentDistrib` structure demands it and the proof supplies it.
- **Coverage.** `left : Bool` and `xdp : XDPKind` are universally quantified, so both `q ∈ {L, R}` and both XDP kinds are covered.
- **First conjunct** (`∀ᵐ ξ, ∀ k, isSome`) rules out the constant-`none` implementation (AU-M1-defs I8). A compiled probe extracts a real `ξ` for all four
  `(left, xdp)` combinations with `isSome` for all `k`.

### thm_1_7_i, thm_1_7_ii

- `iIndepFun (fun (k : ℤ) ξ => X ξ k - X ξ (k-1))` is the paper's independence of `{X(k) - X(k-1)}_{k ∈ ℤ}` (Thm 1.7(i)). Values in `ℤ`, discrete.
- (ii): two `IdentDistrib` families, `k ≥ 1` against `X 1 - X 0`, and `k ≤ 0` against `X 0 - X (-1)`: both families as printed.
  "Stationary" is read as identically distributed (the paper's words for 1.7(ii) are "all have the same distribution").
- Hypotheses `hX : Measurable X`, `hB : ∀ᵐ ξ, BusemannAlong xdp univ ... (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)` are the measurable-version reading of "X is the Busemann
  function as in Theorem 1.6" (AUTO-5, AUTO-8, same shape as `thm_1_6` conjunct 2). Carrier: quiver scan 0 suspicious.

### prop_1_8_i, prop_1_8_ii

- Index set `ℕ+` is exactly `k ≥ 1`. `Y ξ ↑k - Y ξ (↑k - 1)`: the natural subtraction `↑k - 1` is exact since `↑k ≥ 1`
  (compiled `Nat.sub_add_cancel k.pos`). The (ii) comparison point `Y ξ 1 - Y ξ 0` is `k = 1`, consistent.
- (i) is `iIndepFun` over `ℕ+` (full family); (ii) is `∀ k : ℕ+, IdentDistrib ... (Y 1 - Y 0)`, as printed ("stationary", read as identically distributed, AUTO-5/S1-P7).
- `hB` is `BusemannAlong xdp (Ici 0) ... (fun k => yVtx ... k.toNat) (fun k => Y ξ k.1.toNat)`; the `toNat` coding is exact on `K = Ici 0` (AU-P18a).

## 3. Five-bin tables

`W : Weights` is STANDING (fields `ω, η, nonDiag, sum_left, sum_right, moment`, (1.3)-(1.5), AUTO-7). Instance binders are TYPING.

### lemma_4_7

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5) |
| 2 | `xdp : XDPKind` | TYPING | Lemma 4.7 "XDP ∈ {LDP, SDP}" (universally quantified, a plain variable) |
| 3 | `left : Bool` | TYPING | `q ∈ {L, R}` |

The lemma has no premise other than being stated for the setting of §4. The binders `xdp` and `left` are the source's own quantified symbols, so I count them
as one SOURCE (XDP choice) and one TYPING (q choice, the Bool coding of `{L, R}`): SOURCE 1, STANDING 1, TYPING 1, RULED 0, EXCESS 0. The conclusion carries
the first conjunct (a.s. `isSome`), a strengthening, F-D of AU-M1-anchors, AUTO-8.

### thm_1_7_i, thm_1_7_ii

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5) |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |
| 3 | `X : (ℤ → Step) → ℤ → ℤ` | TYPING | the Busemann function as a function of the walk (AUTO-8) |
| 4 | `hX : Measurable X` | RULED | AUTO-5/AUTO-8 (measurable version) |
| 5 | `hB : ∀ᵐ ξ, BusemannAlong …` | SOURCE | "X the Busemann function as in Theorem 1.6" |

SOURCE 2, STANDING 1, TYPING 2 (X, instances), RULED 1, EXCESS 0.

### prop_1_8_i, prop_1_8_ii

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5) |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |
| 3 | `Y : (ℤ → Step) → ℕ → ℤ` | TYPING | AUTO-8 |
| 4 | `hY : Measurable Y` | RULED | AUTO-5/AUTO-8 |
| 5 | `hB : ∀ᵐ ξ, BusemannAlong … (yVtx …)` | SOURCE | "Y the Busemann function of `M_{0,∞}` along `{y_k}`" |

SOURCE 2, STANDING 1, TYPING 2, RULED 1, EXCESS 0. `BusemannAlong` expands to the existence of the vertex sequence and `IsBusemann` (AU-T16, AU-P18a): no
hidden admissible-sequence, cut-vertex or `HatCtx` premise.

## 4. Inhabitation (compiled, sorry-free probe `.lake/probes/AU-L47/P1.lean`, deleted)

All elaborated with no error; `#print axioms lemma_4_7` printed `[propext, Classical.choice, Quot.sound]`.
- Exact-type `example` with an independently typed copy of the `lemma_4_7` statement, body `BipolarBusemann.lemma_4_7 W xdp left`.
- Real object: `exampleWeights` (`ConnectorExample`), `(lemma_4_7 exampleWeights xdp left).1.exists` gives a `ξ` with all slices `isSome`, for arbitrary
  `xdp`, `left`; a second probe combines `(ldp, true)` and `(sdp, false)`.
- `obtain ⟨X, hX, hB⟩ := (thm_1_6 W xdp).2` then `thm_1_7_i W xdp X hX hB` and `thm_1_7_ii W xdp X hX hB`, for arbitrary `W xdp`, and at
  `exampleWeights` for arbitrary `xdp`. This shows `hX`, `hB` are jointly satisfiable.
- `obtain ⟨Y, hY, hB⟩ := (prop_1_8_exists_y W xdp).2` then `prop_1_8_i`, `prop_1_8_ii`, same two instantiations.
- `hB` is not an a.s.-vacuous event: `hB.exists` gives a real `ξ` where `BusemannAlong` holds, for `X` (via `thm_1_6`) and `Y` (via `prop_1_8_exists_y`).
- Carriers: `(inferInstance : MeasurableSpace (Option MapWM)) = ⊤ := rfl`, `Countable MapWM`.

## 5. Provider sanity

- `Internal/Section4/Lemma47Prov.lean` (`lemma_4_7_main`, 93 lines): uses `slices_determined`, `ae_sliceG_isSome`, `lemma45`,
  `iIndepFun_of_indepFun_int_cuts` (DLQG1). Each is an unconditional theorem over `(W, xdp/X, left)` only, checked by signature:
  - `lemma45` (`Lemma45Done2`): `lemma45_of_glue_h1 … (H1Good left xdp) (h1good_ae …) (h1_of_good …)`, discharged.
  - `slices_determined` (`RigidCoreDoneMain`): `slices_determined_of_coresOn … (SliceGood5 left X) (ae_sliceGood5 …) …`, discharged.
  - `ae_sliceG_isSome` (`SliceOuterLate`): `ae_sliceG_isSome_of_restrData … (ae_sliceRestrData …)`, discharged.
  - The cut argument is correct: slices `G_j`, `j ≤ m`, are functions of the left side of `P_m`; `G_j`, `j ≥ m+1`, of the right side
    (`slices_determined`); sides are independent (Lemma 4.5); right sides for `k ≥ 0` and left sides for `k ≤ 0` are stationary, which gives the two
    `IdentDistrib` families via `k-1 ≥ 0` (right side of `P_{x_{k-1}}`) and `k ≤ 0` (left side of `P_{x_k}`).
- `Thm17iLengths.lean`: `thm_1_7_{i,ii}_of_lemma47` are conditional helpers (hypotheses `h47`, `hout`). On the anchors' chain both are applied to
  the sealed `BipolarBusemann.lemma_4_7 W xdp true` and to `ae_hout W xdp true` (`SliceOuterHout`, an unconditional `∀ᵐ` theorem whose statement is exactly
  the `hout` hypothesis, proved from `ae_sliceLate`). Term-level composition is in the anchor provider files; the anchors compile with clean axioms.
- `Prop18QFinal.lean`: `prop_1_8_{i,ii}_of_thm17` take `h17` (the statement of `thm_1_7_{i,ii}` at `W.dual`); the anchors supply
  `fun X hX hBX => BipolarBusemann.thm_1_7_i W.dual xdp X hX hBX` (the sealed anchor, not a hypothesis). `qm_law` (`Prop18QFinal`) is an unconditional
  theorem proved from `ae_Y_eq_bdPhi`, `law_hat_tau`, `qm_bus_ae`, `Transport.coup_law`. The `ae_thm16 W.dual xdp` input is the sealed `thm_1_6` chain.
- Non-vacuity lemmas for the Prop packages:

  | Package | File | a.s. lemma |
  |---|---|---|
  | `SliceGood5` | `RigidCoreGeod2Facts` | `ae_sliceGood5` |
  | `H1Good` | `BallDetH1CMain` | `h1good_ae` |
  | `H2Good` | `BallDetH2SFinal` | `h2good_ae` |
  | `Glue3Good` | `BallDetGlueH3Ae` | `glue3_ae` |
  | `ArcFacts` | `RigidCoreArcAeMain` | `ae_arcFacts` |
  | `QmEta` | `Prop18QCore` | `ae_qmEta` (and `ae_qmEta_psi` in `Prop18QMain`) |

  All are `∀ᵐ` over `W.lawZ` for arbitrary `W`, unconditional.
- Import closure: a textual crawl from the ten anchor and provider modules reaches 1223 `BipolarBusemann` modules. It contains neither `Frozen.Anchors.prop_1_8_v`,
  `Frozen.Anchors.lemma_4_12` nor their `Internal.Anchors.*` providers (the only two DRAFT_SORRY anchors in the manifest). No `sorry`, `admit` or
  `native_decide` token (outside block comments) in any module of the closure. `#print axioms` is clean for all five.

## 6. Findings

1. No defect. No EXCESS binder in any of the five anchors, no seal drift, no `sorryAx`, no carrier issue, all hypotheses satisfiable at the real objects.
2. Note: `thm_1_7_*` and `prop_1_8_*` use the bare `BusemannAlong` in `hB`; as in AU-T16, AU-T17 and AU-P18a this makes the results at most as strong as
   the paper's plus measurable-version strengthening, since existence of the admissible sequence is supplied by the provider (`thm_1_6`,
   `prop_1_8_exists_y`). No action.
3. Note: the marked external face of `sliceG` (`2 * p 0`) is a reading choice (S4-Q1, AU-M1-defs F3). It is a bijective relabelling of the paper's
   unmarked map, so independence and equality of laws are unaffected.
4. Note: I did not re-read the 20+ internal `RigidCore*`, `BallDet*`, `SliceOuter*` files line by line. I relied on signatures of the five named helpers,
   the `ae_` lemmas above, the full-build module graph, and clean axioms for all five anchors.
