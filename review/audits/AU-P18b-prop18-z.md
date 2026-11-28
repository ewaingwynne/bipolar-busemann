# AU-P18b: audit of sealed anchors `prop_1_8_exists_z.v1` and `prop_1_8_law_z.v1` (Proposition 1.8, `{z_k}` and `Y_{-1} =ᵈ Y`)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-11-28. Baseline `2ac4754`.

## Verdict lines

### `BipolarBusemann.prop_1_8_exists_z`
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 1, STANDING 1, TYPING 0, RULED 0, EXCESS 0 (table in section 3)
INHABITATION: PASS (section 4)
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

### `BipolarBusemann.prop_1_8_law_z`
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 2, STANDING 1, TYPING 2, RULED 1, EXCESS 0 (table in section 3)
INHABITATION: PASS (compiled probe, section 4)
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

## 1. Pin

- Manifest: `thm.prop_1_8_exists_z.v1` and `thm.prop_1_8_law_z.v1`, both SEALED, range `paper.txt:L484-486`, approval M1-M2 (2026-11-26).
- `leanprobe abi` equals the manifest `abi_sha256`: exists_z `95b16fa5...eef2`, law_z `54ca5317...4029`.
- `git diff 2ac4754` of the two frozen files: exactly one line each, `by sorry` became `by exact BipolarBusemann.Internal.prop_1_8_{exists_z,law_z} ...`.
  `git status` of `Frozen/` shows no other change in this pair.
- `lake build BipolarBusemann.Frozen.Anchors.prop_1_8_{exists_z,law_z}`: success (the replayed build, long-line lint warnings only). No full build was run.
- `leanprobe axioms` for both: `[propext, Classical.choice, Quot.sound]`, `nonstandard: []`.
- `python3 -I tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.
- Shared definitions (`BusemannAlong`, `BusemannExistsAlong`, `Admissible`, `IsBusemann`, `HalfPlane`, `instQuiverHalfPlane`, `yVtx`, `shiftSeq`, `Weights.lawZ`)
  are bound to AU-P18a / AU-T16 / AU-T17 (bytes of these frozen files unchanged since the baseline: only the 13 seal lines differ in `git diff --stat`).
  New to this audit: `zVtx` (read in full).

## 2. Reconstruction and adversarial checks

Source (`paper.txt:L440-444`, L484-488, confirmed against the PDF text of `source/busemann.pdf`): `β_{-1}^V` is the leftmost directed path of `M_{0,∞}` from `x_{-1}`
to ∞, vertices labelled `{z_k}_{k∈ℤ≥0}` in directed order, `z_0 = x_{-1}`. "Similarly ... the Busemann function `Y_{-1} : ℤ≥0 → ℤ` of `M_{0,∞}` along `{z_k}`
almost surely exists in the sense of Definition 1.5. Furthermore `Y_{-1} =ᵈ Y`."

### Is `zVtx ζ k` the paper's `z_k`? Yes.

- `zVtx ζ k = (xWest ζ 1).bind fun v => leftVtxHalf ζ v k`. `yVtx ζ k = leftVtxHalf ζ (endId ζ 0 false) k`. So `z` and `y` use the same path constructor
  `leftVtxHalf`, which gives `u_0 = v`, `u_{k+1} =` head of the leftmost outgoing edge at `u_k` (AU-P18a section 2).
- `xk ζ k = if 0 < k then xEast ζ (k-1).toNat else xWest ζ (-k).toNat`. So `xk ζ (-1) = xWest ζ 1` (`-(-1)).toNat = 1`), and `xk ζ 0 = xWest ζ 0 = westVtx ζ 0 = endId ζ 0 false = λ_0^-`
  (`WestOut ζ 0` holds because the root edge leaves `λ_0^-`, so `Nat.count = 0` selects `t = 0`). `xWest ζ 1` is the second boundary vertex with an outgoing edge going west,
  that is `x_{-1}`, using the paper's convention (skipping chain vertices without outgoing edges, AUTO-3/S1-P8). `z_0 = x_{-1}` since `leftVtxHalf ζ v 0 = some v`.
- `none` if `x_{-1}` does not exist, or the path stops. Conjunct 1 of `exists_z` requires `zVtx ... = some _` on `K = ℤ≥0`, which makes the a.s. existence of every `z_k` part of the
  conclusion (AUTO-8). A constant-`none` reading cannot satisfy it.
- `toNat` on `K = Set.Ici 0` is exact for `k ≥ 0`; only `k ∈ K` is ever inspected (as in AU-P18a).

### `exists_z`: non-vacuous

Conjunct 1 is `BusemannExistsAlong`, the full Def 1.5 (admissible sequence plus unique Busemann function) along `z_k`. Conjunct 2 is the measurable version
(`Y₁ : (ℤ → Step) → ℕ → ℤ`, `Measurable Y₁`, a.s. `BusemannAlong`), a strengthening declared in the docstring and the same as for `exists_y`/`thm_1_6` (AUTO-5, AUTO-8).
Both XDP kinds are covered. Not vacuous.

### `law_z`: the equality in law is on the whole process

`IdentDistrib Y₁ Y W.lawZ W.lawZ` with `Y₁ Y : (ℤ → Step) → ℕ → ℤ`: `IdentDistrib f g μ ν` means `AEMeasurable f μ`, `AEMeasurable g ν` and `μ.map f = ν.map g`, as measures on the
codomain `ℕ → ℤ` with its product σ-algebra (compiled probe: `h.map_eq : W.lawZ.map Y₁ = W.lawZ.map Y` has this type). This is equality of the laws of the
whole process, hence of all finite-dimensional marginals. It is not marginal-only. The product σ-algebra on `ℕ → ℤ` (discrete on ℤ) is the standard one for sequences.
`hY`, `hY₁` give measurability (so `IdentDistrib` is not degenerate: the measurability clauses are discharged, not vacuously true).
Note that the proof of `IdentDistrib` produces `AEMeasurable` from `Measurable` (`bd_law_z`: `⟨hY₁.aemeasurable, hY.aemeasurable, _⟩`).

### `law_z` hypotheses: jointly satisfiable, no degenerate route

`hBY` is `BusemannAlong` along `y_k` and `hBY₁` is `BusemannAlong` along `z_k`, both under `W.lawZ`, with `Y`, `Y₁` measurable. Both are provided by conjunct 2 of the two
sealed `exists` anchors (section 4). `W.lawZ` is a probability measure (`instIsProbabilityMeasureLawZ`, probe), so "a.s." is not vacuous (`∀ᵐ` over the zero measure is impossible).
The conclusion is thus a real statement `Y_{-1} =ᵈ Y` about the actual Busemann functions (a.s. unique, so the laws of the measurable versions are determined).
Non-measurable functions are excluded by `hY`, `hY₁`; the binder is `Measurable`, not `AEMeasurable`, which is a harmless strengthening (a typing premise,
the paper speaks of random variables). `hBY` is the bare `BusemannAlong` (same remark F2 as AU-P18a: it omits the Def 1.5 (1) existence clause, making the theorem stronger).

## 3. Five-bin binder tables

### `prop_1_8_exists_z`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5), AUTO-7 |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |

SOURCE 1, STANDING 1, TYPING 0, RULED 0, EXCESS 0.

### `prop_1_8_law_z`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5), AUTO-7 |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |
| 3 | `Y : (ℤ → Step) → ℕ → ℤ` | TYPING | the Busemann function as a function of the walk and k (AUTO-8) |
| 4 | `hY : Measurable Y` | RULED | AUTO-5 / AUTO-8 (measurable version) |
| 5 | `hBY` (`BusemannAlong` along `y_k`) | SOURCE | "`Y`: the Busemann function along `{y_k}`"; AUTO-5 |
| 6 | `Y₁ : (ℤ → Step) → ℕ → ℤ` | TYPING | `Y_{-1}` |
| 7 | `hY₁ : Measurable Y₁` | RULED | AUTO-5 / AUTO-8 |
| 8 | `hBY₁` (`BusemannAlong` along `z_k`) | SOURCE | "`Y_{-1}`: the Busemann function along `{z_k}`"; AUTO-5 |

Counts: SOURCE 3 (`xdp`, `hBY`, `hBY₁`), STANDING 1, TYPING 2, RULED 2, EXCESS 0. (Rows 3 and 6 are TYPING; rows 4 and 7 are RULED. Row 5 and 8 are SOURCE.)
`BusemannAlong` expands to existence of the vertices and `IsBusemann`; no hidden admissible-sequence, cut-vertex, `HatCtx`, quadrant or finiteness premise.
No instance binders beyond those of the ambient definitions.

## 4. Inhabitation (compiled probe, deleted)

Transient file `.lake/probes/AU-P18b/P.lean`, compiled with `lake env lean`, no errors and no sorry:

```lean
example (W : Weights) (xdp : XDPKind) : True := by
  obtain ⟨Y, hY, hB⟩ := (prop_1_8_exists_y W xdp).2
  obtain ⟨Y₁, hY₁, hB₁⟩ := (prop_1_8_exists_z W xdp).2
  have h := prop_1_8_law_z W xdp Y hY hB Y₁ hY₁ hB₁
  have : AEMeasurable Y₁ W.lawZ := h.aemeasurable_fst
  trivial
```

This discharges every `law_z` hypothesis from the two sealed `exists` anchors (conjunct 2), for arbitrary `W xdp`. Further probes in the same file:
- an `example` at the independently written exact type of `law_z` whose body is `prop_1_8_law_z W xdp Y hY hBY Y₁ hY₁ hBY₁` (exact type match, includes the `yVtx`/`zVtx` binders);
- `h.map_eq : W.lawZ.map Y₁ = W.lawZ.map Y` (the law equality on `ℕ → ℤ`);
- `IsProbabilityMeasure W.lawZ` by `inferInstance`.

`Weights` is inhabited (AU-T16 section 4, `exampleWeights`), so the chain is realisable.

## 5. Seal

Only the proof body changed (`by sorry` to a one-line `by exact Internal....`, markers `FROZEN_ANCHOR_PROOF_BEGIN/END` intact); ABI hashes equal the manifest. `lake build`, `leanprobe axioms`,
`quiver_scan` as in section 1.

## 6. Provider sanity

- `Internal/Anchors/prop_1_8_exists_z.lean`: `prop18_z_unconditional W xdp` (a.s. `BusemannExistsAlong` and `BusemannAlong` along `z_k` with `busLimZ`), with
  `measurable_busLimZ_shift`; no extra hypothesis.
- `Internal/Section4/BdDictZ.lean`: `prop18_z_unconditional := ae_prop18_z_of_exists W X (ae_zVtx_isSome W)`. The conditional helper `ae_prop18_z_of_exists` (`Prop18YZ.lean`, distinct name,
  premise `hz : ∀ᵐ ξ, ∀ k, (zVtx ... k).isSome`) is discharged by `ae_zVtx_isSome W`, which is proved from `ae_lb_z W` and `ae_tauK_isSome W` (both only take `W : Weights`). Nothing is assumed.
- `Internal/Anchors/prop_1_8_law_z.lean` calls `Section4.bd_law_z` (`BdDictLaw.lean`). Read in full: `hf0` (a.s. `Y ξ = bdPhi X (Zhat (shiftSeq ξ 0))`, from `ae_y_vtx`, `ae_lb_y`,
  `bd_busemann_eq_phi`, which uses uniqueness of the Busemann function given the admissible sequence), `hf1` (a.s. `Y₁ ξ = bdPhi X (Zhat (shiftSeq ξ τ_{-1}))`, from `ae_hatCtx`, `ae_lb_z`, `ae_tauK_isSome`),
  then `law_hat_tau W (-1)` gives the equal laws of the two quadrant maps, and `map_map_of_aemeasurable` with `measurable_bdPhi`. All hypotheses on this route are theorem premises that take only `W`
  (`ae_*` lemmas) or come from `hBY`, `hBY₁`; no assumed hypothesis. The `(tauK ... (-1)).getD 0` is justified by `ae_tauK_isSome`.
- `grep -w 'sorry|admit|axiom'` over `Internal/Section4/BdDict*.lean`, `BdCore*.lean`, `Prop18*.lean` (my filter excluded comments): no hit. `BdCoreRoot*` and `BdDictFinal*` were ignored as instructed.
- Textual import crawl from the two `Internal/Anchors/prop_1_8_{exists_z,law_z}` modules (878 `BipolarBusemann` modules): frozen anchors in the closure are `exists_unique_quadrantLaw`,
  `lemma_2_13_submap`, `lemma_2_15_right`, `lemma_2_19_leftmost`, `lemma_2_19_rightmost`, `lemma_3_6`, `prop_2_11_exists`, `prop_2_11_limit`, `prop_2_11_limit_properties`.
  All are SEALED in the manifest. No DRAFT_SORRY anchor or provider is in the closure (the `prop_1_8_{i,ii,v}` DRAFT_SORRY anchors are not reached).
- Not done: I did not read every line of `BdCore*`/`BdDict*` (relied on build, `#print axioms` without `sorryAx`, the header and the line-level reading of `BdDictZ` and `BdDictLaw`).

## 7. Findings

1. No defect: no EXCESS binder, no quiver-carrier defect, no `sorryAx` or project axiom, no proof-body change other than the seal line.
2. Note (as F2 of AU-P18a): `hBY`, `hBY₁` use the bare `BusemannAlong`, which does not carry the Def 1.5 (1) existence of an admissible sequence, so `law_z` is stronger than printed
   (the existence conjunct of `exists_z` shows the premise is still satisfiable). `Measurable` rather than `AEMeasurable` on `Y`, `Y₁` is likewise a convention (AUTO-5/AUTO-8). No action.
3. Note: the `law_z` conclusion depends on `Y`, `Y₁` only through the a.s. class (uniqueness in Def 1.5), so it is independent of the measurable version chosen.
