# AU-LAST: audit of sealed anchors `prop_1_8_v.v2` and `lemma_4_12.v3`

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-12-04. I bind to AU-L47 and AU-P18a for the shared definitions whose bytes are unchanged.

## Verdict lines

### `BipolarBusemann.prop_1_8_v` (`thm.prop_1_8_v.v2`)
DECLARATION_FIDELITY: PASS
INHABITATION: PASS (compiled)
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

### `BipolarBusemann.lemma_4_12` (`thm.lemma_4_12.v3`)
DECLARATION_FIDELITY: PASS (one limit on the check, see finding F-1)
INHABITATION: PASS (compiled)
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

## 1. Pin and mechanical checks

- Manifest: both entries are state SEALED, with provider exports `BipolarBusemann.Internal.prop_1_8_v` and `BipolarBusemann.Internal.lemma_4_12`.
  - Source ranges are `paper.txt:L482` and `paper.txt:L2686-2688`.
  - Approvals: R5/AUTO-23 and R6.
- `leanprobe abi` matches the manifest `abi_sha256`:
  - prop_1_8_v: `163bce3d...d5ee`.
  - lemma_4_12: `e7482486...d626`.
- `tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json` printed `FROZEN-ANCHOR GUARD OK`.
- `git diff 2ac4754 HEAD -- BipolarBusemann/Frozen`: 20 files, 20 lines changed in total.
  - For both anchors the only changed line is `by sorry` becoming `by exact BipolarBusemann.Internal.<name> ...`.
  - The explicit argument lists equal the anchors' own binder names.
  - No definition file under `Frozen/` changed, so `sliceH`, `sliceG`, `qGeodY`, `yVtx` and the rest are byte-identical to the baseline.
- Build: `lake build BipolarBusemann.Frozen.Anchors.prop_1_8_v BipolarBusemann.Frozen.Anchors.lemma_4_12` succeeded (20740 jobs; long-line lint warnings only).
  - I did not run a whole-project `lake build`, because the brief says to run no full builds.
- `leanprobe axioms` gives `[propext, Classical.choice, Quot.sound]` and `nonstandard: []` for both anchors.
  - It gives the same for `hTransport` and `sideMirror`.
- `tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.
- Manifest census: 35 theorem anchors, all SEALED, and 269 definitions, all SEALED.
  - The string `DRAFT_SORRY` occurs 0 times.
  - No tracked `.lean` file contains a `sorry` token outside comments (grep).
  - **No DRAFT_SORRY theorem anchor remains.**

## 2. prop_1_8_v

### Source reconstruction (`paper.txt:L482`, PDF agrees)
Prop 1.8(v) says the Busemann function Y along `{y_k}_{k≥0}` is independent of the Busemann function `X|[0,∞)` of Theorem 1.6. A measurable-version convention applies (AUTO-5, R5, as in `thm_1_6` and `prop_1_8_exists_y`). The a.s.-Busemann hypotheses pin `X` and `Y` a.s. by uniqueness in `BusemannExists`.

### Five-bin table
| Binder | Bin | Citation |
|---|---|---|
| `W : Weights` | STANDING | standing assumptions (1.3)–(1.5), `paper.txt:L185-229` |
| `xdp : XDPKind` | SOURCE | XDP ∈ {LDP, SDP} |
| `X`, `hX : Measurable X` | RULED | AUTO-5: measurable version of the Thm 1.6 Busemann function |
| `hBX` (a.s. `BusemannAlong` along `xk`, `K = univ`) | SOURCE | "the Busemann function X of Theorem 1.6" |
| `Y`, `hY : Measurable Y` | RULED | AUTO-5, same convention |
| `hBY` (a.s. `BusemannAlong` along `yVtx`, `K = ℤ≥0`) | SOURCE | "the Busemann function Y of Prop 1.8" |

Counts: SOURCE 3, STANDING 1, TYPING 0, RULED 2 (4 binders), **EXCESS 0**. There are no instance binders and no project Prop bundles. `BusemannAlong` was audited in AU-T16 and AU-P18a, and I re-read it.

### Statement elaboration (`pp.explicit`)
- Conclusion: `@IndepFun (ℤ → Step) (ℕ → ℤ) (ℕ → ℤ) (pi Step) (pi ℤ) (pi ℤ) (fun ξ k => Y ξ k) (fun ξ k => X ξ ↑k) W.lawZ`.
  - `↑k` is `Nat.cast : ℕ → ℤ`, so the second process is `X|[0,∞)`.
  - The target σ-algebra is `MeasurableSpace.pi` on `ℕ → ℤ` with the discrete σ-algebra on `ℤ`. This is the cylinder σ-algebra.
  - `IndepFun` of `ℕ → ℤ`-valued maps is therefore independence of the two whole processes, which is the paper's claim. It is stronger than independence of any finite marginals, and equivalent to it by the π-system of cylinders.
- Measurability of the processes: Lean takes `Measurable X` and `Measurable Y` as hypotheses. With measurable processes, `IndepFun` is the correct notion.
- The index `k.toNat` on the `Y` side is exact on `K = Ici 0` (AU-P18a).
- The measure is `W.lawZ`, a probability measure (instance `instIsProbabilityMeasureLawZ`, and `inferInstance` works).

### Inhabitation and non-degeneracy (compiled; probe deleted)
- The exact-type example `example … := BipolarBusemann.prop_1_8_v W xdp X hX hBX Y hY hBY` at the independently written type compiles.
- Satisfiability for every `W xdp`:
  - `obtain ⟨X,hX,hBX⟩ := (thm_1_6 W xdp).2` and `obtain ⟨Y,hY,hBY⟩ := (prop_1_8_exists_y W xdp).2` provide all six hypotheses at once.
  - Then `prop_1_8_v` gives the conclusion, and the `∃ X Y, … ∧ IndepFun …` statement compiles.
- A concrete `W` exists: `BipolarBusemann.Internal.LocalLimit.ConnectorExample.exampleWeights : Weights` (`Nonempty Weights` compiles).
- Non-degeneracy: the same example conjoins `¬ ∃ c, (W.lawZ.map fun ξ => Y ξ 1).support = {c}` from `prop_1_8_iv`.
  - So `Y` is not a.s. constant, and independence is not an artefact of a trivial `Y`.
  - `thm_1_7_iv` gives the same for `X ξ 1`.
  - Both sides of the independence are non-degenerate.

### Provider
- `Internal/Anchors/prop_1_8_v.lean` is `prop_1_8_v_final W xdp X hX hBX Y hY hBY (sideMirror W xdp true)`.
- `prop_1_8_v_final` uses `ae_bdPhi_left_fn`, `ae_busX_right_fn`, `ae_Y_eq_bdPhi` and `indepFun_of_sides` (sealed `prop_3_7`).
- Its only extra premise is `SideMirror W xdp true`, which is discharged by the unconditional `sideMirror` (see §4).

## 3. lemma_4_12

### Source reconstruction (`paper.txt:L2676-2688`)
- Definition 4.11: `H^q_k` is the submap of `M_{0,∞}` of vertices, edges and faces lying between `P^q_{y_{k-1}}[1,θ_k^-]` and `P^q_{y_k}[1,θ_k]`, including the vertices and edges on those segments. Here `θ_k^-, θ_k` are the smallest numbers with `P_{y_{k-1}}(t+θ^-) = P_{y_k}(t+θ)` for `t ≥ 1` ((4.6)).
- Lemma 4.12: `{G^q_k}_{k≥1}` are i.i.d., `{H^q_k}_{k≥1}` are i.i.d., and the two families are independent.
- The "a.s. all slices are defined" conjunct is the AU-M1-anchors F-E strengthening.

### Five-bin table
Binders: `W : Weights` (STANDING), `xdp : XDPKind` (SOURCE), `left : Bool` (SOURCE, `q ∈ {L,R}`). Counts: SOURCE 2, STANDING 1, TYPING 0, RULED 0, **EXCESS 0**. No hypotheses beyond these.

### Elaboration of the four conjuncts (`pp.explicit` and exact-type compile)
- The `sliceG` and `sliceH` instances use `Option MapWM` with `instMeasurableSpaceOptionMapWM` on both sides of the `IndepFun`.
  - The σ-algebra on `ℕ+ → Option MapWM` is `MeasurableSpace.pi` over the `ℕ+` index.
  - The family indices are `ℕ+`, so `k ≥ 1`.
  - `sliceG … (↑(↑k : ℕ) : ℤ)` casts `ℕ → ℤ` correctly.
  - `IdentDistrib` is with respect to index 1.
- Conjunct 1 (a.s. defined): `∀ᵐ ξ, ∀ k : ℕ+, (sliceG …).isSome ∧ (sliceH …).isSome`, with the quantifier order a.s. outside `∀ k`. Compiled: `isSome` follows for `sliceH true ldp` at the example weights.
- Conjunct 2 (G i.i.d.): `iIndepFun` over `ℕ+` plus `IdentDistrib` to `G_1`.
- Conjunct 3 (H i.i.d.): same for `sliceH`.
- Conjunct 4 (G ⟂ H): `IndepFun` of the `ℕ+`-indexed processes in the pi σ-algebra, i.e. independence of the two whole families, which is the paper's "Furthermore".
- `iIndepFun` plus identical distributions is the right formalization of i.i.d.
- The a.s. `isSome` rules out the degenerate `none` readings. Both `qGeodFrom` and `coalescence?` return `none` outside the source domain, so any slice that did not exist would violate conjunct 1.

### `sliceH` against Definition 4.11
Reading of the frozen body:
- `qGeodY left X ζ j = (yVtx ζ j).bind (qGeodFrom left X)` is `P^q_{y_j}`, defined only through `∃!` of `IsQMostGeodesic`. `qGeodFrom` takes `some h.choose` only on `∃!`, so choice independence follows from uniqueness. Lemma 3.6 and Lemma 4.10 discharge the `∃!` a.s. (`ae_qmost_hat_tau`).
- Index shift: Lean paths are `p n = P(n+1)`. `coalescence?` takes the componentwise smallest `θ` with `p (t+θ.1) = q (t+θ.2)` for `t ≥ 0`, which is the paper's `θ_k^-, θ_k` for `t ≥ 1` shifted by one.
  - The edge set `{p t | t < θ.1} ∪ {q t | t < θ.2}` in `sliceMap` is `P_{y_{k-1}}[1,θ^-] ∪ P_{y_k}[1,θ]`, exactly.
- Face region `R`: `Between(p, β_{y_{k-1}}) \ Between(q, β_{y_k})`, where `Between(P, B) = BetweenFacesHalf ζ P B true`. These are the faces left of `P`, strictly right of the leftmost directed path `β` from `y_{k-1}` (resp. `y_k`), with seeds on the left of edges of `P` not in `B`.
  - `β_{y_{k-1}} = {e_k} ∪ β_{y_k}`, since `β^V` is the leftmost path from `x_0` and `y_k` is the head of the leftmost out-edge at `y_{k-1}` (`leftPathHalf` iterates `leftOutHalf`, matching `leftVtxHalf`).
  - The difference therefore contains exactly the faces bounded by `p`, the first edge `e_k` of `β_{y_{k-1}}`, and `q`. This includes the faces between `P_{y_{k-1}}` and the boundary edge `e_k`, which is the content of AUTO-23 and R5.
  - The tail cancels after coalescence, because `p` and `q` have the same tail and `β_{y_{k-1}}` and `β_{y_k}` have the same tail beyond `y_k`.
  - `sliceMap` then takes the edges bounding faces of `R` plus the finite segments, and `MapWM.ofRel` determines the class a.s. (`none` otherwise).
- External face: `o = 2 * p 0 + 1`, the right side of the first edge of `P_{y_{k-1}}`. The region `R` lies to the left of `p`, so this face is outside `R`, as for `sliceG`, which uses the left side `2 * p 0` because its region lies to the right.
- Pinch indices:
  - Here `y_k` or a quadrant cut vertex lies on both rays, so that `p` or `q` meets the barrier `β` again.
  - `BetweenFacesHalf` seeds only from edges of `P` not in `B`. A stretch where `P` follows `B` seeds nothing. Pockets enclosed after `P` leaves and returns to `B` are all reached, since adjacency is over the dual graph avoiding `P ∪ B` and the external face.
  - If `p` follows `β` (so `p 0 = e_k`), the first region contributes only the pockets after `p` leaves `β`.
  - If `P = B`, the region is empty (docstring).
  - So at a pinch the region splits into several pockets, and all are included. This is the intended "repaired" behaviour (AUTO-23, review `R5b-review-1`/`-2`).
  - Review R5b measured 1079/1079 agreement with the enclosed region on finite interior-tie cases, 83/83 on `h_check`, and emptiness in 837 degenerate cases. I did not re-run that Python (not in my brief).

### Inhabitation
There are no hypotheses beyond `W xdp left`. The exact-type example compiles at the independently written type. For concrete `W`, `exampleWeights` exists. A probe obtained `isSome` of `sliceH true ldp (shiftSeq ξ 0) k` a.s. from the anchor at `exampleWeights`.

### Provider
- `Internal/Anchors/lemma_4_12.lean` is `lemma_4_12_final W xdp left (hTransport W xdp left) (sideMirror W xdp left)`.
- `lemma_4_12_final` is built from `lemma_4_12_of_parts` with sealed `lemma_4_7 W` and `lemma_4_7 W.dual (!left)` (H is the mirror of `G_{k+1}` of the dual walk) plus `hGH` (sealed `prop_3_7` via `indepFun_of_sides`, `ae_sliceG_right_fn`, `ae_sliceH_left_fn`).

## 4. Provider chain: conditional helpers and Prop packages

- Conditional helpers on the chain:
  - `lemma_4_12_final` (needs `HTransport`, `SideMirror`), `hGH`, `prop_1_8_v_final` (needs `SideMirror`), and `ae_sliceH_left_fn` and `ae_bdPhi_left_fn` (need `HTransport`/`SideMirror`).
  - Their premises are discharged at the anchor by `hTransport W xdp left` and `sideMirror W xdp left`.
  - Both are compiled as unconditional: `∀ W xdp left, HTransport W xdp left` and `∀ W xdp left, SideMirror W xdp left`.
  - `#print axioms` for `hTransport` and `sideMirror` is the standard list.
- `hTransport` is proved by `filter_upwards` on the following a.s. lemmas, all present and unconditional (confirmed with `#check`; the file locations are in `Internal/Section4/`, `Internal/LocalLimit/ExhaustMain.lean` and `Internal/Transport/Coupling.lean`):
  - `ae_vertexExh`, `coup_iso` and `ae_qMirrorV`;
  - `ae_goodSeq_all`, `geodMirror`, `ae_qGeod_hat`, `ae_sideEdges_right_hat`, `ae_qmEta_psi`, `ae_qmost_hat_tau`;
  - `ae_planeReg`, `ae_planeReg_psi`, `ae_tauK_isSome`;
  - `ae_rightFaces_inter_leftFaces_empty`, `ae_nc`, `ae_rightFaces_mono`, `ae_sliceDSet_subset_side`, `ae_exists_sideRadius`, `ae_root_mem_sliceDSet`;
  - `ae_halfHat_tau`.
  - Their duals are transported with `tr`.
  - The antecedents `ballOfPlane ξ 0 = some x`, `MirrorPlaneIso`, and `TmData` are supplied at term level in `hTransport` through `ballOfPlane_eq_some_of_vertexExh`, `coup_iso` and `exists_mirrorPlaneIso_data`.
- Prop package → a.s. lemma:
  - `QMirror` → `ae_qMirror` (`SideMirrorRegion.lean:60`).
  - `QMirrorV` → `ae_qMirrorV` (`SideMirrorGeod.lean:427`).
  - `HalfHat` → `ae_halfHat_tau` (`HTransportHalf.lean:76`).
  - `SliceGood5` → `ae_sliceGood5` (`RigidCoreGeod2Facts.lean:114`).
  - `GeodMirror` → `geodMirror` (unconditional).
  - `QmEta` → `ae_qmEta_psi`.
  - `SideMirror` → `sideMirror`.
  - `HTransport` → `hTransport`.
  - Each package's non-vacuity lemma has the right quantifier shape, a.s. outside and instance data inside.
- The check is mechanical: both anchors are sorry-free with the standard axioms. With the term-level reading above, no conditional helper or Prop package is left undischarged.

## 5. Findings

- F-1 (limit on the check, not a failure):
  - I did not independently re-derive the planar-topology claim that `BetweenFacesHalf(p, β_{y_{k-1}}) \ BetweenFacesHalf(q, β_{y_k})` equals the geometric region of Definition 4.11 at every pinch configuration.
  - This rests on my reading of the barrier and seed logic above and on the R5b reviews' finite exhaustive checks (1079/1079 interior ties, 83/83 `h_check`, 837 empty degenerate cases).
  - I found no counterexample, and the construction (seeds exclude barrier edges, the tail cancels) is consistent at pinch indices.
- F-2 (documentation only):
  - AUTO-23's text in ERRATA still describes the earlier `CutFacesHalf` form for `sliceH`'s second region.
  - The frozen body, and the docstring in `Frozen/Quadrant/sliceH.lean`, use `¬ BetweenFacesHalf … true` for `q`, as R5b review 1 prescribed. The Lean is the authoritative object, and I consider it correct.
  - An orchestrator note in ERRATA is optional.
- F-3 (informational): `lake build` of the two anchor modules produced only the long-line linter warnings. All three build gates (check_frozen_anchors, axioms, quiver_scan) are clean.
- No EXCESS binder, no DRAFT_SORRY anchor, and no unconditional-failure item.

Transient probes (`.lake/probes/AU-LAST/`) were deleted. Only this file was written.
