# Interface for the last two anchors: `lemma_4_12` and `prop_1_8_v`

Status: design only. The Lean text in the Appendix is the verbatim probe `.lake/probes/rest/Interface.lean` (deleted afterwards): **0 errors, 12 `sorry` warnings**,
importing `Lemma412TMain, RigidCoreDoneMain, SliceSFMInside, Prop18QFinal, Lemma45DoneMeas, Lemma45SkelIndep, Lemma45SeedMain, MirrorClassMain, GeoQuad, SliceOuterHout, Lemma412TMirrorBall`
and the sealed anchors `Frozen.Anchors.lemma_4_7`, `Frozen.Anchors.prop_3_7`. Names live in `BipolarBusemann.Interface`; real files go to `Internal/Section4/` (`Lemma412H*`, `SideMirror*`, `RestAssembly*`).
**Proved inside the probe, no sorry:** `indepFun_of_sides`, `ae_shift0_of_tau1`, `hGH` (from N3, N4), `lemma_4_12_final`, `prop_1_8_v_final` (assemblies, conditional only on the named lemmas).
Oracle: `tools/ref/oracles/rest_oracle.py` (section (c)).

## 0. Findings that change the brief

1. **`lemma_4_7`, `thm_1_7_i/ii`, `prop_1_8_i/ii` are SEALED** (commits edc3cad, 49fa98f, a74c00d). Nothing is left for them: no item of part (a) except the two anchors below. `lemma_4_7 W xdp left` and `lemma_4_7 W.dual xdp (!left)` can be used directly (hard rule 4 no longer blocks them).
2. **No shift-`τ₁` strong-Markov argument is needed on the `G` side.** `G_{d+1}` is a function of the right side of `P_{x_0}` at shift `0` (`slices_determined`, `m = 0`), and that right side equals the right side of the quadrant `Zhat (shiftSeq ξ 0)` (`ae_qSide_right_eq_hat`, `k = 0`, `tauK_zero`). `τ₁` and the mirror enter only to show that `H` and `Y` are functions of the **left** side of the quadrant geodesic `P̂`.
3. **`HQuadCompare` is not used by `G ⟂ H` either.** The `H`-determination is proved for `sliceH ζ k` itself (half-plane form, as `HTransport`) at `τ₁`, then moved to shift `0` with `ae_shift0_of_tau1` (probe, proved: `map_shiftSeq_tau` + `zl_map_shift0`, for `Option MapWM`-valued a.e.-measurable functionals).
4. **`Y` needs no H-analogue of S17.1.** `qm_bus_ae` (committed) gives `bdPhi X (Zhat (shiftSeq ξ τ₁)) j = busLim(η)(j+1) - busLim(η)(1)`, `η = Ψ ξ`; and `ae_increment_eq_slice` at `W.dual` turns that into `sliceIncr` of `G^{q̄}_{i+1}(η)`, `i = 1..j`, which are functions of the right side of `P̄_{x_1}(η)` (`slices_determined` at `W.dual`, `m = 1`). One shared planar identity (`SideMirror`) then turns "right side of `P̄_{x_1}(η)`" into "mirror of the left side of `P̂` in `M̂_{τ₁,∞}(ξ)`".
5. **Single shared hard item: `SideMirror`** (class identity). It feeds `Y`, `H` and `G ⟂ H`. The other hard item is `HTransport` (`ae_mirrorSliceTimes`, the core).
6. The paper's proof of Prop 1.8(v)/Lemma 4.12 reads: `X|ℕ` determined by the paths `P_{x_k}` (lie weakly right of `P_{x_0}`), `Y` by `P_{y_k}` (weakly left), then prop_3_7. This is exactly the assembly; the work is making "determined by" a class-level statement for the frozen `qSideMap`.

## (a) Assemblies and new lemmas

### `lemma_4_12` (frozen conclusion)
`lemma_4_12_final W xdp left hT hS := lemma_4_12_of_parts W xdp left (lemma_4_7 W xdp left) (lemma_4_7 W.dual xdp (!left)) hT (hGH W xdp left hT hS)` (probed). Needs
* `hT : HTransport W xdp left` (`Lemma412Main.HTransport`, verbatim; theorem `hTransport`, section (b));
* `hS : SideMirror W xdp left` (theorem `sideMirror`, section (b)), used only through `hGH`.
`hGH` (probed, proved from N3, N4 and `indepFun_of_sides`):
* `ae_sliceG_right_fn` (N4, Sonnet, ~150 lines): `slices_determined W xdp left` at `m = 0` with `ae_qSide_right_eq_hat W xdp left` at `k = 0` (`tauK_zero` needs `hR_of_oscZ`, as in `ae_qGeod_hat` users).
* `ae_sliceH_left_fn` (N3, Sonnet, ~250 lines, conditional on `hT`, `hS`): at `τ₁`, `sliceH (shiftSeq ξ τ₁) (d+1) = (sliceG (!left) (shiftSeq (Ψ ξ) 0) (d+2)).map mirror` by `hT`; `= (ΦR^{dual} d (qSideMap (!left) false (shiftSeq (Ψ ξ) 0) 1)).map mirror` by `slices_determined W.dual xdp (!left)` at `m = 1` (a.s. statement moved along `coup_law`/`aemeasurable_Psi` as in `ae_sliceH_isSome_of_transport`); `= ΨH d (qSideMap left true (Zhat (shiftSeq ξ τ₁)) 0)` by `hS`, with `ΨH d o := (ΦR^{dual} d (o.map LocalMap.mirror)).map MapWM.mirror` (measurable: `LocalMap.measurable_mirror`, `MapWM.measurable_optionMap_mirror`). Then `ae_shift0_of_tau1` with `f = sliceH · (d+1)` (`aemeasurable_sliceH_lawN`) and `g = ΨH d ∘ qSideMap left true (Zhat ·) 0` (a.e. measurable: `aemeasurable_qSideMap_zero` composed with `Zhat`, under `lawN`). Note the two `τ₁` readings: `tau1Z ξ = ((tauK (shiftSeq ξ 0) 1).getD 0 : ℤ)`.
* `indepFun_of_sides` (proved): prop_3_7 at `μ = lawZ.map (Zhat ∘ shift 0)` (`zl_br1_isQuadrantLaw`) + `aemeasurable_qSideMap_zero`.

### `prop_1_8_v`
`prop_1_8_v_final W xdp X hX hBX Y hY hBY hS` (probed; `hS : SideMirror W xdp true`; the anchor is stated without `left`, take `left := true`; `hX`, `hY` unused) from
* `ae_busX_right_fn` (N2, Sonnet, ~250 lines, unconditional): `IsBusemann` gives `U 0 = 0`; `ae_increment_eq_slice W xdp true` gives `U k - U (k-1) = sliceIncr k G_k`; `G_{d+1} = ΦR d (qSideMap true false (shiftSeq ξ 0) 0)` (N4's input) `= ΦR d (qSideMap … (Zhat (shiftSeq ξ 0)) 0)`. `Θ o k := Σ_{i<k} sliceIncr (i+1) (ΦR i o)`.
* `ae_bdPhi_left_fn` (N1, Sonnet, ~300 lines, conditional on `hS`): `Θ o j := Σ_{i<j} sliceIncr (i+2) (ΦR^{dual} i (o.map LocalMap.mirror))`, a.s. at `τ₁` from `qm_bus_ae`, `ae_thm16 W.dual` (Busemann function `busLim`), `ae_increment_eq_slice W.dual xdp (!true)`, `slices_determined W.dual`, `hS`; moved to shift 0 by a `(ℕ → ℤ)`-valued version of `ae_shift0_of_tau1` (same proof, diagonal measurable; `measurable_bdPhi`).
* `ae_Y_eq_bdPhi` (committed) turns `Y` into `bdPhi X (Zhat (shiftSeq ξ 0))`.

## (b) `SideMirror` and `HTransport`

Notation: `η = Ψ ξ`; `ζ = shiftSeq ξ τ₁`, `ζ' = shiftSeq η 0`; `tauN ξ = (tauK (shiftSeq ξ 0) 1).getD 0`. `idTime ξ a e` is the plane time of the half-plane edge id `e` of `shiftSeq ξ a` (edges `lamId (shiftSeq ξ a) i ↦ a + i`), `quadTime ξ n e` that of the quadrant edge id (`λ̂_j ↦ n + jdict j`, the `hatEdgeId` dictionary), `sideTimes`, `sideRoot` the plane times of the closed side edge sets of `P̂`. `∃ I : MirrorPlaneIso ξ (Ψ ξ)` is always taken from `ae_mirrorWindows` (face map and `TmData` both ways).

### `SideMirror` (Fable, ~1500-2200 lines; the shared item)
`qSideMap (!left) xdp false (shiftSeq η 0) 1 = (qSideMap left xdp true (Zhat (shiftSeq ξ τ₁)) 0).map LocalMap.mirror`. Chain:
1. `ae_qSide_right_eq_hat W.dual (!left)`, `k = 1`, `n = τ̄₁` (coupling law): right side of `P̄_{x_1}(η)` = right side of the quadrant geodesic of `Zhat (shiftSeq η τ̄₁)`.
2. S4 `ae_qSide_quad_eq_planeSub`: a closed side of the quadrant geodesic is a plane sub-ball, `planeSubBall ξ (sideTimes …) ∅ (sideRoot …)`. Generalises `bh_hatMap`/`hatMapL_eq_planeSubBall_of_link` (`GeoMeasRoot`, `HLinkMain`) from `hatEdges` to a sub-edge-set: `ae_ball_hat` (quadrant → shift 0 ids) + the shift/plane embedding (`ksubDM_iff_embV`, `restrPartIso_of_embV`, `planeSubBall_hatEdges_exists`). Sonnet-sized if `planeSub_class_stable` is reused (~400 lines).
3. S2 `ae_mirrorGeod0`: `P̂ ↦ P̄` edge by edge (q-most ↔ q̄-most). Plane-level: XDP distance in `HalfPlane` between points of the quadrant is the plane distance (all directed paths from the quadrant stay in it: `hatEdges_tau_iff`, `reach_vtx_iff`) and the mirror preserves orientation (`pstep_vtx_iff`); the q-most clause is a statement about all other geodesics lying in `BetweenEdgesHalf`, transported by S3 below. **Risk spot**: either a mirror version of `geod_transport` (RigidCoreDone) or the region transport of S3 applied to the barrier clause; do the latter (one proof for S2 and S3).
4. S3 `ae_mirrorSideTimes`: `I.tm '' sideTimes ξ τ₁ left true = sideTimes η τ̄₁ (!left) false` and roots match. Faces: `MirrorFaceMap` (`fm`): left face of `t` ↔ right face of `I.tm t`; the dual BFS of `LeftFacesHalf` avoids the quadrant's external face; plane faces correspond to quadrant faces iff all their edges are in `hatEdges` (`geo_quad`: `I.tm '' hatEdges ξ τ₁ = hatEdges η τ̄₁`), so the external face of the quadrant corresponds to the plane faces with an edge outside, on both sides.
5. `planeSubBall_mirror` (committed) with `htm`, `htm'` from `ae_mirrorWindows`, then S4 on the `ξ` side.
Caveat (the HGReindex phenomenon): both sides are quadrant maps and are mirror-symmetric as frozen definitions, so the pinch defect does not enter here (the quadrant external face of `ξ` corresponds to that of `η`); this is why `SideMirror` is stated for the QUADRANT, never for `shiftSeq ξ τ₁`.

### `HTransport` (`Lemma412Main.HTransport`, verbatim): `sliceH (shiftSeq ξ τ₁) k = (sliceG (!left) (shiftSeq η 0) (k+1)).map MapWM.mirror`, a.s., `k ≥ 1`.
Route (class transport through the committed `sliceMap_mirror_of_mirrorRestrPartIso`, whose `hiso` is the only non-edge-set input):
* **H1** `ae_mirrorGeodY` (Fable with S2, ~800 lines): `P^q_{y_j}(ζ) ↦ P^{q̄}_{x_{j+1}}(ζ')` edge by edge (`qm_y_x_index`, `ae_qGeodY_hat`, `ae_qGeod_hat`, `I.betaV_betaR` for the boundary). Same technique as S2; `qGeodY` starts are interior vertices of `M_{τ₁,∞}`, which is why only the barrier-clause version of the region transport works.
* **H3** `ae_mirrorSliceTimes` (**core**, Fable, ~2000 lines): `θ' = θ` and the plane times of the edge set `sliceDSet ζ p q θ (regionH ζ p q)` are mapped by `I.tm` onto those of `sliceDSet ζ' p' q' θ (regionG ζ' p' q')`. Both regions are the faces strictly inside the closed curve `C = p[0,θ⁻) ∪ b ∪ q[0,θ)` (`b` = `β^V` edge `y_{k-1}→y_k`, resp. the LR edge `x_k → x_{k+1}`; `b ↦ b'` by `I.betaV_betaR`). G side: `ae_slice_region_colour` (`SliceSFMInside`, committed, colour 1 of a `SliceLate` frame). H side: a NEW colour characterisation (`SFM_H`): the frame of `SliceLate` assumes starts on the external face, which `y_j` are not; the repaired region `BetweenFacesHalf(p,B_p) \ BetweenFacesHalf(q,B_q)` equals the strip difference, and a strip `Between(p, β^V)` between two paths never touches the external face (its boundary is `p ∪ B`), so its dual BFS is purely planar. Transport of faces through `fm`; colour uniqueness on the connected stage restriction identifies the colourings. Do NOT go through `sliceG (Zhat …)` or `HGReindex` (false: pinch faces).
* **H4** `exists_mirrorRestrPartIso_tm` (Fable, ~600 lines, finite form of `planeSubBall_mirror`): the stage-level mirror partial isomorphism between the restrictions to the two edge sets that agrees with `I.tm` on edges. `planeSubBall_mirror`'s proof already builds the window isomorphism `ι` with `partIso_label_tm` and `window_sub_corr`; the half-plane stage `stageN (shiftSeq ξ a)` embeds in a window stage by `restrPartIso_of_embV`. Needed because `exists_mirrorRestrPartIso_of_ballOfSub_eq` gives an abstract `f` with no relation to `I.tm`.
* Assembly (`hTransport`, ~300 lines): `ofRel_ksubDM_mirror_congr`/`sliceMap_mirror_of_mirrorRestrPartIso` with `Rg := regionG ζ' p' q'` as the first slice (root `2 p' 0`), `o' ^^^ 1 = 2 p 0 + 1` the root of `sliceH`; then `MapWM.mirror_mirror`. `hreach`: finiteness of the slice edge set and connectedness of the side (as in `ae_exists_sideRadius`).
Alternative if H3 resists: prove only `H_k ⊆ left side of P̂` and the determination of `H` by `L` directly (mirror of `slices_determined`), which still needs `SFM_H`. Not recommended: ~2000 lines more and lemma_4_12's i.i.d. part still needs `HTransport`.

## (c) Risks and oracle

| item | true? | provable |
|---|---|---|
| `indepFun_of_sides`, `ae_shift0_of_tau1`, `hGH`, `lemma_4_12_final`, `prop_1_8_v_final` | proved in probe | done |
| N4 `ae_sliceG_right_fn`, N2 `ae_busX_right_fn` | 99% | 85% |
| N3 `ae_sliceH_left_fn`, N1 `ae_bdPhi_left_fn` (given hT, hS) | 97% | 80% (a.e. measurability of `qSideMap ∘ Zhat` under `lawN`; the `ℕ → ℤ` transfer) |
| S4 `ae_qSide_quad_eq_planeSub` | 90% | 60% |
| S3 `ae_mirrorSideTimes` | 90% | 50% (quadrant external face vs plane faces) |
| S2/H1 geodesic transport | 90% | 45% |
| H3 `ae_mirrorSliceTimes` (core) | oracle-supported (below), 90% | 35% (new `SFM_H`) |
| H4 `exists_mirrorRestrPartIso_tm` | 95% | 55% |
| `SideMirror`, `HTransport` overall | 90% | 35% / 30% |

**Oracle** (`rest_oracle.py`): plane windows `[-T,T]` of `ξ` (`geo_oracle.build`: `Mx`, mirror `Mm` = same edge ids, inverted rotation, so `I.tm` is the identity on edge ids). Half-plane maps `M_{τ₁,∞}(ξ)`, `M_{0,∞}(η)` are true restrictions (first-return rotation, `β^L` flagged missing, external face = merged face of everything removed). The frozen definitions are evaluated in them (`regionG = Right ∩ Left`, `regionH = Between(p,leftPath) \ Between(q,leftPath)`, slice edges = segments + all edges bounding region faces) with greedy q-most geodesics to the unique sink, LDP/SDP, `q ∈ {L,R}`, `k = 1..4`. Test: edge ids of `H^q_k(ξ at τ₁)` = edge ids of `G^{q̄}_{k+1}(η at 0)`, same `(θ⁻,θ)`, same geodesics `P_{y_{k-1}} = P̄_{x_k}`. Window artefacts: instance counted only if stable between `T1 = 150` and `T2 = 300` (as sets of `ξ`-times in `[-25,25]`), Sub213 roots valid, and no slice edge or geodesic edge touches the window's outer face (the unguarded run showed 9/1036 failures, all with the face left of `p_0` equal to the window outer face, `θ⁻` segments hugging the frontier; with the guard none).
Controls (all nonzero): `ctl_shift` (wrong index `H_k` vs `G_k`), `ctl_naive` (G-style region on the H side), `ctl_quad` (G computed inside the quadrant map: differs from the half-plane `G`, the HGReindex defect confirmed numerically).

**Oracle counts** (`python3 -I tools/ref/oracles/rest_oracle.py --law {A,B,C,F} --T1 150 --T2 300 --trials {1000,800,800,600} --seed {21,24,22,23} --K 4`; ldp/sdp x L/R): 12,800 window analyses; **2,385 stable instances `(window, kind, q, k)`, 2,385 PASS, 0 FAIL** (A 1267, B 171, C 12, F 935); 753 with a nonempty face region, 546 with `θ⁻, θ ≥ 1`; controls: `ctl_shift` differs 1,141/1,487, `ctl_naive` differs 1,244/2,385, `ctl_quad` differs 70/2,385 (A 18, B 2, F 50: quadrant-computed `G` loses pinch faces, confirming the HGReindex finding). Many windows are skipped (frontier guard, invalid roots, no unique sink): the evidence is modest for law C (12) and B (171). Not tested: `SideMirror` classes (infinite), colour characterisation itself; the oracle checks the edge-set content of H3 and the index shift.

## (d) Recommended split (one Fable, one Sonnet at a time)

* **Sonnet S-1 (start now, independent of the planar core):** `ae_sliceG_right_fn` (N4), `ae_busX_right_fn` (N2), then the conditional `ae_sliceH_left_fn` (N3) and `ae_bdPhi_left_fn` (N1) with `HTransport`/`SideMirror` as hypotheses (distinct names), plus the `(ℕ → ℤ)` version of `ae_shift0_of_tau1`. ~1000 lines; delivers `prop_1_8_v` and `lemma_4_12` modulo `hS`, `hT`. Then S4 `ae_qSide_quad_eq_planeSub`.
* **Fable F-1:** `SideMirror` (S2 + S3 + assembly), because `prop_1_8_v` needs only it. Then, same agent, H1 + `SFM_H` + H3 + H4 + `hTransport` (the `lemma_4_12` core). If budget forces a choice: `SideMirror` first (closes `prop_1_8_v` completely), `HTransport` second.
* Order: S-1 ‖ F-1(SideMirror) → S-1 conditional assemblies instantiate → F-1(HTransport) → seal `prop_1_8_v`, then `lemma_4_12`.

## Appendix: the probe (verbatim)
```lean
import BipolarBusemann.Internal.Section4.Lemma412TMain
import BipolarBusemann.Internal.Section4.RigidCoreDoneMain
import BipolarBusemann.Internal.Section4.SliceSFMInside
import BipolarBusemann.Internal.Section4.Prop18QFinal
import BipolarBusemann.Internal.Section4.Lemma45DoneMeas
import BipolarBusemann.Internal.Section4.Lemma45SkelIndep
import BipolarBusemann.Internal.Section4.Lemma45SeedMain
import BipolarBusemann.Internal.Section4.MirrorClassMain
import BipolarBusemann.Internal.Section4.GeoQuad
import BipolarBusemann.Internal.Section4.SliceOuterHout
import BipolarBusemann.Internal.Section4.Lemma412TMirrorBall
import BipolarBusemann.Frozen.Anchors.lemma_4_7
import BipolarBusemann.Frozen.Anchors.prop_3_7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Interface

/-! ## 0. Dictionaries (new, small) -/

/-- plane time of the edge id `e` of the half-plane map `M_{a,∞}(ξ)` (edges that are some `λ_{a+i}`; stubs: `none`) -/
noncomputable def idTime (ξ : ℤ → Step) (a : ℤ) (e : ℕ) : Option ℤ := by
  classical
  exact if h : ∃ i : ℕ, lamId (shiftSeq ξ a) i = e then some (a + (h.choose : ℤ)) else none

/-- plane time of the edge id `e` of the quadrant map `M(ẑ)`, `ẑ = Zhat (shiftSeq ξ n)` (`λ̂_j ↦ n + jdict j`) -/
noncomputable def quadTime (ξ : ℤ → Step) (n : ℕ) (e : ℕ) : Option ℤ := by
  classical
  exact if h : ∃ j : ℕ, lamId (Zhat (shiftSeq ξ (n : ℤ))) j = e then
    some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) h.choose : ℤ)) else none

/-- plane times of the edges of the closed side of the q-most geodesic `P̂` of the quadrant `M̂_{n,∞}(ξ)` -/
noncomputable def sideTimes (ξ : ℤ → Step) (n : ℕ) (left : Bool) (X : XDPKind) (side : Bool) : Set ℤ :=
  {t | ∃ p, qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 = some p ∧
    ∃ e ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range p) side, quadTime ξ n e = some t}

/-- plane time of the first edge of `P̂` -/
noncomputable def sideRoot (ξ : ℤ → Step) (n : ℕ) (left : Bool) (X : XDPKind) : ℤ :=
  match qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 with
  | some p => (quadTime ξ n (p 0)).getD 0
  | none => 0

/-- the face region of `sliceH` (verbatim from the frozen definition) -/
def regionH (ζ : ℕ → Step) (p q : ℕ → ℕ) : Set ℕ :=
  {f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
  {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) true}

/-- the face region of `sliceG` (verbatim) -/
def regionG (ζ : ℕ → Step) (p q : ℕ → ℕ) : Set ℕ :=
  RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)

/-- `τ₁` as a natural number -/
noncomputable def tauN (ξ : ℤ → Step) : ℕ := (tauK (shiftSeq ξ 0) 1).getD 0

/-! ## 1. Generic measure-theoretic glue (PROVED in the probe, no sorry) -/

theorem indepFun_of_sides (W : Weights) (xdp : XDPKind) (left : Bool)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (G : (ℤ → Step) → β) (H : (ℤ → Step) → γ)
    (φ : Option LocalMap → β) (ψ : Option LocalMap → γ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hG : ∀ᵐ ξ ∂W.lawZ, G ξ = φ (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0))
    (hH : ∀ᵐ ξ ∂W.lawZ, H ξ = ψ (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0)) :
    IndepFun G H W.lawZ := by
  have hA := zl_aemeasurable_Zhat_shift W
  have hq := zl_br1_isQuadrantLaw W
  have h37 := (prop_3_7 W _ hq xdp left).2
  have hLm := aemeasurable_qSideMap_zero W hq xdp left true
  have hRm := aemeasurable_qSideMap_zero W hq xdp left false
  have h1 : IndepFun (φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0)
      (ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) :=
    h37.symm.comp hφ hψ
  have h2 : IndepFun ((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0))
      ((ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) W.lawZ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map ((hφ.comp_aemeasurable hRm).comp_aemeasurable hA)
      ((hψ.comp_aemeasurable hLm).comp_aemeasurable hA)]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hφ.comp_aemeasurable hRm) (hψ.comp_aemeasurable hLm)] at h1
    have ha := hφ.comp_aemeasurable hRm
    have hb := hψ.comp_aemeasurable hLm
    have e1 : W.lawZ.map (fun ω => (((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) ω,
        ((ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) ∘ fun ξ => Zhat (shiftSeq ξ 0)) ω)) =
        (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)).map (fun z => ((φ ∘ fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) z,
          (ψ ∘ fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) z)) :=
      (AEMeasurable.map_map_of_aemeasurable (ha.prodMk hb) hA).symm
    rw [e1, h1, AEMeasurable.map_map_of_aemeasurable ha hA, AEMeasurable.map_map_of_aemeasurable hb hA]
  exact h2.congr (hG.mono fun ξ h => h.symm) (hH.mono fun ξ h => h.symm)

/-- an a.s. identity of a.e.-measurable `MapWM`-valued functionals of the one-sided walk, at the shift `τ₁`,
holds at the shift `0` (strong Markov, `map_shiftSeq_tau`) -/
theorem ae_shift0_of_tau1 (W : Weights) {f g : (ℕ → Step) → Option MapWM} (hf : AEMeasurable f W.lawN)
    (hg : AEMeasurable g W.lawN)
    (h : ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ (tau1Z ξ)) = g (shiftSeq ξ (tau1Z ξ))) :
    ∀ᵐ ξ ∂W.lawZ, f (shiftSeq ξ 0) = g (shiftSeq ξ 0) := by
  have hT := aemeasurable_shiftSeq_tau W
  have hmap : W.lawZ.map (fun ξ : ℤ → Step => shiftSeq ξ (tau1Z ξ)) = W.lawN := map_shiftSeq_tau W 1
  have h2 : ∀ᵐ ζ ∂W.lawN, f ζ = g ζ := by
    have := (ae_comp_iff_of_aemeasurable hT (f := fun ζ => (f ζ, g ζ))
      (by rw [hmap]; exact hf.prodMk hg) {p : Option MapWM × Option MapWM | p.1 = p.2} measurableSet_diagonal).1 h
    rwa [hmap] at this
  exact ae_of_ae_map zl_measurable_shift0.aemeasurable (by rw [zl_map_shift0]; exact h2)

/-! ## 2. The shared hard item: the side-class mirror identity -/

/-- **(S1) SideMirror.**  The right side of `P̄^{q̄}_{x_1}` in `M_{0,∞}(Ψ ξ)` is the mirror of the left side of
the q-most geodesic `P̂` of the quadrant `M̂_{τ₁,∞}(ξ)`. -/
def SideMirror (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, qSideMap (!left) xdp false (shiftSeq (Transport.Psi ξ) 0) 1 =
    (qSideMap left xdp true (Zhat (shiftSeq ξ (tau1Z ξ))) 0).map LocalMap.mirror

/-- (S2) q-most geodesics of the quadrants correspond: `P̂` (from `x̂_0` of `M̂_{τ₁,∞}(ξ)`) and `P̄_{x_1}(Ψ ξ)`
have the same edges with mirrored times, edge by edge. -/
theorem ae_mirrorGeod0 (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), ∃ p p' : ℕ → ℕ,
      qGeod left xdp (Zhat (shiftSeq ξ (tauN ξ : ℤ))) 0 = some p ∧
      qGeod (!left) xdp (Zhat (shiftSeq (Transport.Psi ξ) (tauN (Transport.Psi ξ) : ℤ))) 0 = some p' ∧
      ∀ i, ∃ t, quadTime ξ (tauN ξ) (p i) = some t ∧
        quadTime (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (p' i) = some (I.tm t) := by sorry

/-- (S3) the closed left side of `P̂` and the closed right side of `P̄` have mirrored plane edge times
(faces through `MirrorFaceMap`; the quadrant external face corresponds to the plane faces with an edge outside
the quadrant). -/
theorem ae_mirrorSideTimes (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ),
      I.tm '' sideTimes ξ (tauN ξ) left xdp true =
        sideTimes (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (!left) xdp false ∧
      I.tm (sideRoot ξ (tauN ξ) left xdp) = sideRoot (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (!left) xdp := by
  sorry

/-- (S4) the class of a closed side of the quadrant geodesic is a plane sub-ball (generalises `bh_hatMap`). -/
theorem ae_qSide_quad_eq_planeSub (W : Weights) (xdp : XDPKind) (left : Bool) (side : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, ∀ n : ℕ, tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left xdp side (Zhat (shiftSeq ξ (n : ℤ))) 0 =
        planeSubBall ξ (sideTimes ξ n left xdp side) ∅ (sideRoot ξ n left xdp) := by sorry

/-- `S1` from `S2, S3, S4`, `ae_qSide_right_eq_hat` (at `W.dual`) and `planeSubBall_mirror`
(assembly, prose in the plan). -/
theorem sideMirror (W : Weights) (xdp : XDPKind) (left : Bool) : SideMirror W xdp left := by sorry

/-! ## 3. Left-side determination of `Y`, of `H`; right-side determination of `X` -/

/-- (N1) `Y = bdPhi` is a function of the left side of `P̂` of the quadrant. -/
theorem ae_bdPhi_left_fn (W : Weights) (xdp : XDPKind) (left : Bool) (hS : SideMirror W xdp left) :
    ∃ Θ : Option LocalMap → ℕ → ℤ, Measurable Θ ∧ ∀ᵐ ξ ∂W.lawZ,
      bdPhi xdp (Zhat (shiftSeq ξ 0)) = Θ (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0) := by sorry

/-- (N2) any Busemann function along `{x_k}` is, on `ℕ`, a function of the right side of `P̂` at shift `0`. -/
theorem ae_busX_right_fn (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∃ Θ : Option LocalMap → ℕ → ℤ, Measurable Θ ∧ ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℕ, U k = Θ (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0) k := by sorry

/-- (N3) the slices `H_{d+1}` are functions of the left side of `P̂` of the quadrant (from `HTransport`,
`SideMirror`, `slices_determined` at `W.dual`). -/
theorem ae_sliceH_left_fn (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left)
    (hS : SideMirror W xdp left) :
    ∃ ΨH : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΨH d)) ∧ ∀ᵐ ξ ∂W.lawZ, ∀ d : ℕ,
      sliceH left xdp (shiftSeq ξ 0) (d + 1) = ΨH d (qSideMap left xdp true (Zhat (shiftSeq ξ 0)) 0) := by sorry

/-- (N4) the slices `G_{d+1}` are functions of the right side of `P̂` at shift `0`
(`slices_determined` at `m = 0` + `ae_qSide_right_eq_hat`). -/
theorem ae_sliceG_right_fn (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∃ ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦR d)) ∧ ∀ᵐ ξ ∂W.lawZ, ∀ d : ℕ,
      sliceG left xdp (shiftSeq ξ 0) (d + 1) = ΦR d (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0) := by sorry

/-! ## 4. Assemblies -/

/-- `G ⟂ H` (the last conjunct of `lemma_4_12`). -/
theorem hGH (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left) (hS : SideMirror W xdp left) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ := by
  obtain ⟨ΦR, hΦ, hG⟩ := ae_sliceG_right_fn W xdp left
  obtain ⟨ΨH, hΨ, hH⟩ := ae_sliceH_left_fn W xdp left hT hS
  refine indepFun_of_sides W xdp left _ _ (fun o (k : ℕ+) => ΦR ((k : ℕ) - 1) o) (fun o (k : ℕ+) => ΨH ((k : ℕ) - 1) o)
    (measurable_pi_iff.2 fun k => hΦ _) (measurable_pi_iff.2 fun k => hΨ _) ?_ ?_
  · filter_upwards [hG] with ξ h
    funext k
    have := h ((k : ℕ) - 1)
    have e : (((k : ℕ) - 1 : ℕ) : ℤ) + 1 = ((k : ℕ) : ℤ) := by have := k.pos; omega
    rwa [e] at this
  · filter_upwards [hH] with ξ h
    funext k
    have := h ((k : ℕ) - 1)
    rwa [Nat.sub_add_cancel k.pos] at this

/-- **`lemma_4_12`** from `lemma_4_7` (sealed), `HTransport`, `SideMirror` (the only two new planar theorems). -/
theorem lemma_4_12_final (W : Weights) (xdp : XDPKind) (left : Bool) (hT : HTransport W xdp left)
    (hS : SideMirror W xdp left) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧
      (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ :=
  lemma_4_12_of_parts W xdp left (lemma_4_7 W xdp left) (lemma_4_7 W.dual xdp (!left)) hT (hGH W xdp left hT hS)

/-- **`prop_1_8_v`** from the side determinations of `X|ℕ` and `Y`. -/
theorem prop_1_8_v_final (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hS : SideMirror W xdp true) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by
  obtain ⟨ΘY, hΘY, hY'⟩ := ae_bdPhi_left_fn W xdp true hS
  obtain ⟨ΘX, hΘX, hX'⟩ := ae_busX_right_fn W xdp true
  have hYb := ae_Y_eq_bdPhi W xdp Y hBY
  refine (indepFun_of_sides W xdp true (fun ξ (k : ℕ) => X ξ k) (fun ξ (k : ℕ) => Y ξ k) ΘX ΘY hΘX hΘY ?_ ?_).symm
  · filter_upwards [hBX, hX'] with ξ hb h
    funext k
    exact h (fun k => X ξ k) hb k
  · filter_upwards [hYb, hY'] with ξ h1 h2
    rw [h1, h2]

/-! ## 5. The `HTransport` route -/

/-- (H1) geodesic transport: the q-most geodesic from `y_j` of `M_{τ₁,∞}(ξ)` is mirrored, edge by edge, to the
q̄-most geodesic from `x_{j+1}` of `M_{0,∞}(Ψ ξ)`. -/
theorem ae_mirrorGeodY (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), ∀ j : ℕ, ∃ p p' : ℕ → ℕ,
      qGeodY left xdp (shiftSeq ξ (tau1Z ξ)) j = some p ∧
      qGeod (!left) xdp (shiftSeq (Transport.Psi ξ) 0) ((j : ℤ) + 1) = some p' ∧
      ∀ i, ∃ t, idTime ξ (tau1Z ξ) (p i) = some t ∧ idTime (Transport.Psi ξ) 0 (p' i) = some (I.tm t) := by sorry

/-- (H3) **the core**: the edge sets of the slices `H_k(ξ at τ₁)` and `G_{k+1}(Ψ ξ at 0)` have mirrored plane
times (and the coalescences agree).  `regionH`, `regionG` are the frozen face regions. -/
theorem ae_mirrorSliceTimes (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), ∀ (k : ℕ) (p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      1 ≤ k →
      qGeodY left xdp (shiftSeq ξ (tau1Z ξ)) (k - 1) = some p → qGeodY left xdp (shiftSeq ξ (tau1Z ξ)) k = some q →
      qGeod (!left) xdp (shiftSeq (Transport.Psi ξ) 0) (k : ℤ) = some p' →
      qGeod (!left) xdp (shiftSeq (Transport.Psi ξ) 0) ((k : ℤ) + 1) = some q' →
      coalescence? p q = some θ → coalescence? p' q' = some θ' →
      θ' = θ ∧ ∀ t : ℤ,
        ((∃ e ∈ sliceDSet (shiftSeq ξ (tau1Z ξ)) p q θ (regionH (shiftSeq ξ (tau1Z ξ)) p q),
            idTime ξ (tau1Z ξ) e = some t) ↔
          (∃ e' ∈ sliceDSet (shiftSeq (Transport.Psi ξ) 0) p' q' θ' (regionG (shiftSeq (Transport.Psi ξ) 0) p' q'),
            idTime (Transport.Psi ξ) 0 e' = some (I.tm t))) := by sorry

/-- (H4) a stage-level mirror partial isomorphism between side restrictions that agrees with the plane time
bijection `I.tm` on edges (the finite form of `planeSubBall_mirror`; its proof already builds the window
isomorphism `ι` with `partIso_label_tm`). -/
theorem exists_mirrorRestrPartIso_tm {ξ η : ℤ → Step} {I : MirrorPlaneIso ξ η}
    (hI : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j))
    (hI' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j))
    {a a' : ℤ} {D D' : Set ℕ} {e e' : ℕ}
    (hD : ∀ d ∈ D, ∃ t, idTime ξ a d = some t) (hD' : ∀ d ∈ D', ∃ t, idTime η a' d = some t)
    (hDD : ∀ t, (∃ d ∈ D, idTime ξ a d = some t) ↔ (∃ d' ∈ D', idTime η a' d' = some (I.tm t)))
    (he : idTime ξ a e = some ((idTime ξ a e).getD 0)) (he' : idTime η a' e' = some (I.tm ((idTime ξ a e).getD 0)))
    (r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso r (stageN (shiftSeq ξ a) k) (stageN (shiftSeq η a') k') D ∅ D' ∅ (2 * e) (2 * e') f ∧
      f (2 * e) = 2 * e' ∧
      ∀ d, d / 2 ∈ D → idTime η a' (f d / 2) = (idTime ξ a (d / 2)).map I.tm := by sorry

/-- **`HTransport`** (assembly: H1, H3 and the class transport `sliceMap_mirror_of_mirrorRestrPartIso`,
`ofRel_ksubDM_mirror_congr`, with H4 supplying `hiso`; prose in the plan). -/
theorem hTransport (W : Weights) (xdp : XDPKind) (left : Bool) : HTransport W xdp left := by sorry

end BipolarBusemann.Interface
```
