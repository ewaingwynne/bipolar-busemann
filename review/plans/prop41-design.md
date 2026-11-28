# D-PROP41: Lean targets and packet split for Prop 4.1, GEO, II-3/II-4, LL-T6 and the §1/§4 assembly

Status: design only (no Lean under `BipolarBusemann/`). Every Lean statement in §3 was elaborated against the committed
modules in read-only probes (`.lake/probes/dprop41/P1..P5.lean`, deleted afterwards; log in Appendix A): all compile with only
`sorry` warnings. "Probed" means the statement elaborates; it does not mean it was proved or, for the new planar statements
(`geo_quad`, `geo_past`, `image_future`), machine-checked as true. Line estimates are +-40%.

## 0. Results in one screen

1. **Sixteen anchors, three gating classes.** The designs gated all of §4 on the reflection chain. That is not so:
   - **No GEO, no reflection (9 anchors):** `thm_1_6`, `thm_1_7_iii`, `thm_1_7_iv`, `prop_1_8_exists_y`, `prop_1_8_exists_z`,
     `prop_1_8_iii`, `prop_1_8_iv`, `prop_1_8_v`, `prop_1_8_law_z`. For `y_k`, `z_k` the Busemann function lives on the left
     boundary of ONE quadrant map and the cut vertices (Prop 3.3) give existence directly (§5, S3).
   - **Gated by `prop_4_1(a)` (GEO + strong Markov) (4 anchors):** `prop_4_1`, `lemma_4_7`, `thm_1_7_i`, `thm_1_7_ii`.
   - **Gated by GEO and a mirror transport (3 anchors):** `prop_1_8_i`, `prop_1_8_ii` (quiver-level transport only) and
     `lemma_4_12` (face/rotation-level transport).
2. **Three carriers, one bridge.** The committed §4 results are plane-level (`Vtx ξ`, times `ℤ`). The frozen anchors speak about
   `HalfPlane (shiftSeq ξ 0)`, and Prop 3.3/3.6/3.7 about `HalfPlane ζ̂` for the quadrant walk `ζ̂ = Zhat ζ`. None of the designs
   lists the half-plane/plane dictionary as a packet. It is the largest missing piece: **BH1/BH2 (about 2.6k lines)**; GEO, C3 and
   every B6-B12 packet need it (§2).
3. **The 5000-line "GEO" splits** into the deterministic plane statement (about 1.8k), the class transport CT (1.5k), BH2 and the
   past/future measurable functionals (1.4k). LL-T4 (done) already contains the plane isomorphism with faces.
4. **Packet split:** 28 packets, about **35k lines**, each at most about 1500. **Critical path about 14.5k lines** to `lemma_4_12`
   (12.5k to `thm_1_7_i`, about 5.3k beyond BR2 to `thm_1_6`). Two agents: about 18k elapsed. §6.
5. **No frozen definition needs to change.** Two findings to record: (a) the F7 hazard (a `Quiver` on a `ℕ`-valued id silently
   becoming the order category) recurs in every new `Internal` statement about distances (evidence in §7); recommend extending the
   gate. (b) `MapWM` has no `mirror`; `hatMap` and `hatMap'` roots are NOT exchanged by the mirror (consumers need `hatMapL`).
6. **Interface requests to running workers (§1.3):** B3F should export BR2 at id level (a quiver embedding, not only class
   equality); B5a(b) cannot use `ballOfSub_spec` (that lemma needs `BeadGood`, a quadrant-walk property).

## 1. State of play

### 1.1 Committed (grep of `Internal/{Section4,Transport,LocalLimit,Quadrant,Boundary}`)

| area | declarations used below | files |
|---|---|---|
| **B1** Lemma 4.3 | `lemma_4_3_exists`, `lemma_4_3_left` (`tauK (-k) = ladderT`), `lemma_4_3_right` (`tauK k = hitR`, `lrEntry`, `betaR ξ 0 k = some τ_k`), `lemma_4_3_stopping`, `hL_of_oscZ`, `hR_of_oscZ` | `Section4/Lemma43*` |
| **B2/B2b** Lemma 4.2, plane level | `section412` (S41.2: `betaV`, simplicity, `hatEdges`, `hatEdges'`, flags), `jordan_ae`, `lemma42_ae` (all `n` a.s.: vertices of `M̂` reachable inside `M̂`; no path from `λ_n^-` to `M̂' ∖ β_n`; `hatEdges ξ n = {t ≥ n : λ_t^- reachable}`), `ring_exists`, `betaL_segment`, `leftPathPlane_isSome`, `PAcyclic`, `bVtx/lVtx` | `Section4/{Beta*,Jordan*,Lemma42*}` |
| **B3** Lemma 4.13 (partial) | `lemma413_stage_ae` (finiteness and order of `N^R_k, N^L_k`, Properties 4 and part of 2), `IdxSet`, `ph`, `Zhat`, `jdict`, `Z_corner`, `partition_times`. The Fable worker B3F is finishing `β_0 ∋ Z`, `E(M̂) = S₁`, **BR2** `lemma413_BR2_ae` | `Section4/Lemma413*` (14 modules; I did not check which are committed) |
| **B4** BR1 | `zl_br1_isQuadrantLaw : IsQuadrantLaw W 0 (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0))`, `zl_map_shift0`, `zl_aemeasurable_Zhat_shift`, `BComb` | `Section4/{BComb,ZhatLaw*}` |
| **B5a** (running) | `ae_ballOfHalf_isSome` (uncommitted); brief `briefs/B5a-prop41-law.md`: (b), (c), (d) for all `n` | `Section4/Prop41Law*` |
| **LL-T1..T4** | `Transport.Psi`, `coup_law`, `coup_iso`, `aemeasurable_Psi`; `MirrorSel` (`tm`, `tm_zero`, four selector equations), `MirrorSel.{leftPath,rightPath,leftInPath,rightInPath,betaV_rightPath,betaR_leftPath,betaL_rightInPath}`; `MirrorPlaneIso` (`glue_iff`), `.vtx`, `.vtx_mk`, `.vtxHom_bijective`, `ae_mirrorPlaneIso`; `faceTimes`, `MirrorFaceMap` (`fm`, `faceLeft`, `faceRight`), `MirrorFaceMap.{leftFaces,rightFaces}` (`F.fm '' LeftFacesPlane ξ P = RightFacesPlane η (I.tm '' P)`), `ae_mirrorFaceMap`; `PartIso` calculus, `exists_window_partIso`, `TmData`, `exists_tm`, `exists_tmGood` | `Transport/*` (45 modules) |
| **LL-D1** | `measurable_ballOfSub`, `exists_measurable_ballOfSub` (hypothesis `BallSubStab`), `measurable_ballOfHalf`, EC lemma | `LocalLimit/Meas*` |
| **§2/§3 sealed** | `lemma_2_13_boundaries`, `lemma_2_13_submap` (as `Sub213`), `lemma_2_14`, `lemma_2_15_left/right`, `prop_2_11_limit_properties`, `lemma_2_18`, `lemma_2_19_*`, `prop_3_3`, `lemma_3_6`, `lemma_3_11`, `lemma_3_14`, `prop_3_7`, `exists_unique_quadrantLaw` | anchors |

### 1.2 Quadrant-map side (already used by the sealed anchors)
`lemma_3_6`: `∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesic left xdp ζ x p` (every vertex, after R5).
`prop_3_7`: the two sides `qSideMap left xdp true/false ζ 0` are independent. Both are about the walk `ζ̂`, not about `M̂`.

### 1.3 Interface requests to running workers (no new packet; orchestrator forwards)
- **B3F (BR2).** Besides `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))` (class equality), export the **id-level
  dictionary** its dart-bijection construction already contains: an embedding of the half-plane quiver of `Zhat ζ` into that of `ζ`
  with image the vertices of the hat edge set `{e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false}`, plus the face
  correspondence. Statement shape: `BR2Quiver` of §3.2. Without it, every Busemann/geodesic transfer (B6a, C3a, T6b) re-derives it.
- **B5a / generic `n`.** Please land `ae_all_shift` (a `ζ`-form lemma `∀ᵐ ζ ∂W.lawN, P ζ → ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, P (shiftSeq ξ n)`)
  and the BR2 `∀ n` version; B6a uses BR2 at the random time `τ_k`, so `n` must be universally quantified inside the a.s.
- **B5a (b).** `hatMap'` is not a quadrant walk, so `ballOfSub_spec` does not apply. Realistic routes: (i) BH2 below
  (`planeSubBall` exists once `ballOfPlane` exists and the face-closed edge set is determined locally); (ii) a direct
  local-finiteness argument for `M̂'`. Recommend deferring (b) to after BH2, or letting B5a land (c), (d) first.

## 2. Architecture decisions

**D1. Carriers.** `P = (Vtx ξ, times ℤ)`; `H_n = HalfPlane (shiftSeq ξ n)`; `Q = HalfPlane (Zhat ζ)`.
Bridges: `Q ↪ H_n` (BR2+), `H_n ↪ P` (BH1). All isomorphism-type statements go through `QEmb` (a fully faithful quiver embedding
surjective on non-isolated vertices; §3.7). `QEmb` is needed because `HalfPlane ζ` is a `def` equal to `ℕ`: it contains ids of
vertices never created, so a plain `≃` is false.

**D2. Three transport levels** (this is what makes the gating asymmetric):
- **Level Q (quiver only).** Distances, `IsBusemann`, `Admissible`. Needs: `geo_quad` (edge sets), `MirrorPlaneIso.vtxHom_bijective`,
  BH1, BR2+, `QEmb`. Gives `prop_1_8_i/ii`.
- **Level C (class of a submap).** `hatMap`, `hatMap'` classes in `LocalMap`. Needs BH2 and CT. Gives `prop_4_1(a)`.
- **Level F (faces, rotation).** `IsQMostGeodesic`, `coalescence?`, `sliceMap`. Needs `MirrorHalfIso` with faces and rotation (§3.7).
  Gives `lemma_4_12`.

**D3. Coupling form of the reflection, no recovery map.** The quadrant-level statement of Argument 4.9 is a coupling `π` of
`μ_W` and `μ_{W*}` (law of `(Zhat (shiftSeq ξ τ₁), Zhat (shiftSeq (Ψξ) τ̄₁))`), not a measurable map `Θ`. A map would need `W1/RC`
for the quadrant (forward recovery `Φ̂`). The coupling needs only the marginals (strong Markov, BR1, `coup_law`) and the a.s.
isomorphism. `W1` is still needed by B9a (the sides are functions of `M̂`), but not by anything in `prop_1_8`.

**D4. The a.s. transfer `τ → 0` is free.** For an arbitrary (non-measurable) event `E`, `(μ.map f) E ≤ μ (f⁻¹ E)`
(`Measure.le_map_apply`, needs `AEMeasurable f`). So "`∀ᵐ`, `P (shiftN τ ζ)`" gives "`∀ᵐ`, `P ζ`" (§3.6 `ae_zero_of_ae_tau`). Only the
*law* statements (independence, identical distribution) need measurability of the functionals.

**D5. No `M_{-∞,0}` as a map.** GEO is stated in σ-algebra form: `hatMap'` and `hatMap` at `τ₁` are measurable functions of
`(Ψξ)|(-∞,0]` and `(Ψξ)|[1,∞)` (§3.4). The past is never built as an object; its classes are limits of `stage η a (-a)`.

## 3. Lean targets

Conventions fixed by the committed code (AUTO-28): the mirror keeps `tail`, labels `(j, σ)`, `tm 0 = 0`;
`ι(β_n)` = rightmost path from `(tm n, false)`; `ι(β_n^R)` = leftmost path from `(tm n, true)`; `ι(β_n^L)` = rightmost in-path to
`(tm n, false)`. New names were grepped against `BipolarBusemann/` and DLQG1 (all free except `indep_past_future`, renamed here).
Standard header of every probe: `open BipolarBusemann.Internal.LocalLimit.Ball`, `noncomputable section`.

### 3.1 BH: the half-plane/plane dictionary (new packets BH1, BH2)

```lean
-- BH1: vertices.  `endId` ids of the half-plane map are the glue classes of the plane.
theorem bh_endId (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (k k' : ℕ) (σ σ' : Bool),
    endId (shiftSeq ξ n) k σ = endId (shiftSeq ξ n) k' σ' ↔ Glue ξ (n + k, σ) (n + k', σ')

/-- The plane quiver restricted to an edge set of times.  A type synonym: a second `Quiver (Vtx ξ)` would clash with `instQuiverVtx`. -/
def PlaneSubV (ξ : ℤ → Step) (_E : Set ℤ) : Type := Vtx ξ
instance (ξ : ℤ → Step) (E : Set ℤ) : Quiver (PlaneSubV ξ E) :=
  ⟨fun v w => {j : ℤ // j ∈ E ∧ (Quot.mk (Glue ξ) (j, false) : Vtx ξ) = v ∧ Quot.mk (Glue ξ) (j, true) = w}⟩

/-- BH1: the half-plane map `M_{n,∞}` is the plane map restricted to the times `≥ n`. -/
def HalfToPlane (W : Weights) : Prop := ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
  ∃ e : QEmb (HalfPlane (shiftSeq ξ n)) (PlaneSubV ξ {t | n ≤ t}),
    ∀ k : ℕ, ∀ σ : Bool, e.f (endId (shiftSeq ξ n) k σ) = (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ)
```
BH1 also carries the face dictionary: `faceSideHalf (shiftSeq ξ n) (lamId · k) σ = some f` iff the plane face on the same side of
`λ_{n+k}` is a face created at a time `> n`, with `f` the shifted index; otherwise (external in `M_{n,∞}`) `none`. Source:
`Sub213` (faces of `M_{n,∞}` are exactly `{j > n}`), `glue_mono`. Hard part: injectivity (`←` of `bh_endId`): vertices of `M_{n,∞}`
are not identified further in the plane. Route: `lemma_2_13_submap` gives the embedding of edge sets; vertex injectivity from
`lemma_2_13_boundaries` (`betaL`, `urTimes` lists) and the Lemma 2.7 stage monotonicity (`glue_mono` for `a' ≤ a`). About 1300 lines.

```lean
-- BH2: plane sub-map class (the plane analogue of `ballOfSub`) and the class bridge.
def planeSubBall (ξ : ℤ → Step) (E X : Set ℤ) (root : ℤ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ a in atBot, ∀ᶠ k in atTop,
    IsBallAtSub r (stage ξ a k) {e | ∃ t ∈ E, planeEdgeTime ξ a k e = some t}
      {e | ∃ t ∈ X, planeEdgeTime ξ a k e = some t} (2 * lamId (shiftSeq ξ a) (root - a).toNat) c

theorem bh_hatMap (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n
theorem bh_hatMap' (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    hatMap' (shiftSeq ξ n) = planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n)
```
Proof route: stage `stage ξ a k` contains the half-plane stage `stageN (shiftSeq ξ n) (k + a - n)` as the submap of the times `≥ n`
(LL-B1 `Emb`/`ShiftRel`, `Prop37ShiftStage`); the frozen `SideEdgesHalf ζ (betaEdgesHalf ζ) false` equals `hatEdges ξ n` shifted by
BH1's face dictionary and `Sub213`; flags: the stage's own missing flags are the `β_n^L` edges (`lemma_2_13_boundaries`, `ulTimes`).
Corollary (a.s. existence, useful for B5a(b)): `∀ᵐ, ∃ x, hatMap' (shiftSeq ξ n) = some x`. About 1300 lines.

### 3.2 BR2+ (interface from B3F)

```lean
def BR2Quiver (W : Weights) : Prop := ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
  ∃ e : QEmb (HalfPlane (Zhat (shiftSeq ξ n))) (HalfPlane (shiftSeq ξ n)),
    Set.range e.f = {v | ∃ k : ℕ, ∃ σ, endId (shiftSeq ξ n) k σ = v ∧ n + k ∈ hatEdges ξ n}
```
(probed). It composes with `HalfToPlane` to put `M̂_{n,∞}` in `PlaneSubV ξ (hatEdges ξ n)`.

### 3.3 II-3: the plane objects under `MirrorPlaneIso` (packet T3a, about 700 lines)

```lean
def betaRLSet (η : ℤ → Step) (m : ℤ) : Set ℤ := {t | ∃ k : ℕ+, rightInPathPlane η ((k : ℕ) - 1) (m, false) = some t}
def betaRVSet (η : ℤ → Step) (m : ℤ) : Set ℤ := {t | ∃ k : ℕ+, rightPathPlane η ((k : ℕ) - 1) (m, false) = some t}
def betaLRSet (η : ℤ → Step) (m : ℤ) : Set ℤ := {t | ∃ k : ℕ+, leftPathPlane η ((k : ℕ) - 1) (m, true) = some t}

theorem MirrorPlaneIso.image_betaLSet (I : MirrorPlaneIso ξ η) (n : ℤ) : I.tm '' betaLSet ξ n = betaRLSet η (I.tm n)
theorem MirrorPlaneIso.image_betaVSet (I : MirrorPlaneIso ξ η) (n : ℤ) : I.tm '' betaVSet ξ n = betaRVSet η (I.tm n)
theorem MirrorPlaneIso.image_betaRSet (I : MirrorPlaneIso ξ η) (n : ℤ) :
    I.tm '' {t | ∃ k : ℕ+, betaR ξ n k = some t} = betaLRSet η (I.tm n)
theorem MirrorFaceMap.image_hatFaces {I : MirrorPlaneIso ξ η} (F : MirrorFaceMap I) (hξ : VertexExh ξ) (n : ℤ) :
    F.fm '' RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) = LeftFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n))

/-- the mirrored time-order set: the edges of `η` that are the image of `{t ≥ n}` -/
def futureM (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | (t = m ∨ t ∈ betaLRSet η m) ∨ (t ∉ betaRLSet η m ∧
    ∃ j ∈ RightFacesPlane η (betaRLSet η m ∪ {m} ∪ betaLRSet η m), faceLeftOf η t = some j ∨ faceRightOf η t = some j)}
theorem MirrorPlaneIso.image_future (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I) (hξ : VertexExh ξ) (n : ℤ) (h : Sub213 ξ n) :
    I.tm '' {t | n ≤ t} = futureM η (I.tm n)
```
All probed. The first three are `Set.image` rewrites of the committed `betaL_rightInPath`, `betaV_rightPath`, `betaR_leftPath`
(`Set.ext`, `Option.map` bookkeeping). `image_hatFaces` is the committed `F.rightFaces` plus the first two. `image_future` is `Sub213`
(third item) pushed through `tm`, `F.leftFaces` and the adjacency symmetry. Vertices: `I.vtx_mk` on `(t, true)` gives
`ι(x_{k+1}) =` head of the `k`-th edge of the image path (cut vertices are handled in the quiver packet, §3.7).

### 3.4 GEO (II-6): the planar content S4-P4(d)

Notation: `tau1Z ξ : ℤ := ((tauK (shiftSeq ξ 0) 1).getD 0 : ℕ)` (`τ₁` of (4.2), junk off the a.s. event; `lemma_4_3_right` gives
`tauK = some n`, `betaR ξ 0 1 = some n`).
`hatMapL ζ` is `hatMap` rooted at the **leftmost** out-edge of the root vertex (probed):

```lean
def tau1Z (ξ : ℤ → Step) : ℤ := (((tauK (shiftSeq ξ 0) 1).getD 0 : ℕ) : ℤ)
def hatMapL (ζ : ℕ → Step) : Option LocalMap :=
  (leftOutHalf ζ (endId ζ 0 false)).bind fun e0 =>
    ballOfSub ζ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} ∅ e0

-- GEO-1 (rooting): ι(λ_{τ₁}) is the LEFTmost out-edge of x̄₁, and τ̄₁ is its rightmost out-edge.
theorem geo_root {I : MirrorPlaneIso ξ η} (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    leftOutPlane η 0 true = some (I.tm (tau1Z ξ)) ∧ rightOutPlane η 0 true = some (tau1Z η)
-- GEO-2 (quadrant): ι carries M̂_{τ₁,∞}(ξ) onto M̂_{τ̄₁,∞}(η)  [paper: ϕ(M̂_{τ₁,∞}) = M̂_{τ̄₁,∞}]
theorem geo_quad {I : MirrorPlaneIso ξ η} (F : MirrorFaceMap I) (hτ : …isSome) (hτ' : …isSome) :
    I.tm '' hatEdges ξ (tau1Z ξ) = hatEdges η (tau1Z η)
-- GEO-3 (past): M̂'_{τ₁,∞}(ξ) lies in the past of η, apart from the missing edges β̄_0^R
theorem geo_past {I : MirrorPlaneIso ξ η} (F : MirrorFaceMap I) (hτ : …isSome) :
    ∀ t ∈ hatEdges' ξ (tau1Z ξ), I.tm t ≤ 0 ∨ ∃ k : ℕ+, betaR η 0 k = some (I.tm t)
-- GEO-4 (class form, the output of CT):
theorem geo_class (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    hatMap (shiftSeq ξ (tau1Z ξ)) = (hatMapL (shiftSeq (Transport.Psi ξ) (tau1Z (Transport.Psi ξ)))).map LocalMap.mirror
-- GEO-5 (functional form, the form consumed by independence):
theorem geo_functional (W : Weights) :
    ∃ (G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap) (G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ᵐ ξ ∂W.lawZ, hatMap' (shiftSeq ξ (tau1Z ξ)) = G₁ (fun j : Set.Iic (0 : ℤ) => Transport.Psi ξ j) ∧
        hatMap (shiftSeq ξ (tau1Z ξ)) = G₂ (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j)
```
(all probed). Proof routes:
- **GEO-1** from `betaR_leftPath` at `n = 0` (`tm 0 = 0`): `(betaR ξ 0 1).map tm = leftPathPlane η 0 (0, true) = leftOutPlane η 0 true`
  and `betaR ξ 0 1 = some τ₁`; the second equation is `lemma_4_3_right` for `η`. Roughly 150 lines, no planar content.
- **GEO-2.** `Sub213` and `section412` at `n = τ₁`, `n = τ̄₁`; `image_betaVSet` gives `ι(β_{τ₁}) = betaRVSet η (tm τ₁)`; the identification
  `betaRVSet η (tm τ₁) = {betaR η 0 k}` is the statement that the rightmost path from the tail of the leftmost out-edge of `x̄₁`
  is the rightmost path from `x̄₁` (same vertex via `Glue (tm τ₁, false) (0, true)` and the first-step lemma
  `rightPathPlane_glue`). `image_hatFaces` and `image_future` turn `hatEdges ξ τ₁` into
  `{t ∈ futureM η (tm τ₁) | t ∈ betaR-path ∨ bordering RightFaces(...)}`; the planar claim is that this set is `hatEdges η τ̄₁`
  (left boundary `β̄_{τ̄₁}` ↔ image of `β_0^R(·)`; both are the region between the same two simple paths).
  **This is the one place the designs call S4-P4(d), with no Jordan theorem.** The tool is `jordan_ae` (committed: `LeftFacesPlane`
  and `RightFacesPlane` of `β^L ∪ β` are disjoint) plus the face-closure lemmas `FClosed`, `ring_const`, `ring_exists` of B2.
  Estimate 900 lines.
- **GEO-3.** Same ingredients; the edges bordering faces on the right of `ι(β^L_{τ₁}) ∪ ι(β_{τ₁})` have time `≤ 0` because the
  faces right of `pathTimes η 0` are `{j ≤ 0}` (`Sub213` for `η`), and `ι(β_{τ₁}) = β̄_0^R` are the only future edges. 600 lines.
- **GEO-4.** CT (§3.5) with `E := hatEdges ξ τ₁`, `X := ∅`, `root := τ₁`, the rooting lemma GEO-1, `bh_hatMap` for `ξ` at `τ₁`
  and for `η` at `τ̄₁`, and BR2 for `hatMap`. 300 lines glue.
- **GEO-5.** `G₂ := fun ω => (hatMapL (shiftSeq ω̃ (tau1Z ω̃))).map mirror` where `ω̃` extends `ω` by `east` on the other coordinates
  (`F₂ η` depends only on coordinates `≥ 1`: `shiftSeq` of `ω̃` reads `η (a+i+1)`, `a ≥ 0`). Measurability: `tau1Z` is a countable
  union over the values of the coordinate stopping time `τ₁` of `shiftSeq · 0` (`lemma_4_3_stopping`); `hatMapL` is a.e.
  measurable (D2); to get a *total* measurable `G₂`, take `exists_measurable_ballOfSub`'s representative `g` and glue by
  `hatMapL` on the a.s. set. For `G₁` the same with the past ball (§3.4.1).

#### 3.4.1 The past functional `G₁` (packet GEOm)
For `η`, the past map `M̄_{-∞,0}` has radius-`r` ball equal to that of the stage `stage η a (-a).toNat` (`m_{a,0}`) for `a ≪ 0`
(compare `ballOfPlane`, which also lets `k → ∞`). The region that GEO-3 identifies is the set of edges of `m_{a,0}` lying right of
`rightIn(x̄₁) ∪ {boundary edges UR}` (the `UR` boundary of `m_{a,0}` is `β̄_0^R` by `lemma_2_13_boundaries`: `urTimes = betaR`). Plan:
1. `ballPastSub η D X root := localOfRel (r c ↦ ∀ᶠ a atBot, IsBallAtSub r (stage η a (-a).toNat) D_a X_a root_a c)` (copy of `planeSubBall` with
   `k := (-a).toNat`).
2. Show `planeSubBall`-at-`ι(E)` and `ballPastSub` agree on a.s. sets contained in the past (`geo_past`; stage embedding `k ↦ ∞`).
3. Measurability: EC (LL-D1 pattern; `MeasKSub`, `MeasSub`) with the stage-level region `D_a` defined by face-closure inside the finite
   stage map, which depends only on `η|[a+1, 0]`; so the representative is a measurable function of `η|(-∞,0]`.
Estimated at 1400 lines with GEO-5.

### 3.5 CT: class transport of plane submaps (packet T3b, about 1500 lines)

```lean
theorem planeSubBall_mirror {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η) {x : LocalMap}
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) (tm : ℤ ≃ ℤ)
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (tm.symm j))
    (E X : Set ℤ) (root : ℤ) :
    planeSubBall η (tm '' E) (tm '' X) (tm root) = (planeSubBall ξ E X root).map LocalMap.mirror
```
(probed). It must use the window data (`TmData`), not only `MirrorPlaneIso`: the bare structure has no vertex rotation, and a
submap class depends on the rotation. Route: for the windows `(K, K', r, ι)` of `TmData`, restrict `PartIso (winRF ξ K).mirror (winRF η K') r ι`
to the dart set labelled in `E` (`dartLab`); `PartIso.rot` preserves first-return rotation on corresponding subsets, so the restricted
balls are mirror images (`RFMapOn.ballMirrorIso`); then the double eventually of `planeSubBall` is the same one as in `exists_tm`. New
lemma `PartIso.restrict`. The window datum is available a.s.: `exists_tmGood` and `ae_mirrorFaceMap` already produce
`MirrorPlaneIso` from `TmData`; a one-line packet-level corollary `ae_mirrorWindows` should export both `htm` and `htm'` for
`η = Psi ξ` (the existing `MirrorPlaneIso` forgets them; see the comment above `exists_mirrorFaceMap_of_tmData`).

### 3.6 LL-T6a, B5a, B5b: the independence assembly

B5a (running; statements are in `briefs/B5a-prop41-law.md`: (b), (c), (d) for all `n`). New generic lemmas (all probed):

```lean
-- II-8 (a.s. transfer, arbitrary events): D4
theorem ae_zero_of_ae_tau (W : Weights) {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ζ ∂W.lawN, τ ζ ≠ ⊤)
    (P : (ℕ → Step) → Prop) (h : ∀ᵐ ζ ∂W.lawN, P (shiftN (τ ζ).toNat ζ)) : ∀ᵐ ζ ∂W.lawN, P ζ
theorem map_shiftN_tau (W : Weights) {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ζ ∂W.lawN, τ ζ ≠ ⊤) :
    W.lawN.map (fun ζ => shiftN (τ ζ).toNat ζ) = W.lawN                       -- strong Markov: `strongMarkov_inter` with `A = univ`
-- coordinates `≤ 0` and `≥ 1` of an i.i.d. two-sided sequence
theorem indepFun_iic_ici (W : Weights) :
    IndepFun (fun (η : ℤ → Step) (j : Set.Iic (0 : ℤ)) => η j) (fun (η : ℤ → Step) (j : Set.Ici (1 : ℤ)) => η j) W.lawZ
-- the independence argument from GEO-5 and COUP (a)
theorem indep_of_geo (W : Weights) {Ψ : (ℤ → Step) → (ℤ → Step)} (hΨ : AEMeasurable Ψ W.lawZ) (hlaw : W.lawZ.map Ψ = W.dual.lawZ)
    {G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap} {G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) {A B : (ℤ → Step) → Option LocalMap}
    (hA : ∀ᵐ ξ ∂W.lawZ, A ξ = G₁ (fun j : Set.Iic (0 : ℤ) => Ψ ξ j))
    (hB : ∀ᵐ ξ ∂W.lawZ, B ξ = G₂ (fun j : Set.Ici (1 : ℤ) => Ψ ξ j)) : IndepFun A B W.lawZ
```
Then:

```lean
-- LL-T6a (independence at τ₁): `indep_of_geo` with `Ψ = Transport.Psi`, `coup_law`, `aemeasurable_Psi`, `geo_functional`
theorem indep_tau1 (W : Weights) :
    IndepFun (fun ξ => hatMap (shiftSeq ξ (tau1Z ξ))) (fun ξ => hatMap' (shiftSeq ξ (tau1Z ξ))) W.lawZ
-- B5b (S51.3): the pair at τ₁ has the law of the pair at 0 (strong Markov at the stopping time `τ₁` of `shiftSeq · 0`)
theorem law_pair_tau1 (W : Weights) :
    W.lawZ.map (fun ξ => (hatMap (shiftSeq ξ (tau1Z ξ)), hatMap' (shiftSeq ξ (tau1Z ξ)))) =
      W.lawZ.map (fun ξ => (hatMap (shiftSeq ξ 0), hatMap' (shiftSeq ξ 0)))
-- prop_4_1 (a): all n
theorem prop41_indep (W : Weights) (n : ℤ) :
    IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n)) (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) W.lawZ
```
(all probed). `indep_tau1 → prop41_indep`: `law_pair_tau1` needs `AEMeasurable` of both functionals (D2 or
`exists_measurable_ballOfSub` through `bh_hatMap`); `indepFun_iff_map_prod_eq_prod_map_map` then moves the product law across;
`n`-general by `measurePreserving` of `ξ ↦ ξ(n + ·)` (B5a's stationarity). The provider `Internal/Anchors/prop_4_1.lean` is the
conjunction of B5a (b, c, d) and `prop41_indep`.

**D2 (measurability of `hatMap`, `hatMap'`; about 900 lines, needs BH2).** Supply `BallSubStab` (`Internal/LocalLimit/MeasSub`) for
`D = hatEdges`-sets: stage approximations `Dk` = edges of `stageN ζ k` with tail reachable from the root inside the stage (Lemma 4.2
edge level: `hatEdges ξ n = {t ≥ n : λ_t^- reachable}`), and for `hatMap'` the face-closure of left faces inside the stage.

### 3.7 II-4: isomorphism invariance (packets QI, C3b, T6bF)

**II-4a, quiver level (packet QI, about 500 lines, generic).**

```lean
structure QEmb (V W : Type*) [Quiver V] [Quiver W] where
  f : V → W
  inj : Function.Injective f
  hom : ∀ a b : V, (a ⟶ b) ≃ (f a ⟶ f b)
  surj_inc : ∀ w : W, (∃ x, Nonempty (w ⟶ x) ∨ Nonempty (x ⟶ w)) → w ∈ Set.range f

theorem QEmb.dist (e : QEmb V W) (X : XDPKind) (a b : V) : X.dist (e.f a) (e.f b) = X.dist a b
theorem QEmb.isBusemann_iff (e : QEmb V W) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) :
    IsBusemann X K h0 (fun k => e.f (u k)) U ↔ IsBusemann X K h0 u U
-- also: Admissible, BusemannExists, BusemannAlong along a boundary sequence
```
(probed). `QEmb.dist`: a path from `f a` in `W` has only incident vertices, all in `range f` by `surj_inc`, and each edge lifts by `hom`.
`isBusemann_iff`: an admissible `w'` in `W` is eventually in `range f`; lift by `inj`. Note this is stated for ALL `a b`, no
incidence hypothesis, because paths from `f a` only visit incident vertices. **F7 caution: all instances are explicit arguments.**

**II-4b, faces (packet C3b/T6bF).** The data of an isomorphism of two half-plane maps that swaps left and right:

```lean
structure MirrorHalfIso (ζ ζ' : ℕ → Step) where
  ee vv ff : ℕ → ℕ                                    -- edges (also missing), vertices, faces
  ee_inj : Function.Injective ee  ; vv_inj : …  ; ff_inj : …
  ee_surj : ∀ e', (∃ v, edgeEnd ζ' e' false = some v) → ∃ e, ee e = e'
  vv_surj : ∀ v', (∃ e' σ, edgeEnd ζ' e' σ = some v') → ∃ v, vv v = v'
  active : ∀ e, IsActiveEdge ζ' (ee e) ↔ IsActiveEdge ζ e
  edgeEnd_eq : ∀ e σ, edgeEnd ζ' (ee e) σ = (edgeEnd ζ e σ).map vv
  leftOut : ∀ v, (leftOutHalf ζ v).map ee = rightOutHalf ζ' (vv v)
  rightOut : ∀ v, (rightOutHalf ζ v).map ee = leftOutHalf ζ' (vv v)
  face : ∀ e σ, (faceSideHalf ζ e σ).map ff = faceSideHalf ζ' (ee e) (!σ)
  leftBdy : ∀ i, (leftBdyVtx ζ i).map vv = eastVtx ζ' i
  eastBdy : ∀ i, (eastVtx ζ i).map vv = leftBdyVtx ζ' i

def MirrorHalfIso.toQEmb (I : MirrorHalfIso ζ ζ') : QEmb (HalfPlane ζ) (HalfPlane ζ')
theorem MirrorHalfIso.cutVertex (I : MirrorHalfIso ζ ζ') (v : ℕ) : CutVertex ζ v ↔ CutVertex ζ' (I.vv v)
theorem MirrorHalfIso.isQMostGeodesic (I : MirrorHalfIso ζ ζ') (left : Bool) (X : XDPKind) (x : ℕ) (p : ℕ → ℕ) :
    IsQMostGeodesic left X ζ x p ↔ IsQMostGeodesic (!left) X ζ' (I.vv x) (I.ee ∘ p)
theorem MirrorHalfIso.qGeodFrom (I : MirrorHalfIso ζ ζ') (left : Bool) (X : XDPKind) (x : ℕ) :
    qGeodFrom (!left) X ζ' (I.vv x) = (qGeodFrom left X ζ x).map (fun p => I.ee ∘ p)
theorem MirrorHalfIso.coalescence (I : MirrorHalfIso ζ ζ') (p q : ℕ → ℕ) : coalescence? (I.ee ∘ p) (I.ee ∘ q) = coalescence? p q
theorem MirrorHalfIso.sliceMap (I : MirrorHalfIso ζ ζ') (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) (o : ℕ) :
    sliceMap ζ' (I.ee ∘ p) (I.ee ∘ q) θ (I.ff '' R) (I.ee o) = (sliceMap ζ p q θ R o).map MapWM.mirror   -- `MapWM.mirror`: NEW
```
(probed with a placeholder `MapWM.mirror'`; `MapWM.mirror` does not exist, grep). Notes:
- `IsInfGeodesic` measures `X.dist` in the whole quiver `HalfPlane ζ`; the invariance of `IsQMostGeodesic` is therefore an
  iso of the **whole** half-plane maps (`D = univ`, including the missing boundary edges), not of a sub-quiver. This is why the
  coupling is between *quadrant* walks `Zhat`, where the half-plane map is the quadrant map.
- `IsQMostGeodesic`/`qGeodFrom`/`coalescence?` use only incidence, `leftOutHalf/rightOutHalf` and `faceSideHalf`; **no rotation
  data is needed**. `sliceMap` is a class of finite stage restrictions (`KSubDM`), so its invariance needs the vertex rotation:
  obtain it either by a window `PartIso` as in CT, or from the face-corner uniqueness (in a bipolar-oriented map every face meets
  a vertex in at most one corner, because the two boundary paths of a face are simple and share only source and sink; so the
  rotation at `v` is determined by the incidences of faces). The second is shorter but is a new planar lemma (about 400 lines,
  includes the external face); flagged **risk R-slice**.
- `MirrorHalfIso` is built from `geo_quad`, `MirrorPlaneIso.vtxHom_bijective`, `MirrorFaceMap`, `BH1` (faces) and `BR2+`.

**QM (coupling form).**

```lean
theorem qm_coupling (W : Weights) : ∃ π : Measure ((ℕ → Step) × (ℕ → Step)),
    π.map Prod.fst = W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) ∧
    π.map Prod.snd = W.dual.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) ∧
    ∀ᵐ p ∂π, ∃ I : MirrorHalfIso p.1 p.2, ∀ k : ℕ, (yVtx p.1 k).map I.vv = eastVtx p.2 k
```
(probed). `π := W.lawZ.map (fun ξ => (Zhat (shiftSeq ξ (tau1Z ξ)), Zhat (shiftSeq (Psi ξ) (tau1Z (Psi ξ)))))`. Marginals: strong Markov at `τ₁`
for `ξ` (`map_shiftN_tau`), `coup_law` plus strong Markov for `η`, and `zl_br1_isQuadrantLaw` for `W` and `W.dual`, `exists_unique_quadrantLaw`.
Isomorphism: `geo_quad`, BH1, BR2+, the vertex/quiver bijection of `I`; faces and rotation from `MirrorFaceMap`. A quiver-only version (`qm_quiver`, with
`QEmb` in place of `MirrorHalfIso`) needs only `MirrorPlaneIso`, `geo_quad`, BH1, BR2+ and is what `prop_1_8_i/ii` use.

### 3.8 Statements of the assembly cores (probed)

```lean
-- QB (quadrant Busemann): explicit functional (S16.7); the vertex ids are given as `HalfPlane ζ` EXPLICITLY (F7)
def busLim (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : ℤ :=
  open Classical in
  if h : ∃ c : ℤ, ∀ᶠ m in atTop, ∃ a b : ℕ, ∃ v, eastVtx ζ (m + 1) = some v ∧
      X.fin? (V := HalfPlane ζ) (xk ζ k |>.getD 0) v = some a ∧ X.fin? (V := HalfPlane ζ) (xk ζ 0 |>.getD 0) v = some b ∧ (a : ℤ) - b = c
  then h.choose else 0
-- (the `y`, `z` versions replace `xk ζ k`, `eastVtx` by `yVtx`, `zVtx`, `eastVtx`)
theorem admissible_east (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∃ u : ℤ → HalfPlane (shiftSeq ξ 0),
    (∀ k, xk (shiftSeq ξ 0) k = some (show ℕ from u k)) ∧ ∃ w : ℕ+ → HalfPlane (shiftSeq ξ 0), Admissible Set.univ u w     -- S16.5
theorem common_cuts (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ K : ℕ, Set.Infinite
    {v : ℕ | ∀ l : ℤ, -(K : ℤ) ≤ l → ∃ n : ℕ, tauK (shiftSeq ξ 0) l = some n ∧ CutVertex (Zhat (shiftSeq ξ n)) v}  -- S16.1-2
theorem law_hat_tau (W : Weights) (k : ℤ) :
    (W.lawZ.map fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ))) = W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)  -- S41.4
theorem lemma45 (W) (xdp) (left) (k : ℤ) :                                     -- B9a
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧ (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ)
theorem slices_determined (W) (xdp) (left) (k : ℤ) :                           -- B9b, class-level (C3b)
    ∃ (ΦL ΦR : ℤ → Option LocalMap → Option MapWM), (∀ j, Measurable (ΦL j)) ∧ (∀ j, Measurable (ΦR j)) ∧ ∀ᵐ ξ ∂W.lawZ,
      (∀ j, j ≤ k → sliceG left xdp (shiftSeq ξ 0) j = ΦL j (qSideMap left xdp true (shiftSeq ξ 0) k)) ∧
      (∀ j, k < j → sliceG left xdp (shiftSeq ξ 0) j = ΦR j (qSideMap left xdp false (shiftSeq ξ 0) k))
theorem thm17_iii_det (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k → ∃ e : ℕ,       -- (iii): the edge x_{k-1} → x_k
    IsActiveEdge (shiftSeq ξ 0) e ∧ edgeEnd (shiftSeq ξ 0) e false = xk (shiftSeq ξ 0) (k - 1) ∧ edgeEnd (shiftSeq ξ 0) e true = xk (shiftSeq ξ 0) k
```

## 4. Assembly routes

### 4.1 `thm_1_6` (B6a, QB1, QB2, B6b, B7)
1. **Setup (done / B3F / B5a).** `lemma_4_3_exists`, `tauK`, BR2 (`∀ n`), B5a (c, d).
2. **B6a.** (i) law of the quadrant at `τ_k`: `law_hat_tau` (strong Markov `map_shiftN_tau` for the coordinate stopping time `τ_k` of
   `shiftSeq · 0`, `lemma_4_3_stopping`; then BR1). (ii) containment: every directed path of `H_0` from `x_k`, `k ≥ 0`, lies in
   `hatEdges ξ τ_k ⊂ hatEdges ξ 0` (Lemma 4.2 at `n = τ_k`, `lemma42_ae` ∀ n, plus the containment `hatEdges ξ τ_k ⊆ hatEdges ξ 0` from
   `Sub213` at `0` and `τ_k`, `lemma_4_3_right`); for `k < 0` the same with `τ_k = T_{-k}` (`lemma_4_3_left`) and the common right
   boundary. (iii) quiver bridge `Q ↪ H_{τ_k} ↪ P` (BR2+, BH1). This also *is* the old B12 "quadrant-level restatement":
   nothing needs restating for all `W` because the black-box anchors are applied at `W.dual` directly.
3. **QB1 (new, quadrant-level, deterministic).** For a quadrant walk with `BeadGood`/cut vertices (Prop 3.3, `CutVertex`, bead chain
   `Structure*`): additivity `XDP(a, w) = XDP(a, c) + XDP(c, w)` through a cut vertex `c` for `w` beyond it (the G1/S36.5 lemmas,
   `Prop37XdpAdd`, `Prop37XdpCut`, are the model), finiteness, admissible sequences of right/left boundary vertices (S16.5, `admissible_east`),
   and the boundary-vertex lemma that `x_k` (right) and `y_k` (left) both reach `c`. Written for an arbitrary vertex sequence on the left or
   the right boundary of one quadrant map: **one module serves `thm_1_6` (right boundary of `M̂_{τ_{-K}}`), `y_k` and `z_k`**.
4. **QB2.** `busLim` above; `Measurable` via EC (D3 pattern; the distance in the infinite quiver is a monotone limit over stages, so each
   `fin?` is a measurable function of `ζ`); uniqueness: any `U` with `IsBusemann` and one admissible `w` equals `busLim` a.s. (S16.4/S17.0).
5. **B6b.** S16.1-S16.2: common cut vertices of `M̂_{τ_l}`, `l ≥ -K` (`common_cuts`): the right boundary of `M̂_{τ_l,∞}` is the common
   `{λ_{τ_l}} ∪ β^R`; every cut vertex of `M̂_{τ_{-K}}` is one of every `M̂_{τ_l}` (`β_{τ_l}` cannot cross `β_{τ_k}`, Lemma 4.2 + `section412`
   simplicity); for each `m` only finitely many vertices of `M̂_{τ_l}` are not disconnected from `x_l` by `v_m` (finite bead chain).
6. **B7.** `z = v_m` for `m` large; `X_K(k) := XDP(x_k, z) - XDP(x_0, z)`; consistency in `K`; conjunct 1 = `BusemannExistsAlong` (`∃! U` by
   S16.4 and one admissible `w`); conjunct 2 = `X ξ k := busLim xdp (shiftSeq ξ 0) k`, measurable by QB2.

### 4.2 `lemma_4_7`, `thm_1_7_i..iv` (C3a, B8a, B8b, C3b, W1, B9a, B9b, B10a, B10b)
- **C3a (comparison).** For `x ∈ {x_k}` (k ∈ ℤ), `{y_k}`, `{z_k}`: `IsQMostGeodesic left X ζ x p` for `ζ = shiftSeq ξ 0` iff the same for the quadrant
  walk `ẑ = Zhat (shiftSeq ξ n)` at the vertex corresponding by BR2+ (the faces of `M̂` are faces of `M_{0,∞}`, all geodesics from `x` lie
  in `M̂` by Lemma 4.2, and the barrier path `rightPathEdgesHalf ζ x` is a path of `M̂`). Then `lemma_3_6` (sealed) supplies existence and
  uniqueness in `M_{0,∞}`: Lemma 4.4 for `x_k` and **Lemma 4.10 for `y_k` without any reflection**.
- **B8a.** Suffix property (a suffix of the q-most geodesic from `x` is the q-most geodesic from any vertex on it), visiting the cut
  vertices, coalescence (4.4) and (4.6), smallest numbers (`thetaX isSome`, `coalescence? = some`).
- **B8b.** Lemma 4.8 (`X(k) - X(k-1) = θ_k - θ_k^-`) for `x` and its `y` analogue; `sliceG isSome` (class existence: `sliceMap` is determined
  by the finite union of faces; the class lemma CG0 of `maps-side-design.md`).
- **C3b.** The class-level determination `slices_determined` (§3.8): rigidity for half-plane submaps (a `LocalMap` equality of two
  side maps gives an isomorphism; reuse of `PartIso`/windows from LL-T4a/c) and the invariance of `qGeod`/`sliceG` under such isos when
  the geodesics lie in the side (C3 region comparison).
- **B9a (Lemma 4.5).** Skeleton at `τ_k`: past `σ(ξ|[0,τ_k])` ⟂ future (strong Markov, `map_shiftN_tau`, `strongMarkov_inter`);
  `M̂_{τ_k} ⟂ M̂'_{τ_k}` (`prop41_indep` at the law level via `law_pair_tau1`); `M̂^L ⟂ M̂^R` (sealed `prop_3_7` at `μ = law(Zhat ∘ shiftSeq · τ_k)` by
  BR1); the pair is a function of `M̂` (**W1/RC**: `Zhat = Φ̂ (ballOfHalf ·)`); then `M̊^L_{x_k}` is a function of the first, second and fourth, `M̊^R` of
  the third. Stationarity of `M̊^R` (`k ≥ 0`) and `M̊^L` (`k ≤ 0`) from `law_hat_tau`.
- **B9b (Lemma 4.7).** `{G_j}_{j ≤ k}` is a function of `M̊^L_{x_k}`, `{G_j}_{j > k}` of `M̊^R_{x_k}` (`slices_determined`); cut independence;
  `iIndepFun_of_indepFun_int_cuts` (DLQG1, allowed) gives `iIndepFun` over `ℤ`; identical laws from stationarity and the Zhat coupling.
  Provider of `lemma_4_7`.
- **B10a.** S17.0 uniqueness (any measurable `X` with `hB` equals `busLim` a.s.), S17.1 (the increment as a measurable function of the slice
  class: `rightLen - leftLen - [k ≥ 1]`, **unverified constant, one finite oracle needed**, §8), S17.2/S17.3 from `lemma_4_7`.
  Provider of `thm_1_7_i`, `thm_1_7_ii`.
- **`thm_1_7_iii`** (needs only B7): `thm17_iii_det` (the edge `x_{k-1} → x_k` is `β_0^R(k-1)` or `λ_0`, `lemma_4_3_right`) and one admissible
  sequence (`admissible_east`): `LDP(x_{k-1}, w) ≥ 1 + LDP(x_k, w)`, so `X(k) - X(k-1) ≤ -1`; SDP symmetric. About 400 lines, no slices.
- **B10b `thm_1_7_iv`.** `lemma_3_14` (sealed) on the first bead of the walk `Zhat` (a walk-level event: no class-level bead), `prop_4_1(d)` or BR1
  for the transfer, Lemma 4.2 edge level on `{firstBead = single edge}` and on `{D = d_i}`; the weights witness from (1.3), (1.4).

### 4.3 `prop_1_8_*` and `lemma_4_12` (B12a, B12b, B11, T6bQ, T6bF)
- **B12a (`prop_1_8_exists_y`, `exists_z`, `law_z`; no reflection).** QB1/QB2 for the **left boundary of one quadrant map**: the cut vertices of
  `M̂_{0,∞}` (resp. `M̂_{τ_{-1},∞}`, paths from `z_k` stay there by Lemma 4.2 and B6a containment) lie on `β_0` and on the right boundary, so
  additivity through a cut vertex gives existence (K = `Ici 0`, no common-cut-vertex-over-`l` argument is needed). `busLimY`/`busLimZ`;
  `law_z`: `Y ξ = busLimY (Zhat (shiftSeq ξ 0))` and `Y₁ ξ = busLimY (Zhat (shiftSeq ξ τ_{-1}))` a.s. by uniqueness and one admissible sequence (cut
  vertices), and the two quadrant walks have the same law (`law_hat_tau (-1)`); `IdentDistrib` through measurability of `busLimY`.
- **B12b (`prop_1_8_iii`, `iv`).** `iii`: the edge `y_{k-1} → y_k` of `β_0` and one admissible sequence, as for `thm_1_7_iii`. `iv`: the mirror bead
  computation: on `{D = single edge}` `y_1 = x_1` and `Y(1) = -1`; on `{D = d_i}` `Y(1) = a_i - 1 - max(a_i, b_i)` (LDP) or the SDP analogue; positive
  probability by `lemma_3_14`, `ν(1-b_i, a_i-1) > 0` from (1.3), (1.4). About 800 lines.
- **B11 (`prop_1_8_v`, no reflection, no `prop_4_1(a)`).** In `M̂_{0,∞} = M(Ẑ)`: `X|ℕ` is determined by the geodesics `P^q_{x_k}` (`k ≥ 0`, weakly right
  of `P^q_{x_0} = P^q_{y_0}`), `Y` by `P^q_{y_k}`; Lemma 4.8 and its `y` analogue (deterministic given `hBX`, `hBY`); sides of `P^q_{x_0}` independent by
  `prop_3_7` for `μ = law Zhat`; the class-level determination via C3b. About 1400 lines.
- **T6bQ (`prop_1_8_i`, `ii`).** `qm_quiver` (quiver-only coupling, needs `geo_quad`, BH1, BR2+, `QEmb`), then: `Y ξ` along `y_k` of `M̂_{0}(ξ)`
  has the law of `busLimY (ẑ)` for `ẑ ~ μ_W`; by the coupling `busLimY ẑ = busLimX' ẑ'` a.s. under `π` (QEmb preserves `IsBusemann`, the left boundary of `ẑ`
  goes to the right boundary of `ẑ'`), and `busLimX' ẑ'` is the Busemann function along the right boundary of the quadrant map of `W.dual`, whose
  increments are i.i.d. with the stated laws by the **sealed-later** `thm_1_7_i/ii` for `W.dual` (black box, applied at `W.dual`; the closure lemma of B6a
  turns the half-plane statement into the quadrant statement). Needs B10a first.
- **T6bF (`lemma_4_12`).** `MirrorHalfIso` from the same coupling; Lemma 4.10 existence from B8a/C3a (no reflection); `sliceH` is the `MapWM.mirror` of
  `sliceG (!left)` of the coupled walk (invariance theorems of §3.7), so `H_k` i.i.d. follows from `lemma_4_7` for `W.dual` (black box). `G` i.i.d. is
  `lemma_4_7` by precomposition with `ℕ+ → ℤ` (`iIndepFun` restriction, identical distribution for `k ≥ 1`); `G ⟂ H` is B11's side argument.
  Provider of `lemma_4_12`.

### 4.4 C3 (comparison and isomorphism bookkeeping), split
C3a (comparison of `H_0`, `M̂`, `Q`: §4.2), C3b (class determination and side rigidity, §3.8), `MirrorHalfIso` invariance (§3.7), slice class
transport (R-slice). In the old numbering these are the single 1800-line packet C3 (Fable candidate); the split sizes are in §6.

## 5. Shortcuts (ranked by schedule effect)

- **S1. Reflection is needed for only 7 of the 16 anchors** (`prop_4_1`, `lemma_4_7`, `thm_1_7_i/ii`, `prop_1_8_i/ii`, `lemma_4_12`). The other 9 never touch GEO,
  CT, `MirrorHalfIso` or LL-T6. Reason: `prop_1_8_exists_y/z` are the left-boundary analogue of Theorem 1.6 for ONE quadrant map (cut vertices on both
  boundaries), `iii`/`iv` are deterministic/bead computations, `v` uses `prop_3_7` on `M̂_{0,∞}` only, `law_z` is strong Markov at `τ_{-1}`. This removes LL-T6b (1600 lines)
  from the critical path of nine anchors and deletes the old packet B12 (1000 lines): its content is B6a's containment lemma plus B12a.
- **S2. Lemma 4.10 (q-most geodesics from `y_k`) is Lemma 3.6 + C3a**, not Argument 4.9. `y_k` are vertices of the quadrant map `M̂_{0,∞}`; `lemma_3_6` (sealed, every
  vertex) applies directly. (The paper uses reflection only because it stated Lemma 3.6 for the root.)
- **S3. `thm_1_7_iii` and `prop_1_8_iii` need only additivity and one admissible sequence.** About 400 lines each, available as soon as `thm_1_6` (resp. B12a) lands, not after B9.
- **S4. Coupling form of the reflection (D3)** removes the recovery map `Θ`, its measurability and `W1` from `prop_1_8_i/ii`; W1 stays for B9a only.
- **S5. Quiver-only transport for `prop_1_8_i/ii`** (no faces, no rotation, no CT, no slices): `geo_quad` + `MirrorPlaneIso.vtxHom_bijective` + `QEmb`.
  Face/rotation-level transport is needed only for `lemma_4_12` and CT only for `prop_4_1(a)`.
- **S6. Strong-Markov transfer of a.s. statements needs no measurability** (D4); the independence needs it only for the two LocalMap-valued functionals
  (D2).
- **S7. GEO independence in σ-algebra form on `Set.Iic 0 / Set.Ici 1` coordinates** (D5): no `M_{-∞,0}` object, no past KMSW definition; the only new class
  definition is the past ball in §3.4.1.
- **S8. `lemma_4_12` conjunct 2 is `lemma_4_7` by precomposition**; conjunct 4 (`G ⟂ H`) is B11's side argument.
- **S9. BR2 for all `n` is a one-line shift-invariance corollary** (`ae_all_shift`), not part of B3F.
- **S10 (not a shortcut, a warning).** The old plan gave LL-T5 (GEO) 5000 lines. With LL-T4 (done) the deterministic GEO core is about 1800; the
  rest is BH (2600), CT (1500) and GEOm (1400). The total is similar (~7.3k) but BH1 is unscheduled in every earlier design.

## 6. Packets

Lines are Lean lines (±40%). `Needs` lists packets or committed results. Fable only after a failed Sonnet attempt (one at a time).

| id | content | needs | lines | feeds |
|---|---|---|---|---|
| **BH1** | `bh_endId`, vertices, edges, faces, `HalfToPlane` | `lemma_2_13_*` (sealed), `section412`, `glue_mono` | 1300 | all |
| **BH2** | `planeSubBall`, `bh_hatMap`, `bh_hatMap'`, a.s. existence | BH1, `lemma42_ae` | 1300 | D2, CT, B5a(b) |
| **D2** | measurability of `hatMap`, `hatMap'` (`BallSubStab`) | BH2, B5a | 900 | T6a |
| **QI** | `QEmb`, `dist`, `isBusemann_iff`, `Admissible`/`BusemannExists` (generic) | none | 500 | B6a, T6bQ |
| **T3a** | II-3 sets, faces, time order (`image_*`, `futureM`) | LL-T4 | 700 | GEO-D |
| **T3b** | CT: `PartIso.restrict`, `planeSubBall_mirror`, `ae_mirrorWindows` | BH2, T3a, LL-T4 | 1500 | GEOm |
| **GEO-D** | `geo_root`, `geo_quad`, `geo_past`; **finite oracle first** | T3a, BH1, `jordan_ae`, `lemma42_ae` | 1800 | GEOm, T6bQ |
| **GEOm** | `geo_class`, past ball, `geo_functional` | T3b, GEO-D, D2 | 1400 | T6a |
| **T6a** | `indepFun_iic_ici`, `indep_of_geo`, `indep_tau1`, `law_pair_tau1`, `prop41_indep`; provider `prop_4_1` | GEOm, B5a, `StrongMarkov` | 900 | B9a |
| **B6a** | `law_hat_tau`, `ae_zero_of_ae_tau`, containment, BR2 at `τ_k`, B1 closure | BR2/BR2+, BH1, B5a, QI | 1400 | B6b, B12a |
| **QB1** | additivity through cut vertices, admissible sequences (any boundary) | `prop_3_3`, `Quadrant/Structure*` | 1300 | B6b, B12a |
| **QB2** | `busLim`, measurability, uniqueness | QB1 | 1000 | B7, B10a, B12a |
| **B6b** | S16.1-S16.2 common cut vertices, finite complements | B6a, QB1 | 1300 | B7, B8a |
| **B7** | `thm_1_6` assembly (S16.3-S16.7); provider | B6b, QB2 | 1300 | B8b, `thm_1_7_iii` |
| **C3a** | comparison `H_0` / `M̂` / `Q` of `IsQMostGeodesic`, sides | BH1, BR2+, `lemma_3_6` | 1500 | B8a, B11 |
| **B8a** | Lemma 4.4/4.10, suffix property, coalescence | C3a, B6b | 1500 | B8b |
| **B8b** | Lemma 4.8 (`x`, `y`), `thetaX`, `sliceG isSome`, CG0 | B8a, B7 | 1300 | B9b, B11 |
| **C3b** | class determination (`slices_determined`), side rigidity; Fable candidate | C3a, LL-T4a/c | 1800 | B9b, B11, T6bF |
| **W1** | RC recovery for the quadrant (`Φ̂`) | LL-T1/T2, BR2 | 700 | B9a |
| **B9a** | Lemma 4.5 | T6a, C3b, W1, B6a, `prop_3_7` | 1800 | B9b |
| **B9b** | Lemma 4.7; provider `lemma_4_7` | B9a, B8b | 1500 | B10a, T6bF |
| **B10a** | S17.0-S17.3; providers `thm_1_7_i`, `thm_1_7_ii` | B9b, QB2 | 1000 | T6bQ |
| **III** | `thm_1_7_iii` (and `prop_1_8_iii` with B12a) | B7 | 400 (+400) | none |
| **B10b** | `thm_1_7_iv` | `lemma_3_14`, B5a(d), B6a, B7 | 900 | none |
| **B12a** | `prop_1_8_exists_y/z`, `law_z` (quadrant Busemann) | QB1, QB2, B6a/B6b | 1200 | B12b |
| **B12b** | `prop_1_8_iv` (and `iii`) | B12a, `lemma_3_14` | 800 | none |
| **B11** | `prop_1_8_v` (Lemma 4.8y, sides) | B9b-free: C3b, B8b, B12a, `prop_3_7` | 1400 | none |
| **T6bQ** | `qm_quiver`, `prop_1_8_i`, `prop_1_8_ii` | GEO-D, BH1, BR2+, QI, B10a | 1500 | none |
| **T6bF** | `MirrorHalfIso`, `MapWM.mirror`, slice transport, `lemma_4_12`; risk R-slice | T6bQ, C3b, B9b | 2000 | none |
| **Total (new)** | | | **≈ 35.2k** | |

(The sum counts III once at 400 and B12b with its `iii` at 800.)

### 6.1 Order and parallelism (two agents)
- **Wave 0 (free now):** BH1, QI, QB1 (needs no BR2), T3a. **W1** after B3F lands BR2.
- **Wave 1:** BH2, B6a, QB2, C3a.
- **Wave 2:** T3b, D2, B6b, B8a, B12a.
- **Wave 3:** GEO-D (after a finite oracle), B7 (**`thm_1_6`** seals), B8b, B12b (**`prop_1_8_exists_*`, `iii`, `iv`, `law_z`**), `thm_1_7_iii`, B10b.
- **Wave 4:** GEOm, C3b, B11 (**`prop_1_8_v`**).
- **Wave 5:** T6a (**`prop_4_1`**), then B9a, B9b (**`lemma_4_7`**), B10a (**`thm_1_7_i/ii`**).
- **Wave 6:** T6bQ (**`prop_1_8_i/ii`**), T6bF (**`lemma_4_12`**).

### 6.2 Critical path (thousands of lines, beyond B3F/B5a which are running)
- `thm_1_6`: BH1 1.3 → B6a 1.4 → B6b 1.3 → B7 1.3 = **5.3k** (QB1/QB2 2.3k in parallel).
- `prop_1_8` (existence, iii, iv, law_z, v): + B12a/B12b = 5.3k + 1.2 + 0.8 ≈ 7.3k; `v` needs C3a/C3b (parallel).
- `prop_4_1`: BH1 1.3 → BH2 1.3 → T3b 1.5 → GEOm 1.4 → T6a 0.9 = 6.4k (GEO-D 1.8k and T3a 0.7k in parallel with BH2, T3b) ≈ **8.2k**.
- `lemma_4_7` / `thm_1_7_i/ii`: 8.2k + B9a 1.8 + B9b 1.5 (+B10a 1.0) = **11.5k / 12.5k**.
- `lemma_4_12`, `prop_1_8_i/ii`: + T6bF 2.0 ≈ **14.5k**.
Serial total 35k; two agents about 18k elapsed. Compared with the old §8.3 critical path (24.5k to `lemma_4_12`), the dependency on LL-T1..T4/IN8 is gone (done), and `thm_1_6`
is no longer behind any reflection packet.

## 7. Frozen-definition concerns (with evidence)

**None of the sixteen anchors, nor any definition they use, needs to change.** Checked specifically:

1. **F7 hazard (quiver instances) recurs for every new statement.** Probe `P5` (deleted):
   `def bad (ζ) (a b : ℕ) : Option ℕ := XDPKind.fin? .ldp a b` elaborates with `CategoryTheory.catToReflQuiver`/`Preorder.smallCategory`;
   `XDPKind.fin? (V := HalfPlane ζ) .ldp a b` elaborates with `instQuiverHalfPlane`. Every Internal lemma that mentions `XDPKind.dist`, `fin?`, `IsBusemann`,
   `Admissible`, `Quiver.Path` on ids coming from `edgeEnd`, `xk`, `yVtx`, `eastVtx` must pass `(V := HalfPlane ζ)` (done in `busLim`, §3.8) or have
   the carrier forced by the type of `u`. A second quiver on `Vtx ξ` must be a type synonym (`PlaneSubV`); the probe with an explicit
   `@QEmb … (planeSub …)` failed with "synthesized type class instance is not definitionally equal", i.e. Lean does not silently use the wrong one there,
   but `letI`/`inferInstance` would. **Recommendation (orchestrator):** extend `tools/quiver_scan.py` from `Frozen/` to the statements of new public `Internal`
   theorems (and re-run it after B7, B12a, T6bQ).
2. **`hatMap` and `hatMap'` roots are not mirror-symmetric**, and this is correct, not a defect. `hatMap` is rooted at `λ_n` (rightmost out-edge of the
   root vertex, `lamId ζ 0`); `hatMap'` at `β_n(1)` (leftmost out-edge). The image of `λ_{τ₁}` under the mirror is the leftmost out-edge of `x̄₁`
   (`geo_root`, probed), not `λ̄_{τ̄₁}`, so the reflected statement is about `hatMapL` (a re-rooting of the same submap). No change; `hatMapL` is internal.
3. **`MapWM` has no `mirror`**; `lemma_4_12` needs a new `MapWM.mirror` (class of the finite mirror of `DirectedMapWithMissing`; DLQG1
   `DirectedMapWithMissing.mirror` exists and `Internal/Mirror/Finite` proves the invariants) and its measurability (`MapWM` carries `⊤`).
4. **`sliceMap` root dart parity is consistent with the mirror.** `sliceG` uses `o = 2 * p 0` (the face on the *left* of the first edge of
   `P_{x_{k-1}}` is the external face); `sliceH` uses `2 * p 0 + 1` (the face on the *right*). The mirror swaps left and right, so `ι` sends the external face of
   `sliceH` to that of `sliceG (!left)`. Probed as part of `MirrorHalfIso.sliceMap` (shape only).
5. **`IsBusemann` is vacuous without an admissible sequence (F2).** `thm_1_7_*`, `prop_1_8_*` with an arbitrary `X`/`Y` need an admissible sequence for the right
   boundary (`admissible_east`), the left boundary `y_k` and `z_k` (cut vertices of `M̂_{0,∞}` resp. `M̂_{τ_{-1},∞}`). All exist; B12a must prove them, not assume them.
6. **`IsQuadrantLaw W 0 μ` has no `IsProbabilityMeasure` hypothesis in `prop_4_1(d)`.** The empty word forces `μ univ = 1`, so it is automatic (B5a's concern).
7. **`prop_4_1` quantifies `n : ℤ`**; `hatMap (shiftSeq ξ n)` for `n < 0` is fine (`shiftSeq` is a two-sided shift), covered by stationarity.
8. **S17.1 constant unverified** (inherited from section34-design risk 8): `X(k)-X(k-1) = rightLen - leftLen - [k ≥ 1]` of the slice class; one finite oracle
   (`quadrant.py` windows + `geodesic.py Info`) before B10a.

## 8. Risks and recommended oracles

1. **GEO-D (S4-P4(d)).** Largest planar uncertainty. Before Lean: extend `tools/ref/locallimit.py` (or `quadrant.py`) to build `ξ` and `Ψξ` on a window, and check
   `tm '' hatEdges ξ τ₁ = hatEdges η τ̄₁` (`geo_quad`), the image of `hatEdges'` in the past (`geo_past`), and the rooting `geo_root`. The statements elaborate; the
   paper asserts them (`paper.txt:L2780-2810`), but neither the paper's picture nor this design verifies the exact `hatEdges' ∖ betaR` clause of `geo_past`.
2. **BH1 injectivity** (vertices of `M_{n,∞}` embed in the plane): believed true from `lemma_2_13_submap`, stated as `←` of `bh_endId`; if it fails for some
   boundary vertex, the half-plane maps need a quotient carrier (HalfPlane ids vs glue classes); probe before B6a.
3. **C3b (class determination / side rigidity).** The same class-level problem as design D6; fallback: ask the G6b/prop_3_7 provider authors to export walk-level pieces
   (`M^L_s`, `M^R_s` as functions of the segments `Z_j`) so that `σ(M̂^R)`-measurability of `G_k` can be argued without rigidity.
4. **R-slice.** `MirrorHalfIso.sliceMap` needs rotation data; two routes in §3.7. Fallback: restrict the transport to `qGeod` and `coalescence?` and prove the
   i.i.d. of `H_k` from the coalescence numbers and boundary lengths only if `sliceH` can be read off them (not claimed).
5. **B5a (b).** See §1.3. If `ballOfSub_spec` cannot be reused, `bh_hatMap'` (BH2) is the natural route and then B5a(b) should wait for BH2.
6. **Names.** `indep_past_future` exists in `Infrastructure/Walk/Donsker/Max`; use `indepFun_iic_ici`. All other new names were free at the time of writing.

## Appendix A: probe log (`.lake/probes/dprop41/`, deleted after use)

- `P1.lean`: II-3 set images, `tau1Z`, `geo_root/quad/past/class/functional`, `indep_tau1`, `law_pair_tau1`, `prop41_indep`, `futureM`, `image_future`. Elaborates.
- `P2.lean`: `bh_endId`, `PlaneSubV` + `Quiver` instance, `QEmb`, `QEmb.dist`, `QEmb.isBusemann_iff`, `HalfToPlane`, `BR2Quiver`, `busLim`, `admissible_east`,
  `common_cuts`, `law_hat_tau`. Elaborates. (First attempt: `@QEmb … (planeSub …)` was rejected by instance defeq; replaced by `PlaneSubV`.)
- `P3.lean`: `planeSubBall`, `bh_hatMap`, `bh_hatMap'`, `planeSubBall_mirror`, `MirrorHalfIso` (with `toQEmb`, `cutVertex`, `isQMostGeodesic`, `qGeodFrom`,
  `coalescence`, `sliceMap`), `qm_coupling`, `lemma45`, `slices_determined`, `thm17_iii_det`. Elaborates after adding
  `instMeasurableSpaceOptionMapWM`; `MapWM.mirror` is absent (a placeholder was used).
- `P4.lean`: `ae_zero_of_ae_tau`, `map_shiftN_tau`, `indep_past_future` (renamed), `indep_of_geo`. Elaborates (needs `open BipolarBusemann.Infrastructure.Walk`).
- `P5.lean`: F7 hazard demonstration (output summarised in §7.1).
