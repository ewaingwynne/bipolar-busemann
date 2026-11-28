module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane
public import BipolarBusemann.Frozen.Infinite.CutVertex
public import BipolarBusemann.Frozen.Infinite.leftVtxHalf
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx
public import BipolarBusemann.Frozen.Infinite.edgeEnd
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Internal.Quadrant.RegenAdd
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Internal.Quadrant.BeadFacePersist

/-!
# QB1: cut vertices of one quadrant map, additivity and admissible sequences (packet QB1)

Deterministic and almost sure statements about the quiver `HalfPlane ζ` of the quadrant map built from a
quadrant walk `ζ` (every distance statement names the carrier `V := HalfPlane ζ`; ERRATA R6, F7).

* `QbGood ζ`: the walk condition `L̂ ≥ 0` and an infinite sequence of cut times `T_1 < T_2 < ⋯`
  (`ζ ∈ A_n ∩ B_n`); it holds almost surely (`ae_qbGood`).
* `qbCutVtx ζ j = λ̂_{T_{j+1}}^-` (a cut vertex, `qbCutVtx_cutVertex`) and `qbBead ζ j`, the number of
  vertices of the bead `M̂_{0,T_{j+1}-1}`; vertices with id `< qbBead ζ j` are exactly those on a
  directed path from the source to the cut vertex (`qb_lt_bead_iff`).
* `QbCreated ζ v`: the vertex id `v` is a vertex of some stage.  Vertices of the right boundary
  (`eastVtx`), the left boundary (`leftBdyVtx`) and the leftmost paths (`leftVtxHalf`) are created.
* `qb_admissible`: for any family `u` of created vertices, `qbSeq ζ` (the cut vertices) is an
  admissible sequence (Definition 1.5 (1)) for every index set `K`.
* `qb_xdp_add`: additivity of both extremal distances through a cut vertex.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- A quadrant walk with `L̂ ≥ 0` and infinitely many cut times. -/
def QbGood (ζ : ℕ → Step) : Prop :=
  (∀ j, 0 ≤ (ZwalkN ζ j).1) ∧ StrictMono (qCutTime ζ) ∧
    ∀ m, 1 ≤ qCutTime ζ (m + 1) ∧ ζ ∈ quadA (qCutTime ζ (m + 1)) ∧ ζ ∈ quadB (qCutTime ζ (m + 1))

theorem ae_qbGood (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, QbGood ζ := by
  filter_upwards [ae_L_nonneg W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ] with
    ζ h1 h2 h3 using ⟨h1, h2, h3⟩

/-- The stage index `T_{j+1} - 1`: the `j`-th bead is `M̂_{0, qbM ζ j}`. -/
def qbM (ζ : ℕ → Step) (j : ℕ) : ℕ := qCutTime ζ (j + 1) - 1

/-- The `j`-th cut vertex `λ̂_{T_{j+1}}^-` (`j ≥ 0`), as a vertex of the quiver `HalfPlane ζ`. -/
def qbCutVtx (ζ : ℕ → Step) (j : ℕ) : HalfPlane ζ := hpOf ζ (endId ζ (qbM ζ j + 1) false)

/-- The number of vertices of the `j`-th bead `M̂_{0, T_{j+1}-1}`. -/
def qbBead (ζ : ℕ → Step) (j : ℕ) : ℕ := (stageN ζ (qbM ζ j)).nv

/-- The sequence of cut vertices, indexed by `ℕ+`: the candidate admissible sequence. -/
def qbSeq (ζ : ℕ → Step) (j : ℕ+) : HalfPlane ζ := qbCutVtx ζ (j : ℕ)

/-- The vertex id `v` is a vertex of some stage of the quadrant map. -/
def QbCreated (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ m, v < (stageN ζ m).nv

section Good

variable {ζ : ℕ → Step}

theorem qbM_eq (hg : QbGood ζ) (j : ℕ) : qCutTime ζ (j + 1) = qbM ζ j + 1 := by
  have := (hg.2.2 j).1
  unfold qbM; omega

theorem qb_quadA (hg : QbGood ζ) (j : ℕ) : ζ ∈ quadA (qbM ζ j + 1) := by
  rw [← qbM_eq hg]; exact (hg.2.2 j).2.1

theorem qb_quadB (hg : QbGood ζ) (j : ℕ) : ζ ∈ quadB (qbM ζ j + 1) := by
  rw [← qbM_eq hg]; exact (hg.2.2 j).2.2

theorem qbM_lt (hg : QbGood ζ) {i j : ℕ} (h : i < j) : qbM ζ i + 1 ≤ qbM ζ j := by
  have h1 := hg.2.1 (Nat.succ_lt_succ h)
  rw [qbM_eq hg, qbM_eq hg] at h1
  omega

theorem qbM_ge (hg : QbGood ζ) (j : ℕ) : j ≤ qbM ζ j := by
  have := hg.2.1.id_le (j + 1)
  have h2 := qbM_eq hg j
  have : j + 1 ≤ qCutTime ζ (j + 1) := hg.2.1.id_le (j + 1)
  omega

theorem qbCutVtx_eq (hg : QbGood ζ) (j : ℕ) :
    qbCutVtx ζ j = hpOf ζ (endId ζ (qCutTime ζ (j + 1)) false) := by
  rw [qbM_eq hg]; rfl

theorem qbCut_lt_bead (hg : QbGood ζ) (j : ℕ) : hpNat (qbCutVtx ζ j) < qbBead ζ j := by
  obtain ⟨-, -, -, h, -⟩ := lemma_3_8_second hg.1 (qb_quadA hg j)
  exact h

theorem qbBead_le_cut (hg : QbGood ζ) {i j : ℕ} (h : i < j) :
    qbBead ζ i ≤ hpNat (qbCutVtx ζ j) :=
  nv_le_endId_of_later hg.1 (qb_quadA hg i) (qb_quadB hg i) (qb_quadA hg j) (qbM_lt hg h)

theorem qbBead_mono (hg : QbGood ζ) {i j : ℕ} (h : i ≤ j) : qbBead ζ i ≤ qbBead ζ j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := qbBead_le_cut hg h
    have := qbCut_lt_bead hg j
    omega

theorem qbCut_strictMono (hg : QbGood ζ) : StrictMono fun j => hpNat (qbCutVtx ζ j) := by
  intro i j h
  show hpNat (qbCutVtx ζ i) < hpNat (qbCutVtx ζ j)
  have := qbBead_le_cut hg h
  have := qbCut_lt_bead hg i
  omega

theorem qbCut_injective (hg : QbGood ζ) : Function.Injective fun j => qbCutVtx ζ j :=
  fun _ _ h => (qbCut_strictMono hg).injective h

theorem qbSeq_injective (hg : QbGood ζ) : Function.Injective (qbSeq ζ) := by
  intro i j h
  exact PNat.coe_injective (qbCut_injective hg h)

theorem qbCut_ge (hg : QbGood ζ) (j : ℕ) : j ≤ hpNat (qbCutVtx ζ j) :=
  (qbCut_strictMono hg).id_le j

theorem qbBead_gt (hg : QbGood ζ) (j : ℕ) : j < qbBead ζ j :=
  lt_of_le_of_lt (qbCut_ge hg j) (qbCut_lt_bead hg j)

/-- A cut vertex is a cut vertex of the quadrant map (Definition 3.2). -/
theorem qbCutVtx_cutVertex (hg : QbGood ζ) (j : ℕ) : CutVertex ζ (hpNat (qbCutVtx ζ j)) :=
  (lemma_3_8_forward hg.1 (qb_quadA hg j) (qb_quadB hg j)).1

/-- **Lemma 3.8 (bead characterisation)**: `v < qbBead ζ j` iff `v` lies on a directed path from the
source `0` to the `j`-th cut vertex. -/
theorem qb_lt_bead_iff (hg : QbGood ζ) (j v : ℕ) :
    v < qbBead ζ j ↔
      (Quiver.Reachable (hpOf ζ 0) (hpOf ζ v) ∧ Quiver.Reachable (hpOf ζ v) (qbCutVtx ζ j)) :=
  bead_vertex_iff hg.1 (qb_quadA hg j) (qb_quadB hg j) v

/-- Every vertex of a bead reaches the cut vertex. -/
theorem qb_reach_cut (hg : QbGood ζ) {j : ℕ} {x : HalfPlane ζ} (hx : hpNat x < qbBead ζ j) :
    Quiver.Reachable x (qbCutVtx ζ j) :=
  ((qb_lt_bead_iff hg j x).1 hx).2

/-- Every vertex of a bead is reachable from the source. -/
theorem qb_reach_source (hg : QbGood ζ) {j : ℕ} {x : HalfPlane ζ} (hx : hpNat x < qbBead ζ j) :
    Quiver.Reachable (hpOf ζ 0) x :=
  ((qb_lt_bead_iff hg j x).1 hx).1

theorem qbCreated_iff (hg : QbGood ζ) (v : ℕ) : QbCreated ζ v ↔ ∃ j, v < qbBead ζ j := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, lt_of_lt_of_le hm ?_⟩
    exact nv_stageN_mono ζ (qbM_ge hg m)
  · rintro ⟨j, hj⟩
    exact ⟨_, hj⟩

theorem qb_eventually_lt_bead (hg : QbGood ζ) {v : ℕ} (hv : QbCreated ζ v) :
    ∃ j₀, ∀ j, j₀ ≤ j → v < qbBead ζ j := by
  obtain ⟨j₀, hj₀⟩ := (qbCreated_iff hg v).1 hv
  exact ⟨j₀, fun j hj => lt_of_lt_of_le hj₀ (qbBead_mono hg hj)⟩

/-- **Additivity of both extremal distances through a cut vertex.** -/
theorem qb_xdp_add (hg : QbGood ζ) (X : XDPKind) {j : ℕ} {x y : HalfPlane ζ}
    (hx : hpNat x < qbBead ζ j) (hy : qbBead ζ j ≤ hpNat y) :
    XDPKind.dist (V := HalfPlane ζ) X x y =
      XDPKind.dist (V := HalfPlane ζ) X x (qbCutVtx ζ j) +
        XDPKind.dist (V := HalfPlane ζ) X (qbCutVtx ζ j) y := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hg.1 (qb_quadA hg j)
  exact xdp_dist_add_cut X hg.1 hUR hz (qb_quadB hg j) hx hy

/-- Every directed path from a vertex of the `j`-th bead to a vertex outside it visits the cut vertex. -/
theorem qb_path_visits (hg : QbGood ζ) {j : ℕ} {x y : HalfPlane ζ}
    (hx : hpNat x < qbBead ζ j) (hy : qbBead ζ j ≤ hpNat y) (r : Quiver.Path x y) :
    qbCutVtx ζ j ∈ r.vertices :=
  cut_property hg.1 (qb_quadA hg j) (qb_quadB hg j) hx hy r

/-- **Admissible sequence of cut vertices (Definition 1.5 (1))**: for every family `u` of created
vertices and every index set `K`, the cut vertices `qbSeq ζ` form an admissible sequence. -/
theorem qb_admissible (hg : QbGood ζ) {K : Set ℤ} {u : ℤ → HalfPlane ζ}
    (hu : ∀ k ∈ K, QbCreated ζ (hpNat (u k))) : Admissible K u (qbSeq ζ) := by
  refine ⟨qbSeq_injective hg, fun k hk => ?_⟩
  obtain ⟨j₀, hj₀⟩ := qb_eventually_lt_bead hg (hu k hk)
  rw [Filter.eventually_atTop]
  refine ⟨j₀.toPNat', fun j hj => ?_⟩
  have : j₀ ≤ (j : ℕ) := by
    have := PNat.coe_le_coe _ _ |>.2 hj
    simp only [Nat.toPNat'_coe] at this
    split_ifs at this <;> omega
  exact qb_reach_cut hg (hj₀ _ this)

end Good

/-! ### Created vertices -/

theorem qbCreated_of_edgeEnd {ζ : ℕ → Step} {e : ℕ} {σ : Bool} {v : ℕ}
    (h : edgeEnd ζ e σ = some v) : QbCreated ζ v := by
  obtain ⟨k, hk⟩ := (evLim_eventually_of_eq_some h).exists
  rw [Option.map_eq_some_iff] at hk
  obtain ⟨r, hr, hv⟩ := hk
  have hw := (inv_stageN ζ k).wf
  have hmem : r ∈ (stageN ζ k).E := List.mem_of_getElem? hr
  have := hw.vlt r hmem
  refine ⟨k, ?_⟩
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
  · simp only [↓reduceIte] at hv; omega

theorem qbCreated_zero (ζ : ℕ → Step) : QbCreated ζ 0 :=
  ⟨0, by have := (inv_stageN ζ 0).nv2; omega⟩

theorem qbCreated_endId_zero (ζ : ℕ → Step) : QbCreated ζ (endId ζ 0 false) := by
  rw [endId_zero_false]; exact qbCreated_zero ζ

theorem qbCreated_eastVtx {ζ : ℕ → Step} {i v : ℕ} (h : eastVtx ζ i = some v) : QbCreated ζ v := by
  cases i with
  | zero =>
    simp only [eastVtx, Option.some.injEq] at h
    rw [← h]; exact qbCreated_endId_zero ζ
  | succ i =>
    simp only [eastVtx, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, he⟩ := h
    exact qbCreated_of_edgeEnd he

theorem qbCreated_leftBdyVtx {ζ : ℕ → Step} {i v : ℕ} (h : leftBdyVtx ζ i = some v) :
    QbCreated ζ v := by
  cases i with
  | zero =>
    simp only [leftBdyVtx, Option.some.injEq] at h
    rw [← h]; exact qbCreated_endId_zero ζ
  | succ i =>
    simp only [leftBdyVtx, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, he⟩ := h
    exact qbCreated_of_edgeEnd he

theorem qbCreated_leftVtxHalf {ζ : ℕ → Step} {s v : ℕ} (hs : QbCreated ζ s) :
    ∀ {k : ℕ}, leftVtxHalf ζ s k = some v → QbCreated ζ v
  | 0, h => by simp only [leftVtxHalf, Option.some.injEq] at h; rw [← h]; exact hs
  | k + 1, h => by
    simp only [leftVtxHalf, Option.bind_eq_some_iff] at h
    obtain ⟨u, -, e, -, he⟩ := h
    exact qbCreated_of_edgeEnd he

/-- A vertex joined to a created vertex by a directed edge is created, and so are its endpoints. -/
theorem qbCreated_of_hom {ζ : ℕ → Step} {a b : HalfPlane ζ} (e : a ⟶ b) :
    QbCreated ζ (hpNat a) ∧ QbCreated ζ (hpNat b) :=
  ⟨qbCreated_of_edgeEnd e.2.2.1, qbCreated_of_edgeEnd e.2.2.2⟩

/-- **Admissible sequence for the right boundary.** -/
theorem qb_admissible_east {ζ : ℕ → Step} (hg : QbGood ζ) {K : Set ℤ} {u : ℤ → HalfPlane ζ}
    (hu : ∀ k ∈ K, ∃ i, eastVtx ζ i = some (hpNat (u k))) : Admissible K u (qbSeq ζ) :=
  qb_admissible hg fun k hk => by obtain ⟨i, hi⟩ := hu k hk; exact qbCreated_eastVtx hi

/-- **Admissible sequence for the left boundary.** -/
theorem qb_admissible_left {ζ : ℕ → Step} (hg : QbGood ζ) {K : Set ℤ} {u : ℤ → HalfPlane ζ}
    (hu : ∀ k ∈ K, ∃ i, leftBdyVtx ζ i = some (hpNat (u k))) : Admissible K u (qbSeq ζ) :=
  qb_admissible hg fun k hk => by obtain ⟨i, hi⟩ := hu k hk; exact qbCreated_leftBdyVtx hi

/-- Almost surely, admissible sequences exist for any family of boundary vertices. -/
theorem ae_qb_admissible (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (K : Set ℤ) (u : ℤ → HalfPlane ζ),
      (∀ k ∈ K, (∃ i, eastVtx ζ i = some (hpNat (u k))) ∨
        ∃ i, leftBdyVtx ζ i = some (hpNat (u k))) → Admissible K u (qbSeq ζ) := by
  filter_upwards [ae_qbGood W hμ] with ζ hg K u hu
  refine qb_admissible hg fun k hk => ?_
  rcases hu k hk with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact qbCreated_eastVtx hi
  · exact qbCreated_leftBdyVtx hi

/-- Almost surely, additivity through every cut vertex. -/
theorem ae_qb_xdp_add (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, QbGood ζ ∧ ∀ (X : XDPKind) (j : ℕ) (x y : HalfPlane ζ), hpNat x < qbBead ζ j →
      qbBead ζ j ≤ hpNat y →
        XDPKind.dist (V := HalfPlane ζ) X x y =
          XDPKind.dist (V := HalfPlane ζ) X x (qbCutVtx ζ j) +
            XDPKind.dist (V := HalfPlane ζ) X (qbCutVtx ζ j) y := by
  filter_upwards [ae_qbGood W hμ] with ζ hg
  exact ⟨hg, fun X j x y hx hy => qb_xdp_add hg X hx hy⟩

end BipolarBusemann.Internal.Section4

end
