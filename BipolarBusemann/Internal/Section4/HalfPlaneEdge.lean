module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneVertex
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Internal.LocalLimit.PropsGlue
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.edgeEnd

/-!
# Half-plane dictionary: vertices and edges (packet BH1)

`PlaneSubV ξ E` is the quiver of the whole-plane map restricted to the edges with times in `E` (a type
synonym of `Vtx ξ`, so that no second `Quiver (Vtx ξ)` instance clashes with `instQuiverVtx`).

`HalfToPlaneAt ξ n` is the dictionary between the half-plane map `M_{n,∞}` (the quiver
`HalfPlane (shiftSeq ξ n)`, whose vertex ids include ids that are never an endpoint of an edge and
are therefore isolated) and `PlaneSubV ξ {t | n ≤ t}`: the vertex map `f`, injective on the used ids,
an equivalence of arrows between used ids, and `f` hits every plane vertex incident to an arrow.
It is built unconditionally (`halfToPlaneAt`); the quiver-embedding `QEmb` of the design is
`f` together with these fields.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

/-- The quiver of the whole-plane map restricted to the edges whose times lie in `E`: the edges from `v`
to `w` are the times `j ∈ E` such that `λ_j` goes from `v` to `w`.  A type synonym of `Vtx ξ`. -/
def PlaneSubV (ξ : ℤ → Step) (_E : Set ℤ) : Type := Vtx ξ

instance instQuiverPlaneSubV (ξ : ℤ → Step) (E : Set ℤ) : Quiver (PlaneSubV ξ E) :=
  ⟨fun v w => {j : ℤ // j ∈ E ∧ (Quot.mk (Glue ξ) (j, false) : Vtx ξ) = v ∧
    (Quot.mk (Glue ξ) (j, true) : Vtx ξ) = w}⟩

/-- A vertex id of the half-plane map built from `ζ` that is an endpoint of some edge `λ_k`. -/
def IsUsedId (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ (k : ℕ) (σ : Bool), endId ζ k σ = v

theorem edgeEnd_lamId (ζ : ℕ → Step) (k : ℕ) (σ : Bool) :
    edgeEnd ζ (lamId ζ k) σ = some (endId ζ k σ) := by
  unfold edgeEnd
  apply Internal.Quadrant.evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨k, fun N hN => ?_⟩
  have hlt : lamId ζ k < (stageN ζ N).E.length :=
    lt_of_lt_of_le (KState.lamId_lt ζ k) (KState.stageN_E_mono ζ hN)
  rw [List.getElem?_eq_getElem hlt, Option.map_some, endId_eq_edge_ends ζ hN σ,
    ← KState.edge_of_lt _ hlt]

/-- The plane vertex of a vertex id of the half-plane map `M_{n,∞}`: the glue class of any
endpoint `(n + k, σ)` with that id (an arbitrary vertex for unused ids). -/
def planeVtxOf (ξ : ℤ → Step) (n : ℤ) (v : HalfPlane (shiftSeq ξ n)) : PlaneSubV ξ {t | n ≤ t} := by
  classical
  exact if h : IsUsedId (shiftSeq ξ n) v then
    (Quot.mk (Glue ξ) (n + (h.choose : ℕ), h.choose_spec.choose) : Vtx ξ)
  else (Quot.mk (Glue ξ) (n, false) : Vtx ξ)

theorem planeVtxOf_endId (ξ : ℤ → Step) (n : ℤ) (k : ℕ) (σ : Bool) :
    planeVtxOf ξ n (endId (shiftSeq ξ n) k σ) = (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ) := by
  classical
  have h : IsUsedId (shiftSeq ξ n) (endId (shiftSeq ξ n) k σ) := ⟨k, σ, rfl⟩
  unfold planeVtxOf
  refine (dif_pos h).trans ?_
  exact Quot.sound ((endId_eq_iff_glue ξ n _ _ _ _).mp (Exists.choose_spec (Exists.choose_spec h)))

theorem quot_eq_iff_endId (ξ : ℤ → Step) (n : ℤ) (k k' : ℕ) (σ σ' : Bool) :
    (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ) = Quot.mk (Glue ξ) (n + k', σ') ↔
      endId (shiftSeq ξ n) k σ = endId (shiftSeq ξ n) k' σ' := by
  constructor
  · intro h
    obtain ⟨a₀, ha₀, he⟩ := Internal.LocalLimit.PropsGlue.eqv_glue ξ h
    exact (endId_eq_iff_glue ξ n k k' σ σ').mpr ⟨a₀, ha₀, he a₀ le_rfl⟩
  · intro h
    exact Quot.sound ((endId_eq_iff_glue ξ n k k' σ σ').mp h)

theorem planeVtxOf_injOn (ξ : ℤ → Step) (n : ℤ) :
    Set.InjOn (planeVtxOf ξ n) {v | IsUsedId (shiftSeq ξ n) v} := by
  rintro _ ⟨k, σ, rfl⟩ _ ⟨k', σ', rfl⟩ h
  rw [planeVtxOf_endId, planeVtxOf_endId] at h
  exact (quot_eq_iff_endId ξ n k k' σ σ').mp h

theorem arrow_data {ζ : ℕ → Step} {a b : HalfPlane ζ} (e : a ⟶ b) :
    ∃ k : ℕ, e.1 = lamId ζ k ∧ endId ζ k false = a ∧ endId ζ k true = b := by
  obtain ⟨⟨k, hk⟩, h1, h2⟩ := e.2
  rw [← hk, edgeEnd_lamId] at h1 h2
  exact ⟨k, hk.symm, Option.some.inj h1, Option.some.inj h2⟩

theorem used_of_arrow {ζ : ℕ → Step} {a b : HalfPlane ζ} (e : a ⟶ b) :
    IsUsedId ζ a ∧ IsUsedId ζ b := by
  obtain ⟨k, -, h1, h2⟩ := arrow_data e
  exact ⟨⟨k, false, h1⟩, ⟨k, true, h2⟩⟩

theorem planeVtxOf_of_endId (ξ : ℤ → Step) (n : ℤ) {k : ℕ} {σ : Bool}
    {v : HalfPlane (shiftSeq ξ n)} (h : endId (shiftSeq ξ n) k σ = v) :
    planeVtxOf ξ n v = (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ) := by
  subst h
  exact planeVtxOf_endId ξ n k σ

theorem endId_of_planeVtxOf (ξ : ℤ → Step) (n : ℤ) {k : ℕ} {σ : Bool}
    {v : HalfPlane (shiftSeq ξ n)} (hv : IsUsedId (shiftSeq ξ n) v)
    (h : planeVtxOf ξ n v = (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ)) :
    endId (shiftSeq ξ n) k σ = v :=
  planeVtxOf_injOn ξ n ⟨k, σ, rfl⟩ hv (by rw [planeVtxOf_endId]; exact h.symm)

/-- The plane arrow of a half-plane arrow: `λ_k ↦ λ_{n+k}`. -/
def halfArrowFwd (ξ : ℤ → Step) (n : ℤ) {a b : HalfPlane (shiftSeq ξ n)} (e : a ⟶ b) :
    (planeVtxOf ξ n a ⟶ planeVtxOf ξ n b) :=
  ⟨n + ((arrow_data e).choose : ℕ), by simp,
    (planeVtxOf_of_endId ξ n (arrow_data e).choose_spec.2.1).symm,
    (planeVtxOf_of_endId ξ n (arrow_data e).choose_spec.2.2).symm⟩

/-- The half-plane arrow of a plane arrow with time `≥ n` between used ids: `λ_{n+k} ↦ λ_k`. -/
def halfArrowInv (ξ : ℤ → Step) (n : ℤ) {a b : HalfPlane (shiftSeq ξ n)}
    (ha : IsUsedId (shiftSeq ξ n) a) (hb : IsUsedId (shiftSeq ξ n) b)
    (j : planeVtxOf ξ n a ⟶ planeVtxOf ξ n b) : (a ⟶ b) :=
  have hjn : n ≤ j.1 := j.2.1
  have hj : n + (((j.1 - n).toNat : ℕ) : ℤ) = j.1 := by omega
  ⟨lamId (shiftSeq ξ n) (j.1 - n).toNat, ⟨_, rfl⟩,
    by
      rw [edgeEnd_lamId]
      exact congrArg some (endId_of_planeVtxOf ξ n ha (by rw [hj]; exact j.2.2.1.symm)),
    by
      rw [edgeEnd_lamId]
      exact congrArg some (endId_of_planeVtxOf ξ n hb (by rw [hj]; exact j.2.2.2.symm))⟩

/-- The arrows of the half-plane quiver between two used ids are the arrows of the plane quiver
(restricted to the times `≥ n`) between the corresponding plane vertices: `λ_k ↔ λ_{n+k}`. -/
def halfArrowEquiv (ξ : ℤ → Step) (n : ℤ) (a b : HalfPlane (shiftSeq ξ n))
    (ha : IsUsedId (shiftSeq ξ n) a) (hb : IsUsedId (shiftSeq ξ n) b) :
    (a ⟶ b) ≃ (planeVtxOf ξ n a ⟶ planeVtxOf ξ n b) where
  toFun e := halfArrowFwd ξ n e
  invFun j := halfArrowInv ξ n ha hb j
  left_inv e := by
    obtain ⟨hk, -, -⟩ := (arrow_data e).choose_spec
    apply Subtype.ext
    have h1 : ((n + ((arrow_data e).choose : ℤ)) - n).toNat = (arrow_data e).choose := by omega
    show lamId (shiftSeq ξ n) ((n + ((arrow_data e).choose : ℤ)) - n).toNat = e.1
    rw [h1]
    exact hk.symm
  right_inv j := by
    apply Subtype.ext
    have hjn : n ≤ j.1 := j.2.1
    have hk := (arrow_data (halfArrowInv ξ n ha hb j)).choose_spec.1
    have hk' : (arrow_data (halfArrowInv ξ n ha hb j)).choose = (j.1 - n).toNat :=
      (KState.lamId_inj _ (show lamId (shiftSeq ξ n) (j.1 - n).toNat = _ from hk)).symm
    show n + (((arrow_data (halfArrowInv ξ n ha hb j)).choose : ℕ) : ℤ) = j.1
    rw [hk']
    omega

/-- The dictionary between the half-plane map `M_{n,∞}` and the plane map restricted to the times
`≥ n`.  Ids of the half-plane quiver that are not an endpoint of an edge are isolated; they have no
counterpart, so `f` is injective only on the used ids, and the arrows are compared between used ids. -/
structure HalfToPlaneAt (ξ : ℤ → Step) (n : ℤ) where
  /-- The vertex map. -/
  f : HalfPlane (shiftSeq ξ n) → PlaneSubV ξ {t | n ≤ t}
  /-- Endpoints of `λ_k` go to the endpoints of `λ_{n+k}`. -/
  f_endId : ∀ (k : ℕ) (σ : Bool),
    f (endId (shiftSeq ξ n) k σ) = (Quot.mk (Glue ξ) (n + k, σ) : Vtx ξ)
  /-- Injective on used ids. -/
  injOn : Set.InjOn f {v | IsUsedId (shiftSeq ξ n) v}
  /-- Arrows of the half-plane quiver join used ids. -/
  used_of_hom : ∀ a b : HalfPlane (shiftSeq ξ n), (a ⟶ b) → IsUsedId (shiftSeq ξ n) a ∧
    IsUsedId (shiftSeq ξ n) b
  /-- Arrows between used ids correspond to the plane arrows with times `≥ n`. -/
  hom : ∀ a b : HalfPlane (shiftSeq ξ n), IsUsedId (shiftSeq ξ n) a → IsUsedId (shiftSeq ξ n) b →
    ((a ⟶ b) ≃ (f a ⟶ f b))
  /-- Every plane vertex incident to an arrow of `PlaneSubV ξ {t | n ≤ t}` is in the range of `f`. -/
  surj_inc : ∀ w : PlaneSubV ξ {t | n ≤ t},
    (∃ x, Nonempty (w ⟶ x) ∨ Nonempty (x ⟶ w)) → w ∈ Set.range f

/-- The dictionary exists, for every `ξ` and every `n`. -/
def halfToPlaneAt (ξ : ℤ → Step) (n : ℤ) : HalfToPlaneAt ξ n where
  f := planeVtxOf ξ n
  f_endId := planeVtxOf_endId ξ n
  injOn := planeVtxOf_injOn ξ n
  used_of_hom := fun _ _ e => used_of_arrow e
  hom := fun a b ha hb => halfArrowEquiv ξ n a b ha hb
  surj_inc := by
    intro w ⟨x, hx⟩
    rcases hx with ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
    · refine ⟨endId (shiftSeq ξ n) (j.1 - n).toNat false, ?_⟩
      have hjn : n ≤ j.1 := j.2.1
      rw [planeVtxOf_endId]
      have hj : n + (((j.1 - n).toNat : ℕ) : ℤ) = j.1 := by omega
      rw [hj]; exact j.2.2.1
    · refine ⟨endId (shiftSeq ξ n) (j.1 - n).toNat true, ?_⟩
      have hjn : n ≤ j.1 := j.2.1
      rw [planeVtxOf_endId]
      have hj : n + (((j.1 - n).toNat : ℕ) : ℤ) = j.1 := by omega
      rw [hj]; exact j.2.2.2

end BipolarBusemann

end

end
