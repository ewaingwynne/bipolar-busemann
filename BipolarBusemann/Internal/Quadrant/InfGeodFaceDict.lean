module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodFrame
public import BipolarBusemann.Internal.Quadrant.BeadFacePersist
public import BipolarBusemann.Internal.Quadrant.BeadFaceSet
public import BipolarBusemann.Internal.KMSW.GlueIso
public import BipolarBusemann.Internal.CutGlue.LConnFaces

/-!
# Face dictionary between a bead map and the stage (packet G4b, part 2)

For a map `M` that is `KIso` to the stage `m`, `fid K d` is the id (`faceIdOfDart`) of the face to the left of
the dart `d`.  `fid_none_iff`: it is `none` exactly for outer darts; `fid_eq_of_sameCycle` and
`sameCycle_of_fid`: two internal darts have the same id exactly when they lie on the same face of `M`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The id of the face to the left of the dart `d` of a bead map (`none` on the external face). -/
def fid (K : KIso (stageN ζ m) M) (d : Fin N) : Option ℕ := faceIdOfDart (stageN ζ m) (K.e d).1

/-- The dart bijection of a bead into `Fin (2 * E.length)`. -/
def beadPsi (K : KIso (stageN ζ m) M) : Fin N ≃ Fin (2 * (stageN ζ m).E.length) where
  toFun d := ⟨(K.e d).1, (K.e d).2⟩
  invFun x := K.e.symm ⟨x.1, x.2⟩
  left_inv d := K.e.symm_apply_apply d
  right_inv x := by
    exact Fin.ext (congrArg Subtype.val (K.e.apply_symm_apply (⟨x.1, x.2⟩ : (stageN ζ m).Dart)))

theorem beadPsi_val (K : KIso (stageN ζ m) M) (d : Fin N) : ((beadPsi K) d).1 = (K.e d).1 := rfl

theorem beadPsi_faceSucc (K : KIso (stageN ζ m) M) (d : Fin N) :
    beadPsi K (M.toCombinatorialMap.faceSucc d) =
      KState.phiOf (KState.good_stageN ζ m) (beadPsi K d) := by
  apply Fin.ext
  have h1 := K.phi d
  have h2 := KState.phi?_eq (KState.good_stageN ζ m) (beadPsi K d)
  rw [beadPsi_val] at h2
  rw [h1] at h2
  exact (Option.some.inj h2)

theorem sameCycle_beadPsi (K : KIso (stageN ζ m) M) (d d' : Fin N) :
    M.toCombinatorialMap.faceSucc.SameCycle d d' ↔
      (KState.phiOf (KState.good_stageN ζ m)).SameCycle (beadPsi K d) (beadPsi K d') :=
  QMap.sameCycle_iff_of_comm (beadPsi K) (fun x => beadPsi_faceSucc K x) d d'

variable (K : KIso (stageN ζ m) M)

theorem outer_iff_mem (d : Fin N) : M.IsOuter d ↔ (K.e d).1 ∈ (stageN ζ m).outerCycle := by
  have hs := KState.good_stageN ζ m
  constructor
  · intro h
    have h1 := (sameCycle_beadPsi K _ _).mp h
    exact CycPart.mem_of_sameCycle hs.perm (KState.outerCycle_mem_cycles _) (x := beadPsi K M.outer)
      K.outer h1
  · intro h
    have := KState.phiOf_sameCycle_of_mem_outer hs (x := beadPsi K M.outer) (y := beadPsi K d) K.outer h
    exact (sameCycle_beadPsi K _ _).mpr this

theorem fid_none_iff (d : Fin N) : fid K d = none ↔ M.IsOuter d := by
  have hs := KState.good_stageN ζ m
  have hsh := KState.facesShape_stageN ζ m
  rw [outer_iff_mem K]
  constructor
  · intro h
    by_contra hno
    obtain ⟨rl, hrl, hc⟩ := exists_face_of_not_outer hs (K.e d).2 hno
    obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
    have := KState.faceIdOfDart_eq hs hsh hrl h1 hc
    unfold fid at h
    rw [this] at h
    exact absurd h (by simp)
  · intro h
    unfold fid faceIdOfDart
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro rl hrl hc
      exact KState.faceCycle_not_outer hs hrl (by simpa using hc) h

theorem fid_eq_of_sameCycle {d d' : Fin N} (hd : ¬ M.IsOuter d)
    (h : M.toCombinatorialMap.faceSucc.SameCycle d d') : fid K d = fid K d' := by
  have hs := KState.good_stageN ζ m
  have hsh := KState.facesShape_stageN ζ m
  have hno : (K.e d).1 ∉ (stageN ζ m).outerCycle := fun h' => hd ((outer_iff_mem K d).mpr h')
  obtain ⟨rl, hrl, hc⟩ := exists_face_of_not_outer hs (K.e d).2 hno
  obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
  have h2 := (sameCycle_beadPsi K _ _).mp h
  have hc' : (K.e d').1 ∈ KState.faceCycle rl :=
    CycPart.mem_of_sameCycle hs.perm (KState.faceCycle_mem_cycles hrl) (x := beadPsi K d) hc h2
  unfold fid
  rw [KState.faceIdOfDart_eq hs hsh hrl h1 hc, KState.faceIdOfDart_eq hs hsh hrl h1 hc']

theorem sameCycle_of_fid {d d' : Fin N} {f : ℕ} (h : fid K d = some f) (h' : fid K d' = some f) :
    M.toCombinatorialMap.faceSucc.SameCycle d d' := by
  have hs := KState.good_stageN ζ m
  have hsh := KState.facesShape_stageN ζ m
  obtain ⟨rl, hrl, hc, hh⟩ := KState.faceIdOfDart_spec h
  obtain ⟨rl', hrl', hc', hh'⟩ := KState.faceIdOfDart_spec h'
  obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
  obtain ⟨lam', T', h1', -⟩ := hsh rl' hrl'
  rw [h1] at hh; rw [h1'] at hh'
  simp only [List.head?_cons, Option.some.injEq] at hh hh'
  have hl : lam = lam' := by omega
  subst hl
  have hlast := KState.faceCycle_getLast? h1
  have hlast' := KState.faceCycle_getLast? h1'
  have hm1 : 2 * lam + 1 ∈ KState.faceCycle rl := List.mem_of_getLast? hlast
  have hm2 : 2 * lam + 1 ∈ KState.faceCycle rl' := List.mem_of_getLast? hlast'
  have heq := KState.faceCycle_eq_of_mem hs hrl hrl' hm1 hm2
  rw [← heq] at hc'
  have := CycPart.sameCycle_of_mem hs.perm (KState.faceCycle_mem_cycles hrl) (x := beadPsi K d)
    (y := beadPsi K d') hc hc'
  exact (sameCycle_beadPsi K _ _).mpr this

end BipolarBusemann.Internal.Quadrant

end
