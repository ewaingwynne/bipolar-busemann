module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodBead
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStage

/-!
# The bead chain as a chain of restrictions (packet G3, part 5c)

If the finite map `M` is `KIso` to a good state `S` and `M'` is a `KSubDM` of the same state for the
edge set `D` (no extra missing edges), then the dart map `ι` of `M'` into `M` is an `IsRestriction`
(`isRestriction_of_ksub`).  For the bead chain `B_j ⊂ B_J` of the quadrant map, `B_J` is `KIso` to the
stage `m_J` and `B_j` is a `KSubDM` of the same stage for the edges `< m_j + 1`
(`ksubDM_of_kiso`), so `B_j` is a restriction of `B_J`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {S : KState}

theorem leftNb_kiso (hs : KState.Good S) (K : KIso S M) (x : Fin N) :
    S.leftNb (K.e x).1 = some (K.e (M.rot x)).1 := by
  set g := M.toCombinatorialMap.faceSucc.symm x with hg
  have hgx : M.toCombinatorialMap.faceSucc g = x := by simp [hg]
  have h1 := K.phi g
  rw [hgx] at h1
  have := KState.leftNb_of_phi hs (g := (K.e g).1) (by have := (K.e g).2; omega) h1
  rw [this, Thm25.rot_eq M.toCombinatorialMap x, K.edgeInv g]

theorem rotIter_kiso (hs : KState.Good S) (K : KIso S M) (n : ℕ) (x : Fin N) :
    S.rotIter? n (K.e x).1 = some (K.e (M.rot^[n] x)).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (S.rotIter? n (K.e x).1).bind S.leftNb = _
    rw [ih]
    simp only [Option.bind_some]
    rw [leftNb_kiso hs K, Function.iterate_succ_apply']

/-- The dart embedding of a `KSubDM` of the state into the `KIso` map of the same state. -/
def ksubEmb (K : KIso S M) {D Xm : Set ℕ} {o : ℕ} (K' : KSubDM S D Xm o M') : Fin N' ↪ Fin N where
  toFun x := K.e.symm (⟨(K'.e x).1, (K'.e x).2.1⟩ : S.Dart)
  inj' a b h := by
    have h2 := K.e.symm.injective h
    exact K'.e.injective (Subtype.ext (congrArg (fun z : S.Dart => z.1) h2))

theorem ksubEmb_val (K : KIso S M) {D Xm : Set ℕ} {o : ℕ} (K' : KSubDM S D Xm o M') (x : Fin N') :
    (K.e (ksubEmb K K' x)).1 = (K'.e x).1 := by
  exact congrArg (fun z : S.Dart => z.1)
    (K.e.apply_symm_apply (⟨(K'.e x).1, (K'.e x).2.1⟩ : S.Dart))

theorem isRestriction_of_ksub (hs : KState.Good S) (K : KIso S M) {D : Set ℕ} {o : ℕ}
    (K' : KSubDM S D ∅ o M') : IsRestriction M M' (ksubEmb K K') := by
  have hv := ksubEmb_val K K'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    apply K.e.injective
    apply Subtype.ext
    rw [K.edgeInv, hv, hv, K'.edgeInv]
  · intro d
    obtain ⟨m, hm0, hm, hmin⟩ := K'.rot d
    refine ⟨m, hm0, ?_, ?_⟩
    · apply K.e.injective
      apply Subtype.ext
      have h1 := rotIter_kiso hs K m (ksubEmb K K' d)
      rw [hv] at h1
      rw [hm] at h1
      have := Option.some.inj h1
      rw [hv]
      exact this.symm
    · intro j hj hjm ⟨w, hw⟩
      have h1 := rotIter_kiso hs K j (ksubEmb K K' d)
      rw [hv] at h1
      have hwe : (K.e (M.rot^[j] (ksubEmb K K' d))).1 = (K'.e w).1 := by
        rw [← hv w, hw]
      exact hmin j hj hjm _ (h1.trans (by rw [hwe])) |> fun f => f ⟨(K'.e w).2.1, (K'.e w).2.2⟩
  · intro d
    rw [K'.missing, K.missing, hv]
    simp
  · intro d
    rw [K'.tail, K.tail, hv, KState.presentFwd_iff (K'.e d).2.1, K'.missing,
      KState.missing_iff (K'.e d).2.1]
    simp

end FinGeod

end BipolarBusemann

end
