/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Mirror.Finite
public import BipolarBusemann.Frozen.Maps.weightRep
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_dual

/-!
# Mirror symmetry: face types, isomorphisms and the class equivalence (packet LL-C1)

* `Mirror.faceType_mirror`: `faceType M.mirror (edgeInv d) = (faceType M d).swap`;
* `Mirror.faceCount_mirror`: `faceCount M.mirror a b = faceCount M b a`;
* `Mirror.dIso_mirror`: `DIso M M' → DIso M.mirror M'.mirror`;
* `Mirror.mirrorRep`, `Mirror.mirrorClass`, `Mirror.mirrorClassEquiv : Mnlr n ℓ r ≃ Mnlr n r ℓ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace Mirror

variable {N : ℕ}

theorem faceType_mirror (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d)
    (hM' : ∀ d, ¬ M.mirror.missing d) (d : Fin N) :
    faceType M.mirror hM' (M.edgeInv d) = (faceType M hM d).swap := by
  unfold faceType
  have key : ∀ e, M.mirror.toCombinatorialMap.faceSucc.SameCycle (M.edgeInv d) e ↔
      M.toCombinatorialMap.faceSucc.SameCycle d (M.edgeInv e) := by
    intro e
    have := mirror_faceSucc_sameCycle M d (M.edgeInv e)
    rwa [M.toCombinatorialMap.edgeInv_invol] at this
  have ht : ∀ e, M.tail e ↔ ¬ M.tail (M.edgeInv e) := fun e => M.tail_iff e (hM e)
  refine Prod.ext ?_ ?_
  · refine Nat.card_congr (M.edgeInv.subtypeEquiv fun e => ?_)
    rw [key, mirror_tail]
    exact and_congr_right fun _ => (not_congr (ht e)).trans not_not
  · refine Nat.card_congr (M.edgeInv.subtypeEquiv fun e => ?_)
    rw [key, mirror_tail]
    exact and_congr_right fun _ => ht e

/-- The bijection of faces `M → M.mirror` induced by `edgeInv`. -/
def faceEquiv (M : DirectedMapWithMissing (Fin N)) :
    CombinatorialMap.FaceQuotient M.toCombinatorialMap ≃
      CombinatorialMap.FaceQuotient M.mirror.toCombinatorialMap :=
  Quotient.congr M.edgeInv fun a b => (mirror_faceSucc_sameCycle M a b).symm

theorem faceEquiv_mk (M : DirectedMapWithMissing (Fin N)) (d : Fin N) :
    faceEquiv M (Quotient.mk _ d) = Quotient.mk _ (M.edgeInv d) := rfl

theorem faceCount_mirror (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d)
    (hM' : ∀ d, ¬ M.mirror.missing d) (a b : ℕ) :
    faceCount M.mirror hM' a b = faceCount M hM b a := by
  unfold faceCount
  refine Nat.card_congr ((faceEquiv M).subtypeEquiv fun q => ?_).symm
  induction q using Quotient.inductionOn with
  | _ d0 =>
    rw [faceEquiv_mk]
    constructor
    · rintro ⟨d, hd, ho, ht⟩
      refine ⟨M.edgeInv d, ?_, ?_, ?_⟩
      · have := Quotient.exact hd
        exact Quotient.sound ((mirror_faceSucc_sameCycle M d d0).2 this)
      · rw [mirror_isOuter_iff, M.toCombinatorialMap.edgeInv_invol]; exact ho
      · rw [faceType_mirror M hM hM', ht]; rfl
    · rintro ⟨d', hd, ho, ht⟩
      refine ⟨M.edgeInv d', ?_, ?_, ?_⟩
      · have := Quotient.exact hd
        exact Quotient.sound ((mirror_faceSucc_sameCycle M _ d0).1 (by
          rwa [M.toCombinatorialMap.edgeInv_invol]))
      · intro h
        exact ho ((mirror_isOuter_iff M d').2 h)
      · have := faceType_mirror M hM hM' (M.edgeInv d')
        rw [M.toCombinatorialMap.edgeInv_invol, ht] at this
        simpa using (congrArg Prod.swap this).symm

/-! ### Isomorphisms and classes -/

def dIso_mirror {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (h : DIso M M') : DIso M.mirror M'.mirror where
  e := h.e
  edgeInv := h.edgeInv
  rot d := by
    change h.e (M.rot⁻¹ d) = M'.rot⁻¹ (h.e d)
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
    simp
  missing := h.missing
  tail := h.tail
  outer d := by
    rw [mirror_isOuter_iff, mirror_isOuter_iff, h.outer, h.edgeInv]

/-- The mirror of a representative of `M_{n,ℓ,r}` is a representative of `M_{n,r,ℓ}`. -/
def mirrorRep {n ℓ r : ℕ} (M : Rep n ℓ r) : Rep n r ℓ :=
  ⟨M.1.mirror, isBipolar_mirror M.2.1, by rw [leftLen_mirror, M.2.2.2],
    by rw [rightLen_mirror, M.2.2.1]⟩

theorem mirrorRep_mirrorRep {n ℓ r : ℕ} (M : Rep n ℓ r) : mirrorRep (mirrorRep M) = M :=
  Subtype.ext (DirectedMapWithMissing.mirror_mirror M.1)

/-- Mirror on classes: `M_{n,ℓ,r} → M_{n,r,ℓ}`. -/
def mirrorClass {n ℓ r : ℕ} : Mnlr n ℓ r → Mnlr n r ℓ :=
  Quotient.map (sa := isoSetoid n ℓ r) (sb := isoSetoid n r ℓ) mirrorRep fun M M' hh => by
    obtain ⟨h⟩ := hh
    exact ⟨dIso_mirror h⟩

theorem mirrorClass_mk {n ℓ r : ℕ} (M : Rep n ℓ r) :
    mirrorClass (Quotient.mk (isoSetoid n ℓ r) M) = Quotient.mk (isoSetoid n r ℓ) (mirrorRep M) :=
  rfl

theorem mirrorClass_mirrorClass {n ℓ r : ℕ} (m : Mnlr n ℓ r) :
    mirrorClass (mirrorClass m) = m := by
  induction m using Quotient.inductionOn with
  | _ M => rw [mirrorClass_mk, mirrorClass_mk, mirrorRep_mirrorRep]

/-- `M_{n,ℓ,r} ≃ M_{n,r,ℓ}` by mirroring. -/
def mirrorClassEquiv (n ℓ r : ℕ) : Mnlr n ℓ r ≃ Mnlr n r ℓ where
  toFun := mirrorClass
  invFun := mirrorClass
  left_inv := mirrorClass_mirrorClass
  right_inv := mirrorClass_mirrorClass

/-! ### Weights -/

theorem weightRep_mirror (W : Weights) {n ℓ r : ℕ} (M : Rep n ℓ r) :
    weightRep W.dual.ω (mirrorRep M) = weightRep W.ω M := by
  unfold weightRep
  have : ∀ p : ℕ+ × ℕ+, W.dual.ω p.1 p.2 ^ faceCount (mirrorRep M).1 (mirrorRep M).2.1.noMissing p.1 p.2
      = (fun q : ℕ+ × ℕ+ => W.ω q.1 q.2 ^ faceCount M.1 M.2.1.noMissing q.1 q.2) p.swap := by
    intro p
    simp only [Weights.dual, Prod.fst_swap, Prod.snd_swap]
    rw [mirrorRep, faceCount_mirror M.1 M.2.1.noMissing]
  rw [finprod_congr this]
  exact finprod_comp_equiv (Equiv.prodComm ℕ+ ℕ+)
    (f := fun q : ℕ+ × ℕ+ => W.ω q.1 q.2 ^ faceCount M.1 M.2.1.noMissing q.1 q.2)

theorem weight_mirrorClass (W : Weights) {n ℓ r : ℕ} (m : Mnlr n ℓ r) :
    weight W.dual.ω (mirrorClass m) = weight W.ω m := by
  induction m using Quotient.inductionOn with
  | _ M => exact weightRep_mirror W M

end Mirror

end BipolarBusemann

end

end
