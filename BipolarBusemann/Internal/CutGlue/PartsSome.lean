module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PartsMembership
public import BipolarBusemann.Internal.CutGlue.IsoParts
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# The part functions are `some` (packet CG6, part 9)

For every class `c : Mnlr n ℓ r` and `X : XDPKind`:

* `geodLen? X c = some h`, `leftPart? X c = some ⟨n', ℓ, h, [A]⟩` and
  `rightPart? X c = some ⟨n'', h, r, [B]⟩`, where `A` is a representative whose right boundary is
  its unique XDP geodesic (`IsMLRep`) and `B` one whose left boundary is an XDP geodesic
  (`IsMRRep`) (`parts_spec`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M' : DirectedMapWithMissing (Fin N')}

theorem exists_rep_of_bipolar' (hb : IsBipolar M') {ℓ r : ℕ} (hl : leftLen M' = ℓ)
    (hr : rightLen M' = r) : ∃ (n : ℕ) (R : Rep n ℓ r), Nonempty (DIso R.1 M') := by
  subst hl hr
  exact exists_rep_of_bipolar hb

/-- Isomorphic representatives give equal elements of `MAll`. -/
theorem mall_eq_of_diso {n n' ℓ ℓ' r r' : ℕ} (A : Rep n ℓ r) (B : Rep n' ℓ' r')
    (h : DIso A.1 B.1) :
    (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) A⟩ : MAll) =
      ⟨n', ℓ', r', Quotient.mk (isoSetoid n' ℓ' r') B⟩ := by
  have hn : n = n' := by
    have := Fintype.card_congr h.e
    simp at this
    omega
  subst hn
  have hl : ℓ = ℓ' := by rw [← A.2.2.1, ← B.2.2.1, leftLen_diso h]
  have hr : r = r' := by rw [← A.2.2.2, ← B.2.2.2, rightLen_diso h]
  subst hl hr
  exact congrArg _ (congrArg _ (congrArg _ (Quotient.sound ⟨h⟩)))

variable {n ℓ r : ℕ}

theorem parts_spec_rep (X : XDPKind) (M : Rep n ℓ r) :
    ∃ h : ℕ, geodLen? X (Quotient.mk (isoSetoid n ℓ r) M) = some h ∧
      (∃ (n' : ℕ) (A : Rep n' ℓ h),
        leftPart? X (Quotient.mk (isoSetoid n ℓ r) M) =
          some ⟨n', ℓ, h, Quotient.mk (isoSetoid n' ℓ h) A⟩ ∧ IsMLRep X A.1) ∧
      (∃ (n' : ℕ) (B : Rep n' h r),
        rightPart? X (Quotient.mk (isoSetoid n ℓ r) M) =
          some ⟨n', h, r, Quotient.mk (isoSetoid n' h r) B⟩ ∧ IsMRRep X B.1) := by
  have hB : IsBipolar M.1 := M.2.1
  obtain ⟨h, hgl, hall, -⟩ := geodLen?_eq_some_length X M
  obtain ⟨P, hL, hLu⟩ := existsUnique_leftmostGeodesic hB X
  have hlen : P.length = h := hall P hL.1
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  refine ⟨h, hgl, ?_, ?_⟩
  · obtain ⟨N', M', ι, hR, hr, hmark, hbip, hll, hrl⟩ := exists_cutLeft hB hSS
    obtain ⟨n', A, ⟨hdA⟩⟩ := exists_rep_of_bipolar' hbip (hl := hll.trans M.2.2.1)
      (hrl.trans hlen)
    refine ⟨n', A, ?_, isMLRep_of_diso (dsymm hdA) (cutLeft_isML hB hL hR hr hmark)⟩
    refine (leftPart?_eq_some_iff X M _).mpr ?_
    refine ⟨⟨P, hL, N', M', ι, hR, hr, hmark, A, rfl, ⟨hdA⟩⟩, ?_⟩
    rintro ⟨n2, ℓ2, h2, c2⟩ ⟨P2, hL2, N2, M2, ι2, hR2, hr2, hmark2, M'', hy, ⟨hd2⟩⟩
    have hP2 : P2 = P := hLu P2 hL2
    subst hP2
    obtain ⟨hiso⟩ := cutLeft_diso hB hSS hR hr hmark hR2 hr2 hmark2
    have hfull : DIso M''.1 A.1 := dtrans hd2 (dtrans (dsymm hiso) (dsymm hdA))
    dsimp only at M'' hy
    rw [hy]
    exact mall_eq_of_diso M'' A hfull
  · obtain ⟨N', M', ι, hR, hr, hmark, hbip, hll, hrl⟩ := exists_cutRight hB hSS
    obtain ⟨n', B, ⟨hdB⟩⟩ := exists_rep_of_bipolar' hbip (hl := hll.trans hlen)
      (hrl.trans M.2.2.2)
    refine ⟨n', B, ?_, isMRRep_of_diso (dsymm hdB) (cutRight_isMR hB hL hR hr hmark)⟩
    refine (rightPart?_eq_some_iff X M _).mpr ?_
    refine ⟨⟨P, hL, N', M', ι, hR, hr, hmark, B, rfl, ⟨hdB⟩⟩, ?_⟩
    rintro ⟨n2, ℓ2, h2, c2⟩ ⟨P2, hL2, N2, M2, ι2, hR2, hr2, hmark2, M'', hy, ⟨hd2⟩⟩
    have hP2 : P2 = P := hLu P2 hL2
    subst hP2
    obtain ⟨hiso⟩ := cutRight_diso hB hSS hR hr hmark hR2 hr2 hmark2
    have hfull : DIso M''.1 B.1 := dtrans hd2 (dtrans (dsymm hiso) (dsymm hdB))
    dsimp only at M'' hy
    rw [hy]
    exact mall_eq_of_diso M'' B hfull

theorem parts_spec (X : XDPKind) (c : Mnlr n ℓ r) :
    ∃ h : ℕ, geodLen? X c = some h ∧
      (∃ (n' : ℕ) (A : Rep n' ℓ h),
        leftPart? X c = some ⟨n', ℓ, h, Quotient.mk (isoSetoid n' ℓ h) A⟩ ∧ IsMLRep X A.1) ∧
      (∃ (n' : ℕ) (B : Rep n' h r),
        rightPart? X c = some ⟨n', h, r, Quotient.mk (isoSetoid n' h r) B⟩ ∧ IsMRRep X B.1) := by
  induction c using Quotient.inductionOn with
  | _ M => exact parts_spec_rep X M

theorem leftPart?_isSome (X : XDPKind) (c : Mnlr n ℓ r) : (leftPart? X c).isSome := by
  obtain ⟨h, -, ⟨n', A, hA, -⟩, -⟩ := parts_spec X c
  rw [hA]; rfl

theorem rightPart?_isSome (X : XDPKind) (c : Mnlr n ℓ r) : (rightPart? X c).isSome := by
  obtain ⟨h, -, -, ⟨n', B, hB, -⟩⟩ := parts_spec X c
  rw [hB]; rfl

end CutGlue

end BipolarBusemann

end
