module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Sel
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Internal.Infinite.LocalInt
public import BipolarBusemann.Frozen.KMSW.KState_isLeftIn
public import BipolarBusemann.Frozen.KMSW.KState_isRightIn
public import BipolarBusemann.Frozen.KMSW.KState_leftIn
public import BipolarBusemann.Frozen.KMSW.KState_rightIn
public import BipolarBusemann.Frozen.KMSW.KState_inDarts
public import BipolarBusemann.Frozen.KMSW.KState_presentBwd
public import BipolarBusemann.Internal.Infinite.LocalOut
public import BipolarBusemann.Internal.Boundary.SelLStep
public import BipolarBusemann.Internal.Boundary.SelRStep

/-!
# Stage selectors are rotation-system selectors at interior vertices (packet LL-T4b)

For a reachable state `s`, `kRF s hs r0` is its rooted flagged rotation system on the darts
`Fin (2 * |E|)`.  At a vertex off the outer cycle (`IntV`), the four stage dart predicates
`KState.isLeftOut`, `isRightOut`, `isLeftIn`, `isRightIn` agree with the rotation-system predicates
`RFMapOn.isLeftOut` etc. of `kRF`, and consequently the selectors `KState.leftOut`, `rightOut`,
`leftIn`, `rightIn` read off the unique selected dart (`RFMapOn.IsSel`) in the rotation orbit of any
dart at the vertex.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Ball

namespace KState

theorem rightNb_eq_rot_inv {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) : s.rightNb d.1 = some (((kRF s hs r0).rot)⁻¹ d).1 := by
  unfold rightNb
  have h := phi?_eq hs ⟨d.1 ^^^ 1, xor1_lt d.2⟩
  rw [h]
  congr 2

theorem presentFwd_eq_tail {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) : s.presentFwd d.1 = (kRF s hs r0).tail d := by
  apply Bool.eq_iff_iff.mpr
  rw [presentFwd_iff d.2]
  simp [kRF]

theorem presentBwd_eq {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) :
    s.presentBwd d.1 = (kRF s hs r0).tail ((kRF s hs r0).edgeInv d) := by
  have h := presentFwd_eq_tail hs r0 ((kRF s hs r0).edgeInv d)
  rw [← h]
  apply Bool.eq_iff_iff.mpr
  have e : ((kRF s hs r0).edgeInv d).1 = d.1 ^^^ 1 := rfl
  rw [e, presentBwd_iff d.2, presentFwd_iff (xor1_lt d.2), xor1_div]
  have := xor1_mod_ne d.1
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem fin_beq_val {n : ℕ} (a b : Fin n) : (a.1 == b.1) = (a == b) := by
  apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]

theorem isLeftOut_eq_of_interior {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) (hv : IntV s (s.vt d.1)) :
    s.isLeftOut d.1 = (kRF s hs r0).isLeftOut d := by
  have h1 := IntV.not_outer hv rfl
  unfold KState.isLeftOut RFMapOn.isLeftOut
  rw [presentFwd_eq_tail hs r0 d, kRF_leftNb hs r0 d]
  dsimp only
  rw [presentFwd_eq_tail hs r0 ((kRF s hs r0).rot d)]
  simp [h1, fin_beq_val]

theorem isRightIn_eq_of_interior {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) (hv : IntV s (s.vt d.1)) :
    s.isRightIn d.1 = (kRF s hs r0).isRightIn d := by
  have h1 := IntV.not_outer hv rfl
  unfold KState.isRightIn RFMapOn.isRightIn
  rw [presentBwd_eq hs r0 d, kRF_leftNb hs r0 d]
  dsimp only
  rw [presentBwd_eq hs r0 ((kRF s hs r0).rot d)]
  simp [h1, fin_beq_val]

theorem isRightOut_eq_of_interior {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) (hv : IntV s (s.vt d.1)) :
    s.isRightOut d.1 = (kRF s hs r0).isRightOut d := by
  have h1 := IntV.xor1_not_outer hs hv rfl
  unfold KState.isRightOut RFMapOn.isRightOut
  rw [presentFwd_eq_tail hs r0 d, rightNb_eq_rot_inv hs r0 d]
  dsimp only
  rw [presentFwd_eq_tail hs r0 (((kRF s hs r0).rot)⁻¹ d)]
  simp [h1, fin_beq_val]

theorem isLeftIn_eq_of_interior {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) (hv : IntV s (s.vt d.1)) :
    s.isLeftIn d.1 = (kRF s hs r0).isLeftIn d := by
  have h1 := IntV.xor1_not_outer hs hv rfl
  unfold KState.isLeftIn RFMapOn.isLeftIn
  rw [presentBwd_eq hs r0 d, rightNb_eq_rot_inv hs r0 d]
  dsimp only
  rw [presentBwd_eq hs r0 (((kRF s hs r0).rot)⁻¹ d)]
  simp [h1, fin_beq_val]

end KState

end BipolarBusemann

end
