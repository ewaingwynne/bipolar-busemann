module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLShape

/-!
# Lemma 2.13, boundaries: the left selector (KL), corners at the vertices of `UL` (packet IN3)

If `g, f` are `UL` edges with `head g = tail f` and `phi (2 g) = 2 f`, then at `u = tail f` every
in-dart `d ≠ 2 g + 1` is followed (`phi (d xor 1)`) by an in-dart.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rotinv_val {s : KState} (h : Good s) (x : Fin (2 * s.E.length)) :
    ((kmapB s h).toCombinatorialMap.rot⁻¹ x).1 = (phiOf h ⟨x.1 ^^^ 1, xor1_lt x.2⟩).1 := by
  have e : (kmapB s h).toCombinatorialMap.rot⁻¹ x =
      (kmapB s h).toCombinatorialMap.faceSucc ((kmapB s h).toCombinatorialMap.edgeInv x) := by
    rw [FaceShape.phi_apply, CombinatorialMap.edgeInv_invol]
  rw [e]
  show ((kmapCM s h).faceSucc ((kmapCM s h).edgeInv x)).1 = _
  rw [kmapCM_faceSucc]
  rfl

theorem corner_next {s : KState} (h : Good s) (hq : QExtra s) {g f : ℕ} (hg : g < s.E.length)
    (hf : f < s.E.length) (hgf : (s.edge g).head = (s.edge f).tail)
    (hphi : s.phi? (2 * g) = some (2 * f)) {d : ℕ} (hd : d < 2 * s.E.length) (hodd : d % 2 = 1)
    (hvd : s.vt d = (s.edge f).tail) (hne : d ≠ 2 * g + 1) :
    ∃ n, s.phi? (d ^^^ 1) = some n ∧ n % 2 = 1 ∧ n ≠ d := by
  have hQ := isQ_kmapQ h hq
  have hB := QMap.fsHyp_of_isQ hQ
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  suffices hs : (phiOf h ⟨d ^^^ 1, hd1⟩).1 % 2 = 1 ∧ (phiOf h ⟨d ^^^ 1, hd1⟩).1 ≠ d from
    ⟨_, phi?_eq h ⟨d ^^^ 1, hd1⟩, hs.1, hs.2⟩
  refine ⟨?_, ?_⟩
  swap
  · intro hfix
    have hQ := isQ_kmapQ h hq
    let x1 : Fin (2 * s.E.length) := ⟨2 * g + 1, by omega⟩
    let x2 : Fin (2 * s.E.length) := ⟨d, hd⟩
    have hv1 : s.vt x1.1 = (s.edge f).tail := by
      show s.vt (2 * g + 1) = _
      rw [vt_bwd, hgf]
    have hc2 : (kmapCM s h).rot.SameCycle x1 x2 := (Good.vt_eq_iff h).mp (by rw [hv1, hvd])
    have hfx : (kmapB s h).toCombinatorialMap.rot⁻¹ x2 = x2 := by
      apply Fin.ext
      rw [rotinv_val]; exact hfix
    have hc2' : ((kmapB s h).toCombinatorialMap.rot⁻¹).SameCycle x1 x2 := by
      rw [Equiv.Perm.sameCycle_inv]; exact hc2
    obtain ⟨i, hi⟩ := hc2'.symm
    have := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfx i
    have h12 : x1 = x2 := by rw [← hi]; exact this
    exact hne (congrArg Fin.val h12).symm
  by_contra hev
  have hev' : (phiOf h ⟨d ^^^ 1, hd1⟩).1 % 2 = 0 := by omega
  let x1 : Fin (2 * s.E.length) := ⟨2 * g + 1, by omega⟩
  let x2 : Fin (2 * s.E.length) := ⟨d, hd⟩
  let p : Fin (2 * s.E.length) := ⟨2 * f, by omega⟩
  have hv1 : s.vt x1.1 = (s.edge f).tail := by
    show s.vt (2 * g + 1) = _
    rw [vt_bwd, hgf]
  have hvp : s.vt p.1 = (s.edge f).tail := by
    show s.vt (2 * f) = _
    rw [vt_fwd]
  have hns : ¬ FaceShape.IsSrc (kmapB s h) (dartTailVertex (kmapB s h) x1) := by
    rw [isSrc_iff h x1]
    intro hall
    exact hall g hg (by rw [hv1, hgf])
  have hnk : ¬ FaceShape.IsSnk (kmapB s h) (dartTailVertex (kmapB s h) x1) := by
    rw [isSnk_iff h x1]
    intro hall
    exact hall f hf hv1.symm
  have hc2 : (kmapCM s h).rot.SameCycle x1 x2 := (Good.vt_eq_iff h).mp (by rw [hv1, hvd])
  have hcp : (kmapCM s h).rot.SameCycle x1 p := (Good.vt_eq_iff h).mp (by rw [hv1, hvp])
  have hphi1 : (phiOf h ⟨x1.1 ^^^ 1, xor1_lt x1.2⟩).1 = 2 * f := by
    have e : x1.1 ^^^ 1 = 2 * g := by
      show (2 * g + 1) ^^^ 1 = _
      exact xor1_odd g
    have h1 : s.phi? (2 * g) = some (phiOf h ⟨x1.1 ^^^ 1, xor1_lt x1.2⟩).1 := by
      rw [← e]; exact phi?_eq h ⟨x1.1 ^^^ 1, xor1_lt x1.2⟩
    rw [hphi] at h1
    exact (Option.some.inj h1).symm
  have := FaceShape.two_ft_eq (M := kmapB s h) hB (x1 := x1) (x2 := x2) (p := p) hns hnk hc2 hcp
    (by show (2 * f) % 2 = 0; omega) (by show ¬ ((2 * g + 1) % 2 = 0); omega)
    (by
      show ((kmapB s h).toCombinatorialMap.rot⁻¹ x1).1 % 2 = 0
      rw [rotinv_val, hphi1]; omega)
    (by show ¬ (d % 2 = 0); omega)
    (by
      show ((kmapB s h).toCombinatorialMap.rot⁻¹ x2).1 % 2 = 0
      rw [rotinv_val]; exact hev')
  exact hne (congrArg Fin.val this).symm

end KState

end BipolarBusemann

end
