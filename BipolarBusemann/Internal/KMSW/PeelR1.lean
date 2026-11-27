module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQGen

/-!
# Edge deletion for `Plan.mkMap`: rotation orbits (packet K5c, part 1)

Generic facts on the peeled map `Plan.mkMap h` of a well-formed plan.  The plan is *junction-regular*
(`Plan.Junc`): the new face permutation `psi` agrees with `φ` on every surviving dart except at finitely
many *junctions* `e`, where `psi e = φ x` and `φ e = α x` for a deleted dart `x`.  Under `Junc` the new
rotation of a surviving dart `d` is `rot d` if that dart survives and `rot (rot d)` otherwise (the dart
`rot d` being deleted).  Hence the vertices of the peeled map are the rotation orbits of `M` that contain a
surviving dart (`sameCycle_keptRot_iff`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

namespace Plan

/-- The plan is *junction-regular*: at every surviving dart `e`, `psi e = φ e`, or `psi e = φ x` and
`φ e = α x` for a deleted dart `x`. -/
def Junc (M : QMap D) (P : Plan D) : Prop :=
  ∀ e, ¬ P.rem M e → P.psi M e = M.B.toCombinatorialMap.faceSucc e ∨
    ∃ x, P.rem M x ∧ P.psi M e = M.B.toCombinatorialMap.faceSucc x ∧
      M.B.toCombinatorialMap.faceSucc e = M.B.toCombinatorialMap.edgeInv x

theorem rot_faceSucc (M : QMap D) (z : D) :
    M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.faceSucc z) =
      M.B.toCombinatorialMap.edgeInv z := by
  rw [FaceShape.phi_apply]; simp

theorem rem_of_edgeInv {z : D} (hz : P.rem M z) : P.rem M (M.B.toCombinatorialMap.edgeInv z) :=
  (P.rem_edgeInv M z).mpr hz

theorem keptRot_val (h : P.OK M) (d : P.Kept M) :
    (((keptCM h).rot d : P.Kept M) : D) =
      M.B.toCombinatorialMap.edgeInv (((keptPsi h)⁻¹ d : P.Kept M) : D) := rfl

theorem psi_inv_val (h : P.OK M) (d : P.Kept M) :
    P.psi M (((keptPsi h)⁻¹ d : P.Kept M) : D) = d.1 := by
  have := keptPsi_val h ((keptPsi h)⁻¹ d)
  have h0 : (keptPsi h) ((keptPsi h)⁻¹ d) = d := by simp
  rw [h0] at this
  exact this.symm

/-- **The new rotation** of a surviving dart, under junction-regularity. -/
theorem rot_cases (h : P.OK M) (hJ : Junc M P) (d : P.Kept M) :
    (¬ P.rem M (M.B.toCombinatorialMap.rot d.1) ∧
        ((keptCM h).rot d : P.Kept M).1 = M.B.toCombinatorialMap.rot d.1) ∨
      (P.rem M (M.B.toCombinatorialMap.rot d.1) ∧
        ¬ P.rem M (M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.rot d.1)) ∧
        ((keptCM h).rot d : P.Kept M).1 =
          M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.rot d.1) ∧
        ∃ e : P.Kept M, P.rem M (M.B.toCombinatorialMap.faceSucc e.1) ∧
          ((keptCM h).rot d : P.Kept M).1 = M.B.toCombinatorialMap.edgeInv e.1) := by
  set e : P.Kept M := (keptPsi h)⁻¹ d with he
  have hpsi : P.psi M e.1 = d.1 := psi_inv_val h d
  have hrot : ((keptCM h).rot d : P.Kept M).1 = M.B.toCombinatorialMap.edgeInv e.1 := rfl
  rcases hJ e.1 e.2 with h1 | ⟨x, hx, h2, h3⟩
  · left
    have hd : d.1 = M.B.toCombinatorialMap.faceSucc e.1 := hpsi.symm.trans h1
    have : M.B.toCombinatorialMap.rot d.1 = M.B.toCombinatorialMap.edgeInv e.1 := by
      rw [hd, rot_faceSucc]
    refine ⟨?_, by rw [hrot, this]⟩
    rw [this, P.rem_edgeInv M]; exact e.2
  · right
    have hd : d.1 = M.B.toCombinatorialMap.faceSucc x := hpsi.symm.trans h2
    have r1 : M.B.toCombinatorialMap.rot d.1 = M.B.toCombinatorialMap.edgeInv x := by
      rw [hd, rot_faceSucc]
    have r2 : M.B.toCombinatorialMap.rot (M.B.toCombinatorialMap.edgeInv x) =
        M.B.toCombinatorialMap.edgeInv e.1 := by
      rw [← h3, rot_faceSucc]
    refine ⟨by rw [r1]; exact rem_of_edgeInv hx, ?_, ?_, e, ?_, hrot⟩
    · rw [r1, r2, P.rem_edgeInv M]; exact e.2
    · rw [hrot, r1, r2]
    · rw [h3]; exact rem_of_edgeInv hx

variable {h : P.OK M}

/-- Rotation orbits of the peeled map lie in rotation orbits of `M`. -/
theorem sameCycle_rot_of_keptRot (hJ : Junc M P) {x y : P.Kept M}
    (hxy : (keptCM h).rot.SameCycle x y) : M.B.toCombinatorialMap.rot.SameCycle x.1 y.1 := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set z := ((keptCM h).rot ^ n) x
    refine ih.trans ?_
    rcases rot_cases h hJ z with ⟨-, h2⟩ | ⟨-, -, h2, -⟩
    · rw [h2]; exact Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _)
    · rw [h2]
      exact (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _)).trans
        (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _))

theorem sameCycle_keptRot_aux (hJ : Junc M P) (y : P.Kept M) :
    ∀ (n : ℕ) (x : P.Kept M), (M.B.toCombinatorialMap.rot ^ n) x.1 = y.1 →
      (keptCM h).rot.SameCycle x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    rcases n with _ | n
    · have : x = y := Subtype.ext (by simpa using hn)
      rw [this]
    · rw [pow_succ, Equiv.Perm.mul_apply] at hn
      rcases rot_cases h hJ x with ⟨hk, h2⟩ | ⟨hr, hk, h2, -⟩
      · have h3 := ih n (by omega) ⟨_, hk⟩ hn
        have h4 : (keptCM h).rot x = ⟨_, hk⟩ := Subtype.ext h2
        rw [← h4] at h3
        exact Equiv.Perm.sameCycle_apply_left.mp h3
      · rcases n with _ | n
        · exact absurd (by simpa using hn ▸ y.2) (not_not.mpr hr)
        · rw [pow_succ, Equiv.Perm.mul_apply] at hn
          have h3 := ih n (by omega) ⟨_, hk⟩ hn
          have h4 : (keptCM h).rot x = ⟨_, hk⟩ := Subtype.ext h2
          rw [← h4] at h3
          exact Equiv.Perm.sameCycle_apply_left.mp h3

theorem sameCycle_keptRot_of_rot (hJ : Junc M P) {x y : P.Kept M}
    (hxy : M.B.toCombinatorialMap.rot.SameCycle x.1 y.1) : (keptCM h).rot.SameCycle x y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  exact sameCycle_keptRot_aux hJ y n x hn

theorem sameCycle_keptRot_iff (hJ : Junc M P) (x y : P.Kept M) :
    (keptCM h).rot.SameCycle x y ↔ M.B.toCombinatorialMap.rot.SameCycle x.1 y.1 :=
  ⟨sameCycle_rot_of_keptRot hJ, sameCycle_keptRot_of_rot hJ⟩

end Plan

end QMap

end BipolarBusemann

end
