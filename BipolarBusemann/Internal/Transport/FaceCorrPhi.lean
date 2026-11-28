module

public import Mathlib
public import BipolarBusemann.Internal.Transport.WindowLabel
public import BipolarBusemann.Internal.Quadrant.BeadFaceId

/-!
# Faces of stage maps under partial isomorphisms (packet LL-T4e1, part 1)

The face permutation of a flagged rotation system is `φ = rot⁻¹ ∘ edgeInv`.

* `RFMapOn.phi`, `kRF_phi`: it is the face permutation `phiOf` of a stage;
* `partIso_phi`: for a mirror partial isomorphism `ι : PartIso A.mirror B r`,
  `ι ∘ edgeInv` intertwines `φ_A` and `φ_B⁻¹` on darts whose reverse lies in `Reach r`;
* `partIso_phi_sameCycle`: the `φ`-cycle of a dart whose reverse cycle lies in `Reach r` is transported;
* `faceIdOfDart_iff_sameCycle`: two darts off the outer cycle have the same recorded face id iff they lie on
  one `φ`-cycle;
* `face_mem_Reach`: the face of a dart lies in `Reach r` for `r` large.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- The face permutation `φ = rot⁻¹ ∘ edgeInv` of a flagged rotation system. -/
def RFMapOn.phi (A : RFMapOn D) : Equiv.Perm D := A.rot⁻¹ * A.edgeInv

theorem RFMapOn.phi_apply (A : RFMapOn D) (d : D) : A.phi d = A.rot⁻¹ (A.edgeInv d) := rfl

theorem RFMapOn.edgeInv_inv (A : RFMapOn D) : A.edgeInv⁻¹ = A.edgeInv := by
  ext x
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact (A.inv_invol x).symm

theorem RFMapOn.phi_inv_apply (A : RFMapOn D) (d : D) : A.phi⁻¹ d = A.edgeInv (A.rot d) := by
  change (A.rot⁻¹ * A.edgeInv)⁻¹ d = _
  rw [mul_inv_rev, inv_inv, A.edgeInv_inv]
  rfl

/-- The face permutation of the rotation system `kRF` is the `phiOf` of the stage. -/
theorem kRF_phi {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    (kRF s hs r0).phi = phiOf hs := by
  change ((alphaPerm s.E.length * (phiOf hs)⁻¹)⁻¹) * alphaPerm s.E.length = phiOf hs
  rw [mul_inv_rev, inv_inv, alphaPerm_inv, mul_assoc, alphaPerm_mul_self, mul_one]

namespace PartIso

variable {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}

/-- **`φ` under a mirror partial isomorphism**: with `e = ι ∘ edgeInv`, `e (φ_A d) = φ_B⁻¹ (e d)`. -/
theorem phi_step (h : PartIso A.mirror B r ι) {d : D} (hd : A.edgeInv d ∈ A.Reach r) :
    ι (A.edgeInv (A.phi d)) = B.phi⁻¹ (ι (A.edgeInv d)) := by
  have hr : A.rot⁻¹ (A.edgeInv d) ∈ A.Reach r :=
    (Reach_rot_iff A r _).2 (by simpa using hd)
  have h1 : ι (A.edgeInv (A.phi d)) = B.edgeInv (ι (A.rot⁻¹ (A.edgeInv d))) :=
    h.inv _ (by rw [RFMapOn.Reach_mirror]; exact hr)
  have h2 : ι (A.rot⁻¹ (A.edgeInv d)) = B.rot (ι (A.edgeInv d)) :=
    h.rot _ (by rw [RFMapOn.Reach_mirror]; exact hd)
  rw [h1, h2, B.phi_inv_apply]

/-- Every dart of the `φ_A`-cycle of `d` has its reverse in `Reach r`. -/
def CycIn (A : RFMapOn D) (r : ℕ) (d : D) : Prop :=
  ∀ x, A.phi.SameCycle d x → A.edgeInv x ∈ A.Reach r

theorem phi_pow (h : PartIso A.mirror B r ι) {d : D} (hc : CycIn A r d) (n : ℕ) :
    ι (A.edgeInv ((A.phi ^ n) d)) = ((B.phi⁻¹) ^ n) (ι (A.edgeInv d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
      h.phi_step (hc _ ⟨(n : ℤ), by simp⟩), ih]

/-- **Cycles correspond.**  If the `φ_A`-cycle of `d` is inside the reach (reversed), then a dart `x` with
reversed dart in `Reach r` lies on the cycle of `d` iff the images lie on one `φ_B`-cycle. -/
theorem phi_sameCycle_iff (h : PartIso A.mirror B r ι) {d x : D} (hc : CycIn A r d)
    (hx : A.edgeInv x ∈ A.Reach r) :
    A.phi.SameCycle d x ↔ B.phi.SameCycle (ι (A.edgeInv d)) (ι (A.edgeInv x)) := by
  constructor
  · intro hdx
    obtain ⟨n, -, rfl⟩ := hdx.exists_pow_eq'
    rw [← Equiv.Perm.sameCycle_inv]
    exact ⟨(n : ℤ), by rw [zpow_natCast, h.phi_pow hc n]⟩
  · intro hB
    rw [← Equiv.Perm.sameCycle_inv] at hB
    obtain ⟨n, -, hn⟩ := hB.exists_pow_eq'
    rw [← h.phi_pow hc n] at hn
    have hin : A.edgeInv ((A.phi ^ n) d) = A.edgeInv x := by
      refine h.inj ?_ ?_ hn
      · rw [RFMapOn.Keep_mirror]; exact Or.inl (hc _ ⟨(n : ℤ), by simp⟩)
      · rw [RFMapOn.Keep_mirror]; exact Or.inl hx
    have : (A.phi ^ n) d = x := by
      have := congrArg A.edgeInv hin
      rwa [A.inv_invol, A.inv_invol] at this
    exact ⟨(n : ℤ), by rw [zpow_natCast, this]⟩

/-- Every dart on the `φ_B`-cycle of `ι (edgeInv d)` is the image of a dart on the `φ_A`-cycle of `d`. -/
theorem phi_cycle_surj (h : PartIso A.mirror B r ι) {d : D} (hc : CycIn A r d) {y : D'}
    (hy : B.phi.SameCycle (ι (A.edgeInv d)) y) :
    ∃ x, A.phi.SameCycle d x ∧ y = ι (A.edgeInv x) := by
  rw [← Equiv.Perm.sameCycle_inv] at hy
  obtain ⟨n, -, hn⟩ := hy.exists_pow_eq'
  rw [← h.phi_pow hc n] at hn
  exact ⟨(A.phi ^ n) d, ⟨(n : ℤ), by simp⟩, hn.symm⟩

end PartIso

/-! ### The recorded face id and the `φ`-cycle -/

/-- **Same recorded face iff same `φ`-cycle** (for darts off the outer cycle of a reachable state). -/
theorem faceIdOfDart_iff_sameCycle {s : KState} (hs : Good s) (hsh : FacesShape s)
    {d d' : Fin (2 * s.E.length)} (hd : d.1 ∉ s.outerCycle) (hd' : d'.1 ∉ s.outerCycle) :
    faceIdOfDart s d.1 = faceIdOfDart s d'.1 ↔ (phiOf hs).SameCycle d d' := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs d.2 hd
  obtain ⟨rl', hrl', hdl'⟩ := Emb.face_dart hs d'.2 hd'
  obtain ⟨lam, T, hl, -⟩ := hsh rl hrl
  obtain ⟨lam', T', hl', -⟩ := hsh rl' hrl'
  have e1 := faceIdOfDart_eq hs hsh hrl hl hdl
  have e2 := faceIdOfDart_eq hs hsh hrl' hl' hdl'
  constructor
  · intro he
    rw [e1, e2] at he
    have hlam : lam = lam' := Option.some.inj he
    subst hlam
    have hc : faceCycle rl = faceCycle rl' := by
      have e1 := faceCycle_getLast? hl
      have e2 := faceCycle_getLast? hl'
      have hnd := hs.perm.nodup_iff.mpr List.nodup_range
      have hm1 : 2 * lam + 1 ∈ faceCycle rl := List.mem_of_getLast? e1
      have hm2 : 2 * lam + 1 ∈ faceCycle rl' := List.mem_of_getLast? e2
      exact CycPart.cyc_unique hnd (faceCycle_mem_cycles hrl) (faceCycle_mem_cycles hrl') hm1 hm2
    exact CycPart.sameCycle_of_mem hs.perm (faceCycle_mem_cycles hrl) hdl (hc ▸ hdl')
  · intro hcyc
    have : d'.1 ∈ faceCycle rl := CycPart.mem_of_sameCycle hs.perm (faceCycle_mem_cycles hrl) hdl hcyc
    rw [e1, ← faceIdOfDart_eq hs hsh hrl hl this]

/-- Every dart of a good stage map lies in `Reach r` for `r` large. -/
theorem exists_reach_all {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    ∃ r, ∀ d : Fin (2 * s.E.length), d ∈ (kRF s hs r0).Reach r := by
  choose n hn using fun d => exists_reach_of_good hs r0 d
  refine ⟨Finset.univ.sup n, fun d => ?_⟩
  exact Reach_mono _ (Finset.le_sup (Finset.mem_univ d)) (hn d)

/-- **The face of a dart lies in `Reach r` for `r` large.** -/
theorem face_mem_Reach {s : KState} (hs : Good s) (r0 d : Fin (2 * s.E.length)) :
    ∃ r, ∀ x : Fin (2 * s.E.length), (phiOf hs).SameCycle d x → x ∈ (kRF s hs r0).Reach r := by
  obtain ⟨r, hr⟩ := exists_reach_all hs r0
  exact ⟨r, fun x _ => hr x⟩

end BipolarBusemann

end
