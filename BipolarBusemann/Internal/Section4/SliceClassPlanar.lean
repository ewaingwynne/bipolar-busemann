module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceClassRestr
public import DirectedDistances.PlanarMap.PlanarFaceCycleSpace
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound

/-!
# A connected restriction of a planar map is planar (packet B8b)

Let `M'` be a restriction of the planar combinatorial map `M` to an `edgeInv`-closed dart set (first return of the
rotation).  If `M'` is connected, it is planar.  The proof is the cycle-space criterion
(`eulerChar_eq_two_iff_range_faceBoundary_eq_cycleSpace`): a cycle of `M'` lifts to a cycle of `M` (zero off the
darts of `M'`), which is a sum of faces of `M` (`planar_cycle_eq_faceBoundary`); the face set is constant along
the edges outside the dart set (the lifted cycle vanishes there), hence descends to the faces of `M'`, which are
glued from faces of `M` across such edges (`rcm_face_step`).

* `rcm_planar_of_restriction`: the statement for a first-return embedding `FirstRetCM`;
* `isPlanar_restrictCM`: the corollary for `CutGlue.restrictCM`.
-/

@[expose] public section

noncomputable section

open scoped Classical
open DirectedDistances.PlanarMap

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann.CutGlue

variable {N N' : ℕ} {M : CombinatorialMap (Fin N)} {M' : CombinatorialMap (Fin N')} {ι : Fin N' ↪ Fin N}

/-- first return clause at the level of combinatorial maps -/
def FirstRetCM (M : CombinatorialMap (Fin N)) (M' : CombinatorialMap (Fin N')) (ι : Fin N' ↪ Fin N) : Prop :=
  ∀ d, ∃ k, 0 < k ∧ M.rot^[k] (ι d) = ι (M'.rot d) ∧
    ∀ j, 0 < j → j < k → M.rot^[j] (ι d) ∉ Set.range ι

theorem rcm_sameCycle_iterate {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) (k : ℕ) :
    π.SameCycle x (π^[k] x) :=
  ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

theorem rcm_fr_step (h : FirstRetCM M M' ι) (a : Fin N') :
    M.rot.SameCycle (ι a) (ι (M'.rot a)) := by
  obtain ⟨k, -, hk, -⟩ := h a
  rw [← hk]
  exact rcm_sameCycle_iterate _ _ _

theorem rcm_fr_pow (h : FirstRetCM M M' ι) (n : ℕ) (a : Fin N') :
    M.rot.SameCycle (ι a) (ι ((M'.rot ^ n) a)) := by
  induction n generalizing a with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ]
    exact (rcm_fr_step h a).trans (ih (M'.rot a))

theorem rcm_sameCycle_of (h : FirstRetCM M M' ι) {a b : Fin N'}
    (hab : M'.rot.SameCycle a b) : M.rot.SameCycle (ι a) (ι b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  exact rcm_fr_pow h n a

theorem rcm_iterate (h : FirstRetCM M M' ι) (m : ℕ) :
    ∀ (a b : Fin N'), M.rot^[m] (ι a) = ι b → M'.rot.SameCycle a b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : a = b := ι.injective (by simpa using hm)
      subst this; exact Equiv.Perm.SameCycle.refl _ _
    · obtain ⟨k, hk0, hk, hmin⟩ := h a
      have hkm : k ≤ m := by
        by_contra hlt
        exact hmin m hpos (by omega) ⟨b, hm.symm⟩
      have h2 : M.rot^[m - k] (ι (M'.rot a)) = ι b := by
        rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkm]; exact hm
      exact (Equiv.Perm.SameCycle.refl _ _ |>.apply_right).trans (ih (m - k) (by omega) _ _ h2)
        |> fun h' => by simpa using h'

theorem rcm_sameCycle_iff (h : FirstRetCM M M' ι) (a b : Fin N') :
    M'.rot.SameCycle a b ↔ M.rot.SameCycle (ι a) (ι b) := by
  refine ⟨rcm_sameCycle_of h, fun hab => ?_⟩
  obtain ⟨m, hm⟩ := hab.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hm
  exact rcm_iterate h m a b hm

section Lift

theorem rcm_ec_inv {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (d : D') :
    edgeClass M (M.edgeInv d) = edgeClass M d := by
  apply Quotient.sound
  exact (CombinatorialMap.edgeInv_sameCycle_iff M (M.edgeInv d) d).2
    (Or.inr (M.edgeInv_invol d).symm)

theorem rcm_fc_succ {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (d : D') :
    faceClass M (M.faceSucc d) = faceClass M d := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

theorem rcm_vc_eq_iff {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (a b : D') :
    vertexClass M a = vertexClass M b ↔ M.rot.SameCycle a b :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid M.rot)

/-- The dart function of the lift of a cycle of the restriction to the ambient map. -/
def rcm_gfun (ι : Fin N' ↪ Fin N) (z : EdgeSpace M') (d : Fin N) : ZMod 2 :=
  if h : d ∈ Set.range ι then z (edgeClass M' h.choose) else 0

theorem rcm_gfun_ι (z : EdgeSpace M') (a : Fin N') : rcm_gfun (M' := M') ι z (ι a) = z (edgeClass M' a) := by
  have h : ι a ∈ Set.range ι := ⟨a, rfl⟩
  unfold rcm_gfun; rw [dif_pos h]
  have : h.choose = a := ι.injective h.choose_spec
  rw [this]

theorem rcm_gfun_not (z : EdgeSpace M') {d : Fin N} (h : d ∉ Set.range ι) : rcm_gfun (M' := M') ι z d = 0 := by
  unfold rcm_gfun; rw [dif_neg h]

theorem rcm_gfun_inv (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) (z : EdgeSpace M') (d : Fin N) :
    rcm_gfun (M' := M') ι z (M.edgeInv d) = rcm_gfun (M' := M') ι z d := by
  by_cases h : d ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := h
    rw [← hα, rcm_gfun_ι, rcm_gfun_ι, rcm_ec_inv]
  · have h' : M.edgeInv d ∉ Set.range ι := by
      rintro ⟨b, hb⟩
      apply h
      refine ⟨M'.edgeInv b, ?_⟩
      rw [hα, hb, M.edgeInv_invol]
    rw [rcm_gfun_not z h, rcm_gfun_not z h']

/-- The lift of a cycle of the restriction to an edge function of the ambient map. -/
def rcm_zlift (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) (z : EdgeSpace M') : EdgeSpace M :=
  fun q => Quotient.lift (rcm_gfun (M' := M') ι z) (fun a b hab => by
    rcases (CombinatorialMap.edgeInv_sameCycle_iff M a b).1 hab with h | h
    · rw [h]
    · rw [h]; exact (rcm_gfun_inv hα z a).symm) q

theorem rcm_zlift_edge (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) (z : EdgeSpace M') (d : Fin N) :
    rcm_zlift hα z (edgeClass M d) = rcm_gfun (M' := M') ι z d := rfl

theorem rcm_sum_lift (z : EdgeSpace M') (v : CombinatorialMap.VertexQuotient M) :
    ∑ d : Fin N, (if vertexClass M d = v then rcm_gfun (M' := M') ι z d else 0) =
      ∑ a : Fin N', if vertexClass M (ι a) = v then z (edgeClass M' a) else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)), Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a _
    rw [rcm_gfun_ι]
  · intro a _ b _ h; exact ι.injective h
  · intro d _ hd
    have : d ∉ Set.range ι := fun ⟨a, ha⟩ => hd (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
    simp [rcm_gfun_not z this]

theorem rcm_vb_lift (hF : FirstRetCM M M' ι) (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d))
    (z : EdgeSpace M') (hz : vertexBoundary M' z = 0) : vertexBoundary M (rcm_zlift hα z) = 0 := by
  funext v
  show (∑ d : Fin N, if vertexClass M d = v then rcm_zlift hα z (edgeClass M d) else 0) = 0
  simp only [rcm_zlift_edge]
  rw [rcm_sum_lift]
  by_cases hex : ∃ a0, vertexClass M (ι a0) = v
  · obtain ⟨a0, ha0⟩ := hex
    have h0 : (∑ a : Fin N', if vertexClass M' a = vertexClass M' a0 then z (edgeClass M' a) else 0)
        = 0 := congrFun hz (vertexClass M' a0)
    refine Eq.trans (Finset.sum_congr rfl ?_) h0
    intro a _
    have : vertexClass M (ι a) = v ↔ vertexClass M' a = vertexClass M' a0 := by
      rw [← ha0, rcm_vc_eq_iff, rcm_vc_eq_iff, rcm_sameCycle_iff hF]
    simp only [this]
  · push Not at hex
    apply Finset.sum_eq_zero
    intro a _
    simp [hex a]

end Lift

section Main

theorem rcm_two_add_eq {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-- The face-constancy step: the face successor of the restriction does not change the class of the
function `T` on the faces of the ambient map. -/
theorem rcm_face_step (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) (hF : FirstRetCM M M' ι)
    (T : FaceSpace M)
    (hTc : ∀ d, d ∉ Set.range ι → T (faceClass M d) = T (faceClass M (M.edgeInv d)))
    (a : Fin N') :
    T (faceClass M (ι (M'.faceSucc a))) = T (faceClass M (ι a)) := by
  set c := M'.faceSucc a with hc
  have hrc : M'.rot c = M'.edgeInv a := by
    rw [hc]; show M'.rot ((M'.rot⁻¹ * M'.edgeInv) a) = _
    simp
  obtain ⟨k, hk0, hk, hmin⟩ := hF c
  rw [hrc, hα] at hk
  -- face of y_j equals face of the reverse of y_{j+1}
  have hstep : ∀ j, faceClass M (M.rot^[j] (ι c)) = faceClass M (M.edgeInv (M.rot^[j + 1] (ι c))) := by
    intro j
    have h1 : M.rot^[j] (ι c) = M.faceSucc (M.edgeInv (M.rot^[j + 1] (ι c))) := by
      show _ = (M.rot⁻¹ * M.edgeInv) (M.edgeInv (M.rot^[j + 1] (ι c)))
      rw [Equiv.Perm.mul_apply, M.edgeInv_invol, Function.iterate_succ_apply']
      simp
    rw [h1, rcm_fc_succ]
  have hP : ∀ j, 1 ≤ j → j ≤ k →
      T (faceClass M (ι c)) = T (faceClass M (M.edgeInv (M.rot^[j] (ι c)))) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have := hstep 0
      simpa using congrArg T this
    | succ j hj ih =>
      intro hjk
      have hjk' : j < k := by omega
      have hnot := hmin j (by omega) hjk'
      rw [ih (by omega)]
      exact (hTc _ hnot).symm.trans (congrArg T (hstep j))
  exact (hP k hk0 le_rfl).trans (by rw [hk, M.edgeInv_invol])

/-- **A connected restriction of a planar map is planar.** -/
theorem rcm_planar_of_restriction [Nonempty (Fin N')] (hM : M.IsPlanar)
    (hα : ∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) (hF : FirstRetCM M M' ι)
    (hconn : M'.IsConnected) : M'.IsPlanar := by
  refine ⟨hconn, ?_⟩
  rw [eulerChar_eq_two_iff_range_faceBoundary_eq_cycleSpace M' hconn]
  apply le_antisymm (faceBoundary_range_le_cycleSpace M')
  intro z hz
  have hz' : vertexBoundary M' z = 0 := LinearMap.mem_ker.1 hz
  obtain ⟨T, hT⟩ := planar_cycle_eq_faceBoundary M hM (rcm_zlift hα z) (rcm_vb_lift hF hα z hz')
  have hTc : ∀ d, d ∉ Set.range ι → T (faceClass M d) = T (faceClass M (M.edgeInv d)) := by
    intro d hd
    have h1 : faceBoundary M T (edgeClass M d) = 0 := by
      rw [hT, rcm_zlift_edge, rcm_gfun_not z hd]
    rw [faceBoundary_apply] at h1
    exact rcm_two_add_eq h1
  have hΦ := rcm_face_step hα hF T hTc
  let T' : FaceSpace M' := fun q => Quotient.lift (fun a : Fin N' => T (faceClass M (ι a)))
    (fun a b hab => by
      obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
      have : ∀ n : ℕ, T (faceClass M (ι ((M'.faceSucc ^ n) a))) = T (faceClass M (ι a)) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hΦ, ih]
      exact (this n).symm) q
  refine ⟨T', ?_⟩
  funext e
  induction e using Quotient.inductionOn with
  | h a =>
    change faceBoundary M' T' (edgeClass M' a) = z (edgeClass M' a)
    rw [faceBoundary_apply]
    have h1 : faceBoundary M T (edgeClass M (ι a)) = z (edgeClass M' a) := by
      rw [hT, rcm_zlift_edge, rcm_gfun_ι]
    rw [faceBoundary_apply, ← hα] at h1
    exact h1

end Main


/-- **The restriction `restrictCM` of a planar map to an `edgeInv`-closed dart set is planar as soon as it
is connected.** -/
theorem isPlanar_restrictCM {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (S : Set (Fin N))
    (hS : ∀ x ∈ S, M.edgeInv x ∈ S) (hne : S.Nonempty) (hM : M.toCombinatorialMap.IsPlanar)
    (hconn : (restrictCM M S hS).IsConnected) : (restrictCM M S hS).IsPlanar := by
  haveI : Nonempty (Fin (restrictSize S)) := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨restrictNum S ⟨x, hx⟩⟩
  refine rcm_planar_of_restriction (ι := restrictEmb S) hM ?_ ?_ hconn
  · intro d
    simp [restrictCM, restrictEmb_apply]
  · intro d
    have hx : restrictEmb S d ∈ S := ((restrictNum S).symm d).2
    obtain ⟨h0, h1, h2⟩ := retTime_spec M.rot S hx
    refine ⟨retTime M.rot S (restrictEmb S d), h0, ?_, ?_⟩
    · simp [restrictCM, restrictEmb_apply, retMap]
    · intro j hj hjk hmem
      exact h2 j hj hjk ((Set.ext_iff.mp (range_restrictEmb S) _).mp hmem)

end BipolarBusemann.Internal.Section4

end
