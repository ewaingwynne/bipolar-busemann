module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocal

/-!
# The leftmost directed path follows the locally leftmost out-dart (packet G4c, part 12)

Mirror of `rightmost_local` (`leftmost_local`): for a dart `r` of the leftmost directed path with tail `v`,
the corner to the left of `r` is external, or `rot r = r`, or `rot r` is not a forward dart; and no other
forward dart at `v` has this property.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- **The leftmost directed path follows the locally leftmost dart.** -/
theorem leftmost_local (hB : IsBipolar M) {s x t : MapVertex M} {Lx R : List (Fin N)}
    (hs : IsSourceV M s) (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx)
    (hR : IsLeftmostDirected M x t Lx R) {r : Fin N} (hr : r ∈ R) :
    (M.IsOuter r ∨ M.toCombinatorialMap.rot r = r ∨ ¬ M.tail (M.toCombinatorialMap.rot r)) ∧
      ∀ q, M.tail q → dartTailVertex M q = dartTailVertex M r → q ≠ r →
        ¬ (M.IsOuter q ∨ M.toCombinatorialMap.rot q = q ∨ ¬ M.tail (M.toCombinatorialMap.rot q)) := by
  set ρ := M.toCombinatorialMap.rot⁻¹ with hρ
  have hrot : ∀ y, M.toCombinatorialMap.rot y = ρ⁻¹ y := fun y => by simp [hρ]
  simp only [hrot]
  have hai : ∀ y, ρ (ρ⁻¹ y) = y := fun y => by simp
  have hfix : ∀ y, ρ⁻¹ y = y → ρ y = y := fun y h => by
    have := congrArg ρ h; rw [hai] at this; exact this.symm
  have hm := hB.noMissing
  obtain ⟨A, B, hRe⟩ := List.append_of_mem hr
  have hPss : IsSSPath M (Lx ++ R) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx R).mpr ⟨x, hLx, hR.1⟩)
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB hPss
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  have hss : s = s' := (hs₀ s hs).trans (hs₀ s' hC.src).symm
  subst hss
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  have hPe : Lx ++ R = (Lx ++ A) ++ r :: B := by rw [hRe]; simp
  have hrf := hC.isRef_nextRef (a₀ := a₀) hPe
  have hrP : r ∈ Lx ++ R := by rw [hPe]; simp
  have hrt : M.tail r := tail_of_ssPath hPss hrP
  generalize nextRef M a₀ (Lx ++ A) = ref at hrf
  have hcyc : ∀ y, dartTailVertex M y = dartTailVertex M r → ρ.SameCycle ref y := by
    intro y hy
    have hreftv : dartTailVertex M ref = dartTailVertex M r := by
      rcases hrf with ⟨h1, rfl⟩ | ⟨p', -, h1, rfl⟩
      · exact ha₀.1.trans h1.symm
      · exact h1
    rw [hρ, Equiv.Perm.sameCycle_inv]
    exact (FaceShape.vtx_eq_iff M _ _).mp (hreftv.trans hy.symm)
  have hrr : ∀ y, dartTailVertex M y = dartTailVertex M r → ρ.SameCycle r y := by
    intro y hy
    exact (hcyc r rfl).symm.trans (hcyc y hy)
  -- every other out-dart is scanned later
  have hscan : ∀ q, M.tail q → dartTailVertex M q = dartTailVertex M r → q ≠ r →
      scanIdx ρ ref r < scanIdx ρ ref q := by
    intro q hqt htail hqr
    have hqP : q ∉ Lx ++ R := fun h' => hqr (hC.tail_inj h' hrP htail)
    obtain ⟨p⟩ := reachable_to_sink hB ht (dartHeadVertex M q)
    obtain ⟨C, hC', -⟩ := exists_dartPath_of_path p
    have hR2 : IsDartPathFromTo M x t (A ++ r :: B) := by rw [← hRe]; exact hR.1
    obtain ⟨v, hA, hrest⟩ := (isDartPathFromTo_append_iff x t A (r :: B)).mp hR2
    have hv : dartTailVertex M r = v := hrest.2.1 r (by simp)
    have hq1 : IsDartPathFromTo M v (dartHeadVertex M q) [q] := by
      have := isDartPathFromTo_single (M := M) q (hm q) hqt
      rwa [htail, hv] at this
    have hpath : IsDartPathFromTo M x t (A ++ q :: C) :=
      (isDartPathFromTo_append_iff x t A (q :: C)).mpr ⟨v, hA,
        (isDartPathFromTo_append_iff v t [q] C).mpr ⟨_, hq1, hC'⟩⟩
    have hqmem := hR.2 _ hpath q (by simp)
    have hside := side_eq_of_mem_sideDarts hC false hqP hqt hqmem
    have hnlt : ¬ scanIdx ρ ref q < scanIdx ρ ref r := fun h =>
      absurd ((hC.local_colour ha₀ hrP hrf hqt htail hqr).mpr h) (by rw [hside]; decide)
    have hne : scanIdx ρ ref r ≠ scanIdx ρ ref q := by
      intro h
      obtain ⟨-, e1⟩ := scanIdx_spec (hcyc r rfl)
      obtain ⟨-, e2⟩ := scanIdx_spec (hcyc q htail)
      exact hqr ((e2.symm.trans (by rw [← h]; exact e1)))
    omega
  have hρv : ∀ y, dartTailVertex M (ρ y) = dartTailVertex M y := fun y => FaceShape.vtx_rot_inv M y
  have hρinv : ∀ y, dartTailVertex M (ρ⁻¹ y) = dartTailVertex M y := fun y => by
    have := hρv (ρ⁻¹ y); rw [hai] at this; exact this.symm
  rcases hrf with ⟨hsrc, hrefeq⟩ | ⟨p', hp'P, hhead, hrefeq⟩
  · -- the source
    subst hrefeq
    have hsall : ∀ y, dartTailVertex M y = dartTailVertex M r → M.tail y := by
      intro y hy
      exact FaceShape.source_all_tail hm (x := y) (by rw [hy, hsrc]; exact hs)
        (Equiv.Perm.SameCycle.refl _ _)
    have hr1 : r = ρ ref := by
      by_contra hne
      have h1 := hscan (ρ ref) ha₀.2.2.2 (by rw [hρv]; exact ha₀.1.trans hsrc.symm) (Ne.symm hne)
      have h2 : scanIdx ρ ref (ρ ref) ≤ 1 := scanIdx_le (by omega) (by simp)
      have h3 := (scanIdx_spec (hcyc r rfl)).1
      omega
    have hout : M.IsOuter r := hr1 ▸ ha₀.2.2.1
    refine ⟨Or.inl hout, fun q hqt hqv hqr hor => ?_⟩
    rcases hor with h | h | h
    · have hx : M.IsOuter (M.edgeInv (ρ⁻¹ q)) := by
        have h' : M.IsOuter (M.toCombinatorialMap.faceSucc (M.edgeInv (ρ⁻¹ q))) := by
          rw [← CutSetup.rotinv_apply]
          have : ρ (ρ⁻¹ q) = q := hai q
          rw [hρ] at this ⊢; rw [this]; exact h
        exact (outer_faceSucc_iff (M := M) _).mp h'
      have hxa := ha₀.2.1 (ρ⁻¹ q) (by rw [hρinv]; exact hqv.trans hsrc) hx
      apply hqr
      rw [hr1, ← hxa, hai]
    · have h' : ρ q = q := hfix q h
      have hqref := (hcyc q hqv).symm.eq_of_left h'
      apply hqr
      rw [hr1, ← hqref]; exact h'.symm
    · exact h (hsall _ ((hρinv q).trans hqv))
  · subst hrefeq
    have hp't : M.tail p' := tail_of_ssPath hPss hp'P
    have hrefnt : ¬ M.tail (M.edgeInv p') := fun h => ((FaceShape.tail_edgeInv hm p').mp h) hp't
    have hne_s : dartTailVertex M r ≠ s := by
      rw [← hhead]; exact hC.head_ne_src hp'P
    have hrr' : r ≠ M.edgeInv p' := fun h => hrefnt (h ▸ hrt)
    have hP1 : ρ⁻¹ r = r ∨ ¬ M.tail (ρ⁻¹ r) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hn1, hn2⟩ := hcon
      have h1 := hscan (ρ⁻¹ r) hn2 (hρinv r) hn1
      have h2 : ρ⁻¹ r ≠ M.edgeInv p' := fun h => hrefnt (h ▸ hn2)
      have h3 := scanIdx_succ_of (hcyc _ (hρinv r)) h2 (by rw [hai]; exact hrr')
      rw [hai] at h3
      omega
    have hns : ¬ FaceShape.IsSrc M (dartTailVertex M r) :=
      fun h => hne_s ((hs₀ _ h).trans (hs₀ s hs).symm)
    have hnk : ¬ FaceShape.IsSnk M (dartTailVertex M r) :=
      fun h => h ⟨dartHeadVertex M r, r, hm r, hrt, rfl, rfl⟩
    obtain ⟨y, a, c, hy, hsh⟩ := FaceShape.vertex_shape (FaceShape.FSHyp.ofBipolar hB) r hns hnk
    have hyc : ∀ e, dartTailVertex M e = dartTailVertex M r → ρ.SameCycle y e := by
      intro e he
      rw [hρ, Equiv.Perm.sameCycle_inv]
      exact (Equiv.Perm.SameCycle.symm hy).trans ((FaceShape.vtx_eq_iff M r e).mp he.symm)
    refine ⟨Or.inr hP1, fun q hqt hqv hqr hor => ?_⟩
    have hq1 : ρ⁻¹ q ≠ q := fun h => hqr ((hrr q hqv).symm.eq_of_left (hfix _ h))
    have hq2 : M.tail (ρ⁻¹ q) := by
      by_contra hnt
      have hrFT : ¬ M.tail (ρ⁻¹ r) := by
        rcases hP1 with h | h
        · exact absurd ((hrr q hqv).eq_of_left (hfix _ h)).symm hqr
        · exact h
      have e1 := hsh.ft_eq (hyc _ ((hρinv q).trans hqv)) (e := ρ⁻¹ q)
        ⟨hnt, by rw [hai]; exact hqt⟩
      have e2 := hsh.ft_eq (hyc _ ((hρinv r))) (e := ρ⁻¹ r)
        ⟨hrFT, by rw [hai]; exact hrt⟩
      rw [hai] at e1 e2
      exact hqr (e1.trans e2.symm)
    have hq3 : ¬ M.IsOuter q := by
      intro ho
      have ho' : M.IsOuter (M.edgeInv (ρ⁻¹ q)) := by
        have h' : M.IsOuter (M.toCombinatorialMap.faceSucc (M.edgeInv (ρ⁻¹ q))) := by
          rw [← CutSetup.rotinv_apply]
          have : ρ (ρ⁻¹ q) = q := hai q
          rw [hρ] at this ⊢; rw [this]; exact ho
        exact (outer_faceSucc_iff (M := M) _).mp h'
      have := outer_ft_source hB hs ht ho' (fun h => ((FaceShape.tail_edgeInv hm _).mp h) hq2)
        (by
          rw [← CutSetup.rotinv_apply]
          have : ρ (ρ⁻¹ q) = q := hai q
          rw [hρ] at this ⊢; rw [this]; exact hqt)
      rw [FaceShape.head_edgeInv, hρinv, hqv] at this
      exact hne_s this
    rcases hor with h | h | h
    · exact hq3 h
    · exact hq1 h
    · exact h hq2

end BipolarBusemann.Internal.Quadrant

end
