module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodGreedy
public import BipolarBusemann.Internal.Quadrant.FinGeodSym
public import BipolarBusemann.Internal.Quadrant.InfGeodRegion

/-!
# The rightmost directed path follows the locally rightmost out-dart (packet G4c, part 9)

For a bipolar map `M`, a rightmost directed path `R` from `x` (relative to an extension `Lx`) and a dart
`r ∈ R` with tail `v`: with `ρ = rot⁻¹`,
* `r` is *locally rightmost*: the corner to the right of `r` is external, or `ρ r = r`, or `ρ r` is not a
  forward dart;
* no other forward dart `q` at `v` is locally rightmost.
(`rightmost_local`.)  This is the finite-map core of the barrier link.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The scan position of the successor. -/
theorem scanIdx_succ_of {α : Type*} [Finite α] {ρ : Equiv.Perm α} {a x : α} (hx : ρ.SameCycle a x)
    (hxa : x ≠ a) (hrx : ρ x ≠ a) : scanIdx ρ a (ρ x) = scanIdx ρ a x + 1 := by
  obtain ⟨h1, h2⟩ := scanIdx_spec hx
  set k := scanIdx ρ a x
  have hle : scanIdx ρ a (ρ x) ≤ k + 1 := by
    apply scanIdx_le (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, h2]
  have hy : ρ.SameCycle a (ρ x) := hx.trans (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
  obtain ⟨j1, j2⟩ := scanIdx_spec hy
  set j := scanIdx ρ a (ρ x)
  by_contra hne
  have hjk : j ≤ k := by omega
  rcases Nat.lt_or_ge 1 j with hj | hj
  · have e : (ρ ^ (j - 1)) a = x := by
      have : (ρ ^ j) a = ρ ((ρ ^ (j - 1)) a) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [this] at j2
      exact ρ.injective j2
    exact scanIdx_min (k := j - 1) (by omega) (by omega) e
  · have : j = 1 := by omega
    rw [this, pow_one] at j2
    exact hxa (ρ.injective j2).symm

theorem outer_ft_source (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s) (ht : IsSinkV M t)
    {e : Fin N} (ho : M.IsOuter e) (hn : ¬ M.tail e)
    (hf : M.tail (M.toCombinatorialMap.faceSucc e)) : dartHeadVertex M e = s := by
  obtain ⟨y, a, c, hy, hsh, hys, -⟩ := FaceShape.outer_shape hB hs ht
  have := hsh.ft_eq ((FaceShape.outer_iff_sameCycle hy e).mp ho) ⟨hn, hf⟩
  rw [← FaceShape.vtx_phi, this, hys]

/-- **The rightmost directed path follows the locally rightmost dart.** -/
theorem rightmost_local (hB : IsBipolar M) {s x t : MapVertex M} {Lx R : List (Fin N)}
    (hs : IsSourceV M s) (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx)
    (hR : IsRightmostDirected M x t Lx R) {r : Fin N} (hr : r ∈ R) :
    (M.IsOuter (M.edgeInv r) ∨ M.toCombinatorialMap.rot⁻¹ r = r ∨
        ¬ M.tail (M.toCombinatorialMap.rot⁻¹ r)) ∧
      ∀ q, M.tail q → dartTailVertex M q = dartTailVertex M r → q ≠ r →
        ¬ (M.IsOuter (M.edgeInv q) ∨ M.toCombinatorialMap.rot⁻¹ q = q ∨
          ¬ M.tail (M.toCombinatorialMap.rot⁻¹ q)) := by
  set ρ := M.toCombinatorialMap.rot⁻¹ with hρ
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
  -- same cycle of darts at the same vertex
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
  -- every other out-dart is scanned earlier
  have hscan : ∀ q, M.tail q → dartTailVertex M q = dartTailVertex M r → q ≠ r →
      scanIdx ρ ref q < scanIdx ρ ref r := by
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
    have hside := side_eq_of_mem_sideDarts hC true hqP hqt hqmem
    exact (hC.local_colour ha₀ hrP hrf hqt htail hqr).mp hside
  have hρv : ∀ y, dartTailVertex M (ρ y) = dartTailVertex M y := fun y => FaceShape.vtx_rot_inv M y
  rcases hrf with ⟨hsrc, hrefeq⟩ | ⟨p', hp'P, hhead, hrefeq⟩
  · -- the source
    subst hrefeq
    have hsall : ∀ y, dartTailVertex M y = dartTailVertex M r → M.tail y := by
      intro y hy
      exact FaceShape.source_all_tail hm (x := y) (by rw [hy, hsrc]; exact hs)
        (Equiv.Perm.SameCycle.refl _ _)
    have hra : r = ref := by
      by_contra hne
      have h1 := hscan ref (hsall ref (ha₀.1.trans hsrc.symm)) (ha₀.1.trans hsrc.symm) (Ne.symm hne)
      have h2 := scanIdx_lt_period (hcyc r rfl) hne
      omega
    subst hra
    have hout : M.IsOuter (M.edgeInv r) := by
      have := ha₀.2.2.1
      rw [CutSetup.rotinv_apply, outer_faceSucc_iff] at this
      exact this
    refine ⟨Or.inl hout, fun q hqt hqv hqr hor => ?_⟩
    rcases hor with h | h | h
    · exact hqr (ha₀.2.1 q (hqv.trans hsrc) h)
    · exact hqr ((hcyc q hqv).symm.eq_of_left h)
    · exact h (hsall _ ((hρv q).trans hqv))
  · -- a vertex other than the source
    subst hrefeq
    have hp't : M.tail p' := tail_of_ssPath hPss hp'P
    have hrefnt : ¬ M.tail (M.edgeInv p') := fun h => ((FaceShape.tail_edgeInv hm p').mp h) hp't
    have hne_s : dartTailVertex M r ≠ s := by
      rw [← hhead]; exact hC.head_ne_src hp'P
    have hrr' : r ≠ M.edgeInv p' := fun h => hrefnt (h ▸ hrt)
    have hP1 : ρ r = r ∨ ¬ M.tail (ρ r) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hn1, hn2⟩ := hcon
      have h1 := hscan (ρ r) hn2 ((hρv r)) hn1
      have h2 : ρ r ≠ M.edgeInv p' := fun h => hrefnt (h ▸ hn2)
      have h3 := scanIdx_succ_of (hcyc r rfl) hrr' h2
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
    have hq1 : ρ q ≠ q := fun h => hqr ((hrr q hqv).symm.eq_of_left h)
    have hq2 : M.tail (ρ q) := by
      by_contra hnt
      have hrTF : ¬ M.tail (ρ r) := by
        rcases hP1 with h | h
        · exact absurd ((hrr q hqv).eq_of_left h).symm hqr
        · exact h
      have e1 := hsh.tf_eq (hyc q hqv) ⟨hqt, hnt⟩
      have e2 := hsh.tf_eq (hyc r rfl) ⟨hrt, hrTF⟩
      exact hqr (e1.trans e2.symm)
    have hq3 : ¬ M.IsOuter (M.edgeInv q) := by
      intro ho
      have := outer_ft_source hB hs ht ho (fun h => ((FaceShape.tail_edgeInv hm q).mp h) hqt)
        (by rw [← CutSetup.rotinv_apply]; exact hq2)
      rw [FaceShape.head_edgeInv, hqv] at this
      exact hne_s this
    rcases hor with h | h | h
    · exact hq3 h
    · exact hq1 h
    · exact h hq2

end BipolarBusemann.Internal.Quadrant

end
