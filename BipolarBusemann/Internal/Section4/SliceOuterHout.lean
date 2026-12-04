module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterLate

/-!
# Slice structure (packet SS), round 3: the outer face of the slice (O2, `ae_hout`), and the lengths

* `SliceLate.sliceIsOuter_iff`: in a late stage, for every `KSubDM` model of the slice marked at the root dart, the
  darts of the external face are exactly the darts of the boundary walk (the rotation of the model is the first
  return, `SliceLate.walkDart_ret`).
* `ae_hout` (**O2**): the hypothesis `hout` of `ae_sliceG_lengths_of_outer`, verbatim.
* `ae_sliceG_lengths`, `ae_increment_eq_slice`: the unconditional forms.
-/

@[expose] public section

noncomputable section

open scoped Classical
open DirectedDistances.PlanarMap

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.CutGlue Relation BipolarBusemann.Internal.Quadrant MeasureTheory
  Filter

namespace SliceLate

variable {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
  {hc : ℕ → ZMod 2}

/-- **The external face of a model of the slice is the boundary walk.** -/
theorem sliceIsOuter_iff (L : SliceLate X ζ p q θ x x' K B hc) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (Ks : KSubDM (stageN ζ K) (sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))) ∅ (2 * p 0) M) (y : Fin N) :
    M.IsOuter y ↔ (Ks.e y).1 ∈ sliceWalk p q θ B := by
  have hs := good_stageN ζ K
  set g : ℕ → Fin N := fun i => Ks.e.symm ⟨(L.walkDart i).1.1, (L.walkDart i).1.2, (L.walkDart i).2⟩
    with hg
  have hge : ∀ i, (Ks.e (g i)).1 = (L.walkDart i).1.1 := fun i => by simp [hg]
  have hiter : ∀ (j : ℕ) (d : Fin (2 * (stageN ζ K).E.length)),
      (stageN ζ K).rotIter? j d.1 = some (((kmapCM (stageN ζ K) hs).rot ^ j) d).1 := by
    intro j d
    have := FinGeod.rotIter_kiso hs (kiso (stageN ζ K) hs) j d
    rw [Equiv.Perm.iterate_eq_pow] at this
    exact this
  have hstep : ∀ i, M.toCombinatorialMap.faceSucc (g i) = g (i + 1) := by
    intro i
    obtain ⟨m₀, hm₀, hret, hfree⟩ := L.walkDart_ret i
    obtain ⟨m, hm, hrot, hmin⟩ := Ks.rot (g (i + 1))
    rw [hge (i + 1), hiter m (L.walkDart (i + 1)).1] at hrot
    have hval := Option.some.inj hrot
    have hmm : m = m₀ := by
      rcases lt_trichotomy m m₀ with h | h | h
      · exfalso
        apply hfree m hm h
        show (((kmapCM (stageN ζ K) hs).rot ^ m) (L.walkDart (i + 1)).1).1 / 2 ∈
          sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))
        rw [hval]; exact (Ks.e _).2.2
      · exact h
      · exfalso
        refine hmin m₀ hm₀ h _ (by rw [hge (i + 1)]; exact hiter m₀ _) ⟨?_, ?_⟩
        · exact (((kmapCM (stageN ζ K) hs).rot ^ m₀) (L.walkDart (i + 1)).1).2
        · rw [hret, xor1_div]; exact (L.walkDart i).2
    subst hmm
    have hrot' : M.rot (g (i + 1)) = M.edgeInv (g i) := by
      apply Ks.e.injective
      apply Subtype.ext
      rw [← hval, hret, Ks.edgeInv, hge i]
    show M.rot⁻¹ (M.edgeInv (g i)) = g (i + 1)
    rw [← hrot']; simp
  have hout : M.outer = g 0 := by
    apply Ks.e.injective
    apply Subtype.ext
    rw [Ks.outer, hge 0, walkDart_val, WalkCol.getElem_idx_congr (Nat.zero_mod _) (Nat.mod_lt _ L.walk_pos)]
    exact (sliceWalk_zero_eq L.hpos L.walk_pos).symm
  show M.toCombinatorialMap.faceSucc.SameCycle M.outer y ↔ _
  rw [hout]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := mem_of_sameCycle_shift _ g hstep h
    rw [hge n, walkDart_val]
    exact List.getElem_mem _
  · intro h
    obtain ⟨n, hn, hnd⟩ := List.mem_iff_getElem.mp h
    have : y = g n := by
      apply Ks.e.injective
      apply Subtype.ext
      rw [hge n, walkDart_val, WalkCol.getElem_idx_congr (Nat.mod_eq_of_lt hn) (Nat.mod_lt _ L.walk_pos)]
      exact hnd.symm
    rw [this]
    exact sameCycle_of_shift _ g hstep n

end SliceLate

/-- **O2, `ae_hout`.**  The hypothesis `hout` of `ae_sliceG_lengths_of_outer`: almost surely, at all late
stages, the present darts of the external face of every model of the slice are the forward darts of
`p[0, θ^-)`, the backward darts of `q[0, θ)` and, for `k ≥ 1`, the backward dart of the boundary edge. -/
theorem ae_hout (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd := by
  filter_upwards [ae_sliceLate W X left] with ξ hlate k p q θ hp hq hθ
  obtain ⟨x, x', hev⟩ := hlate k p q θ hp hq hθ
  -- the darts of the walk and the missing flags, in a late stage
  have hmiss : ∀ {K : ℕ} {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
      (Ks : KSubDM (stageN (shiftSeq ξ 0) K) (sliceDSet (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
        ∅ (2 * p 0) M) (y : Fin N),
      M.missing y ↔ ((stageN (shiftSeq ξ 0) K).edge ((Ks.e y).1 / 2)).missing = true := by
    intro K N M Ks y
    rw [Ks.missing y, ← missing_iff (Ks.e y).2.1]
    simp
  rcases lt_or_ge 0 k with hk | hk
  · -- `k ≥ 1`: the boundary edge
    set b := lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) with hb
    obtain ⟨K₁, ⟨B₁, hc₁, L₁, hE₁, -⟩⟩ := hev.exists
    have hbW : 2 * b + 1 ∈ sliceWalk p q θ B₁ :=
      mem_sliceWalk.mpr (Or.inr (Or.inr (by rw [hE₁ hk]; simp)))
    refine ⟨some b, by simp; omega, ?_, ?_⟩
    · intro b' hb'
      obtain rfl : b = b' := by simpa using hb'
      refine ⟨⟨_, rfl⟩, ?_, fun t ht hqt => ?_⟩
      · have := L₁.walk_mem_D _ hbW
        rwa [show (2 * b + 1) / 2 = b by omega] at this
      · have hnd := L₁.walkCol.nodup
        unfold sliceWalk at hnd
        have hdis := (List.nodup_append.mp hnd).2.2
        refine hdis (2 * q t + 1) (List.mem_append_right _ ?_) (2 * b + 1) (by rw [hE₁ hk]; simp)
          (by rw [hqt])
        simp only [List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨q t, ⟨t, ht, rfl⟩, rfl⟩
    · filter_upwards [hev, eventually_ge_atTop (eta (shiftSeq ξ 0) (k - 1).toNat)] with K hK hKge N M Ks y
      obtain ⟨B, hc, L, hE, -⟩ := hK
      rw [L.sliceIsOuter_iff Ks y, hmiss Ks y, mem_sliceWalk, hE hk]
      have hpres : ∀ d, ((∃ t < θ.1, d = 2 * p t) ∨ (∃ t < θ.2, d = 2 * q t + 1) ∨
          d ∈ [2 * b + 1]) → ((stageN (shiftSeq ξ 0) K).edge (d / 2)).missing = false := by
        rintro d (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hd)
        · rw [show 2 * p t / 2 = p t by omega]; exact L.HPp t ht
        · rw [show (2 * q t + 1) / 2 = q t by omega]; exact L.HPq t ht
        · rw [List.mem_singleton.mp hd, show (2 * b + 1) / 2 = b by omega]
          exact stage_present_persist _ hKge (lamId_lt _ _) (lamId_present _ _)
      constructor
      · rintro ⟨h, -⟩
        rcases h with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | hd
        · exact Or.inl (Or.inl ⟨t, ht, he⟩)
        · exact Or.inl (Or.inr ⟨t, ht, he⟩)
        · exact Or.inr ⟨b, rfl, List.mem_singleton.mp hd⟩
      · intro h
        have h' : (∃ t < θ.1, (Ks.e y).1 = 2 * p t) ∨ (∃ t < θ.2, (Ks.e y).1 = 2 * q t + 1) ∨
            (Ks.e y).1 ∈ [2 * b + 1] := by
          rcases h with (⟨t, ht, he⟩ | ⟨t, ht, he⟩) | ⟨b', hb', he⟩
          · exact Or.inl ⟨t, ht, he⟩
          · exact Or.inr (Or.inl ⟨t, ht, he⟩)
          · obtain rfl : b = b' := by simpa using hb'
            exact Or.inr (Or.inr (List.mem_singleton.mpr he))
        exact ⟨h', by rw [hpres _ h']; simp⟩
  · -- `k ≤ 0`: the lower boundary is missing
    refine ⟨none, by simp; omega, by simp, ?_⟩
    filter_upwards [hev] with K hK N M Ks y
    obtain ⟨B, hc, L, -, hWest⟩ := hK
    rw [L.sliceIsOuter_iff Ks y, hmiss Ks y, mem_sliceWalk]
    constructor
    · rintro ⟨h, hnm⟩
      rcases h with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | hd
      · exact Or.inl (Or.inl ⟨t, ht, he⟩)
      · exact Or.inl (Or.inr ⟨t, ht, he⟩)
      · exfalso
        obtain ⟨e, he, hde⟩ := hWest hk _ hd
        apply hnm
        rw [hde, show (2 * e + 1) / 2 = e by omega]
        exact (good_stageN _ K).inv.wf.ll e he
    · intro h
      rcases h with (⟨t, ht, he⟩ | ⟨t, ht, he⟩) | ⟨b', hb', -⟩
      · exact ⟨Or.inl ⟨t, ht, he⟩, by
          rw [he, show 2 * p t / 2 = p t by omega, L.HPp t ht]; simp⟩
      · exact ⟨Or.inr (Or.inl ⟨t, ht, he⟩), by
          rw [he, show (2 * q t + 1) / 2 = q t by omega, L.HPq t ht]; simp⟩
      · simp at hb'

/-- **`ae_sliceG_lengths`** (S17.1): almost surely the slice `G_k` exists, its left boundary has `θ_k^-` edges
and its right boundary has `θ_k + [k ≥ 1]` edges. -/
theorem ae_sliceG_lengths (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left X (shiftSeq ξ 0) k = some θ ∧
      sliceG left X (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0) :=
  ae_sliceG_lengths_of_outer W X left (ae_sliceG_isSome W X left) (ae_hout W X left)

/-- **`ae_increment_eq_slice`**: almost surely, the increments of every Busemann function along the boundary
vertices `x_k` are read on the slices: `U k - U (k - 1) = sliceIncr k G_k`. -/
theorem ae_increment_eq_slice (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, U k - U (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k) :=
  ae_increment_eq_slice_of_outer W X left (ae_sliceG_isSome W X left) (ae_hout W X left)

end BipolarBusemann.Internal.Section4

end
