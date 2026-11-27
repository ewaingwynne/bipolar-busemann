module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodScan
public import BipolarBusemann.Internal.CutGlue.PiecesMain

/-!
# The extension `M_x⁺` and its sides (packet G3, part 1b)

For a bipolar map `M`, two source-sink paths `PL`, `PR` with `PL` weakly left of `PR` and a right
piece `M1` of `M` cut along `PL`, the side colouring of `PR` pulled back along `ι1` is the side
colouring of the lift of `PR` in `M1` (`isSideColouring_restrict`).  Consequently the closed left
side of the lift in `M1` is the preimage of the closed left side of `PR` in `M`
(`sideDarts_restrict_true`): the range of the second cut is the intersection of the two closed sides.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The side colouring of a source-sink path is unique. -/
theorem sideColouring_unique {P : List (Fin N)} {a b : Fin N → Bool} {s t : MapVertex M}
    (ha : CutSetup M P a s t) (hb : CutSetup M P b s t) : a = b := by
  funext d
  have h1 := ha.lset_iff d
  have h2 := hb.lset_iff d
  cases hd : a d
  · cases he : b d
    · rfl
    · exact absurd (h2.mpr he) (fun hl => by rw [h1.mp hl] at hd; exact absurd hd (by decide))
  · exact (h2.mp (h1.mpr hd)).symm

section Restrict

variable {N1 : ℕ} {M1 : DirectedMapWithMissing (Fin N1)} {ι1 : Fin N1 ↪ Fin N}

/-- The side colouring of `PR`, pulled back along the right piece of `PL`, is the side colouring
of the lift of `PR` (assuming `PL` lies in the closed left side of `PR`). -/
theorem isSideColouring_restrict (hB : IsBipolar M) {PL PR : List (Fin N)} (hPL : IsSSPath M PL)
    {s t : MapVertex M} {sideR : Fin N → Bool} (hC : CutSetup M PR sideR s t)
    (hLR : ∀ d ∈ PL, d ∈ SideDarts M PR true) (hR1 : IsRestriction M M1 ι1)
    (hr1 : Set.range ι1 = SideDarts M PL false)
    (hm1 : ∀ d ∈ PL, ∃ d', ι1 d' = d ∧ M1.IsOuter d') {P' : List (Fin N1)}
    (hP' : P'.map ι1 = PR) :
    IsSideColouring M1 P' (fun d => sideR (ι1 d)) := by
  have hm := hC.noMissing
  obtain ⟨sideL, sL, tL, hCL⟩ := exists_cutSetup hB hPL
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hCL.ne_nil
  obtain ⟨d₀, hd₀e, hd₀o⟩ := hm1 p0 hp0
  have hb₀ : ι1 d₀ ∈ boundarySet M PL sideL false :=
    (hCL.mem_boundary_false _).mpr (Or.inr (by rw [hd₀e]; exact hp0))
  have hout := isOuter_cutRight_iff hB hPL hR1 hr1 hm1
  have hPLtail : ∀ e ∈ PL, M.tail e := fun e he => hCL.tail_of_mem he
  have hseamR : ∀ d, ι1 d ∈ PR ↔ d ∈ P' := by
    intro d
    rw [← hP']
    exact ⟨fun h => by
      obtain ⟨d', hd', e⟩ := List.mem_map.mp h
      rwa [← ι1.injective e], fun h => List.mem_map_of_mem h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases hd with hu | hP
    · obtain ⟨-, htl, ho⟩ := hu
      have hot := (hout d).mp ho
      have htl' : M.tail (ι1 d) := (hR1.2.2.2 d).mp htl
      have hPLm : ι1 d ∈ PL := by
        rcases hot with h | h
        · exact absurd htl' (h.2.1 : ¬ M.tail (ι1 d))
        · exact h
      have hmem := hLR _ hPLm
      rw [hC.mem_sideDarts_iff] at hmem
      by_cases hs : sideR (ι1 d) = true
      · exact hs
      · have h2 : sideR (M.edgeInv (ι1 d)) = true := by
          rcases hmem with h | h
          · exact absurd h hs
          · exact h
        have hseam : ι1 d ∈ PR ∨ M.edgeInv (ι1 d) ∈ PR := by
          by_contra hn
          have := hC.col.2.2.2 _ hn
          exact hs (this ▸ h2)
        rcases hseam with h | h
        · exact absurd (hC.side_of_mem h) hs
        · exact absurd htl' ((FaceShape.tail_edgeInv hm _).mp (hC.tail_of_mem h))
    · exact hC.side_of_mem ((hseamR d).mpr hP)
  · intro d hd
    rcases hd with hl | hP
    · obtain ⟨-, htl, ho⟩ := hl
      have hot := (hout d).mp ho
      have htl' : ¬ M.tail (ι1 d) := fun h => htl ((hR1.2.2.2 d).mpr h)
      have hlr : ι1 d ∈ M.lrDarts := by
        rcases hot with h | h
        · exact h
        · exact absurd (hPLtail _ h) htl'
      exact hC.col.2.1 _ (Or.inl hlr)
    · apply hC.col.2.1 _ (Or.inr _)
      rw [← hR1.1]
      exact (hseamR _).mpr hP
  · intro d hd
    have hdp : d ∈ CutSetup.Dp M sideL false ι1 := by
      by_contra hnd
      exact hd ((hCL.isOuter_iff hR1 hr1 hd₀o hb₀ d).mpr ((CutSetup.not_dp_iff hr1).mp hnd))
    have hdin : Din M sideL false (ι1 d) := hdp
    show sideR (ι1 (M1.toCombinatorialMap.faceSucc d)) = sideR (ι1 d)
    rw [hCL.restr_faceSucc_din hR1 hr1 hdin]
    exact hC.col.2.2.1 _ hdin.1
  · intro d hd
    show sideR (ι1 (M1.edgeInv d)) = sideR (ι1 d)
    rw [hR1.1]
    apply hC.col.2.2.2
    intro h
    apply hd
    rcases h with h | h
    · exact Or.inl ((hseamR d).mp h)
    · right; rw [← hR1.1] at h; exact (hseamR _).mp h

/-- The closed left side of the lift of `PR` in the right piece `M1` of `PL` is the preimage of the
closed left side of `PR` in `M`. -/
theorem sideDarts_restrict_true (hB : IsBipolar M) {PL PR : List (Fin N)} (hPL : IsSSPath M PL)
    {s t : MapVertex M} {sideR : Fin N → Bool} (hC : CutSetup M PR sideR s t)
    (hLR : ∀ d ∈ PL, d ∈ SideDarts M PR true) (hR1 : IsRestriction M M1 ι1)
    (hr1 : Set.range ι1 = SideDarts M PL false)
    (hm1 : ∀ d ∈ PL, ∃ d', ι1 d' = d ∧ M1.IsOuter d') {P' : List (Fin N1)}
    (hP' : P'.map ι1 = PR) {side1 : Fin N1 → Bool} {s1 t1 : MapVertex M1}
    (hC1 : CutSetup M1 P' side1 s1 t1) (d : Fin N1) :
    d ∈ SideDarts M1 P' true ↔ ι1 d ∈ SideDarts M PR true := by
  have hcol := isSideColouring_restrict hB hPL hC hLR hR1 hr1 hm1 hP'
  have hC1' : CutSetup M1 P' (fun d => sideR (ι1 d)) s1 t1 :=
    ⟨hC1.bip, hC1.src, hC1.snk, hC1.path, hC1.simple, hcol⟩
  have e := sideColouring_unique hC1 hC1'
  rw [hC1.mem_sideDarts_iff, hC.mem_sideDarts_iff, e, ← hR1.1]

end Restrict

/-! ### Paths in the region between `Lx ++ RL` and `Lx ++ RR` start with `Lx` -/

section Region

variable {s t : MapVertex M}

theorem region_prefix (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t) {a₀ : Fin N}
    (ha₀ : SrcRef M s a₀) {Lx RL RR Q : List (Fin N)} (hPL : IsSSPath M (Lx ++ RL))
    (hPR : IsSSPath M (Lx ++ RR)) (hQ : IsDartPathFromTo M s t Q)
    (hQL : ∀ d ∈ Q, d ∈ SideDarts M (Lx ++ RL) false)
    (hQR : ∀ d ∈ Q, d ∈ SideDarts M (Lx ++ RR) true) :
    ∀ (B A : List (Fin N)), Lx = A ++ B → ∀ Q', Q = A ++ Q' → ∃ Q'', Q' = B ++ Q'' := by
  intro B
  induction B with
  | nil => intro A _ Q' _; exact ⟨Q', by simp⟩
  | cons p B' ih =>
    intro A hLx Q' hQe
    obtain ⟨sideL, hCL⟩ := exists_cutSetup_st hB hs ht hPL
    obtain ⟨sideR, hCR⟩ := exists_cutSetup_st hB hs ht hPR
    have hPLe : Lx ++ RL = A ++ p :: (B' ++ RL) := by rw [hLx]; simp
    have hPRe : Lx ++ RR = A ++ p :: (B' ++ RR) := by rw [hLx]; simp
    have hpL : p ∈ Lx ++ RL := by rw [hPLe]; simp
    have hpR : p ∈ Lx ++ RR := by rw [hPRe]; simp
    -- the start vertex of `Q'`
    have hsplitL := (isDartPathFromTo_append_iff s t A (p :: (B' ++ RL))).mp
      (hPLe ▸ hCL.path)
    obtain ⟨v, hv1, hv2⟩ := hsplitL
    have hQ2 : IsDartPathFromTo M s t (A ++ Q') := hQe ▸ hQ
    obtain ⟨v', hv1', hv2'⟩ := (isDartPathFromTo_append_iff s t A Q').mp hQ2
    have hvv : v = v' := isDartPathFromTo_endpoint hv1 hv1'
    subst hvv
    cases Q' with
    | nil =>
      exfalso
      have : v = t := by
        rw [← hv2'.2.2.2 rfl]
      subst this
      exact hCL.tail_ne_snk hpL (by rw [(hv2.2.1 p (by simp))])
    | cons q Q2 =>
      have htq : dartTailVertex M q = v := hv2'.2.1 q (by simp)
      have htp : dartTailVertex M p = v := hv2.2.1 p (by simp)
      have hqQ : q ∈ Q := by rw [hQe]; simp
      have hqt : M.tail q := (hQ.1.1 q hqQ).2
      have hqp : q = p := by
        by_contra hqp
        have hqPL : q ∉ Lx ++ RL := fun h => hqp (hCL.tail_inj h hpL (htq.trans htp.symm))
        have hqPR : q ∉ Lx ++ RR := fun h => hqp (hCR.tail_inj h hpR (htq.trans htp.symm))
        have sL := side_eq_of_mem_sideDarts hCL false hqPL hqt (hQL q hqQ)
        have sR := side_eq_of_mem_sideDarts hCR true hqPR hqt (hQR q hqQ)
        have rL := hCL.isRef_nextRef (a₀ := a₀) hPLe
        have rR := hCR.isRef_nextRef (a₀ := a₀) hPRe
        have lcL := hCL.local_colour ha₀ hpL rL hqt (htq.trans htp.symm) hqp
        have lcR := hCR.local_colour ha₀ hpR rR hqt (htq.trans htp.symm) hqp
        have := lcR.mp sR
        rw [sL] at lcL
        exact absurd (lcL.mpr this) (by decide)
      subst hqp
      obtain ⟨Q'', hQ''⟩ := ih (A ++ [q]) (by rw [hLx]; simp) Q2 (by rw [hQe]; simp)
      exact ⟨Q'', by rw [hQ'']; simp⟩

theorem region_start (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t) {x : MapVertex M}
    {Lx RL RR Q : List (Fin N)} (hLx : IsDartPathFromTo M s x Lx) (hPL : IsSSPath M (Lx ++ RL))
    (hPR : IsSSPath M (Lx ++ RR)) (hQ : IsDartPathFromTo M s t Q)
    (hQL : ∀ d ∈ Q, d ∈ SideDarts M (Lx ++ RL) false)
    (hQR : ∀ d ∈ Q, d ∈ SideDarts M (Lx ++ RR) true) :
    ∃ g, Q = Lx ++ g ∧ IsDartPathFromTo M x t g := by
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨g, hg⟩ := region_prefix hB hs ht ha₀ hPL hPR hQ hQL hQR Lx [] (by simp) Q (by simp)
  refine ⟨g, by simpa using hg, ?_⟩
  have hQ2 : IsDartPathFromTo M s t (Lx ++ g) := by simpa using hg ▸ hQ
  obtain ⟨v, h1, h2⟩ := (isDartPathFromTo_append_iff s t Lx g).mp hQ2
  have : v = x := isDartPathFromTo_endpoint h1 hLx
  rwa [this] at h2

end Region

end FinGeod

end BipolarBusemann

end
