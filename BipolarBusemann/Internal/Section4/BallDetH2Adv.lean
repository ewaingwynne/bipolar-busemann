module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Sector

/-!
# `h2`: the pieces at the root vertex (packet BALLDET-F, round 4)

Setting of `CompareBase` at a west time, `S = stageN ζ₀ (n + j)` with the root vertex `x = λ_n^-` frozen,
`C = PrimeEdges ξ n`, `A = ι '' (closed left side of q)`.

* `old_dart_at_root`: an old dart at `x` whose edge is an edge of `C` or the image of an edge of `M(ẑ)` is the
  forward dart of the old active edge.
* `beta_Cadv`, `beta_Gadv`: the hypotheses `hQadv` of `sector_clear` for `Q = C` (with the root dart of `C`, the
  forward dart of an edge of `β_n`) and for `Q = C ∪ A` (with the root dart `2 * ι (q 0)` of `A`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

/-- an old dart at the root vertex in one of the pieces is the forward dart of the old active edge -/
theorem old_dart_at_root (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n]) {u : ℕ}
    (hu : u < 2 * (stageN (shiftSeq ξ 0) n).E.length)
    (hv : (stageN (shiftSeq ξ 0) n).vt u =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (h : u / 2 ∈ PrimeEdges ξ n ∨ ∃ i, u / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) :
    u = 2 * (stageN (shiftSeq ξ 0) n).active := by
  have hT := good_stageN (shiftSeq ξ 0) n
  have helt : u / 2 < (stageN (shiftSeq ξ 0) n).E.length := by omega
  have hact : lamId (shiftSeq ξ 0) n = (stageN (shiftSeq ξ 0) n).active := rfl
  have heL : u / 2 ∈ (stageN (shiftSeq ξ 0) n).active :: (stageN (shiftSeq ξ 0) n).UR := by
    rcases h with ⟨f, hP, s, hs⟩ | ⟨i, hi⟩
    · obtain ⟨t, x, y, hz, hF, hmem⟩ := faceSide_origin _ hs
      have hnt : n ≤ t := by
        by_contra hcon
        exact prime_not_old hP ⟨t, not_le.1 hcon, x, y, hz, hF⟩
      have hmono := stageN_E_mono (shiftSeq ξ 0) hnt
      cases s with
      | true =>
        simp only [ite_true] at hmem
        have := (newFace_cr hz hmem).2
        omega
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hmem
        have hUL : u / 2 ∈ (stageN (shiftSeq ξ 0) t).UL := by
          simp only [newFace, List.mem_append, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨b, -, hb⟩ | h'
          · omega
          · exact List.mem_of_mem_drop h'
        rcases (old_ul_or_ur (shiftSeq ξ 0) n helt t hnt).1 hUL with h1 | h1
        · rw [hW] at h1
          have : u / 2 = lamId (shiftSeq ξ 0) n := by simpa using h1
          rw [this, hact]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h1
    · rw [hi, hatEdgeId_lam] at helt ⊢
      rcases Nat.eq_zero_or_pos (jdict (shiftSeq ξ (n : ℤ)) i) with h0 | hpos
      · rw [h0]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        obtain ⟨m, hm⟩ : ∃ m, n + jdict (shiftSeq ξ (n : ℤ)) i = m + 1 :=
          ⟨n + jdict (shiftSeq ξ (n : ℤ)) i - 1, by omega⟩
        rw [hm] at helt ⊢
        have hnm : n ≤ m := by omega
        rcases lamId_succ_cases (shiftSeq ξ 0) m with h1 | h1
        · have := stageN_E_mono (shiftSeq ξ 0) hnm
          omega
        · exact (old_ul_or_ur (shiftSeq ξ 0) n helt m hnm).2 h1
  rcases Nat.even_or_odd' u with ⟨e, he | he⟩
  · rw [he] at hv heL ⊢
    rw [show 2 * e / 2 = e by omega] at heL
    rw [vt_fwd] at hv
    have hmem : e ∈ (stageN (shiftSeq ξ 0) n).UL ++ (stageN (shiftSeq ξ 0) n).UR := by
      rcases List.mem_cons.1 heL with h1 | h1
      · rw [h1]; exact List.mem_append_left _ hT.inv.wf.active_mem
      · exact List.mem_append_right _ h1
    rw [outer_fwd_uniq hT hmem (List.mem_append_left _ hT.inv.wf.active_mem) hv]
  · exfalso
    rw [he] at hv heL
    rw [show (2 * e + 1) / 2 = e by omega] at heL
    rw [vt_bwd] at hv
    have hpres := hT.inv.wf.ul _ hT.inv.wf.active_mem
    apply hT.inv.snk_pres _ (hT.inv.wf.ul_lt _ hT.inv.wf.active_mem) hpres
    rw [← hv, urV_eq_map]
    exact List.mem_map_of_mem heL

include hc hg hq in
/-- **`hQadv` for `Q = C`.** -/
theorem beta_Cadv (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    {j k0 : ℕ} (hK : k0 ≤ n + j)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail) (i0 : ℕ)
    (u : Fin (2 * (stageN (shiftSeq ξ 0) (n + j)).E.length))
    (hvu : (stageN (shiftSeq ξ 0) (n + j)).vt u.1 =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (huC : u.1 / 2 ∈ PrimeEdges ξ n)
    (hout : u.1 ∉ (stageN (shiftSeq ξ 0) (n + j)).outerCycle) :
    ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) (good_stageN (shiftSeq ξ 0) (n + j))).rot u).1 / 2 ∈
        PrimeEdges ξ n ∧
      ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) (good_stageN (shiftSeq ξ 0) (n + j))).rot u).1 ≠
        2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) := by
  have hW' : (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active] := hW
  obtain ⟨F, hF1, hF2⟩ := rot_face u hout
  have hFP : PrimeFace ξ n F := by
    by_cases hhat : ∃ i, u.1 / 2 = hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)
    · obtain ⟨i, hi⟩ := hhat
      obtain ⟨f, hP, s, hs⟩ := huC
      cases s with
      | true => rw [hi] at hs; exact absurd hP (hat_right_not_prime hc hs)
      | false =>
        rcases Nat.even_or_odd' u.1 with ⟨e, he | he⟩
        · have hdec : decide (u.1 % 2 = 1) = false := by simp [he]
          rw [hdec, hs] at hF1
          rw [← Option.some.inj hF1]; exact hP
        · exfalso
          have hact : IsActiveEdge (shiftSeq ξ 0) (u.1 / 2) := by
            rw [hi, hatEdgeId_lam]; exact ⟨_, rfl⟩
          have hp := frozen_active_present (shiftSeq ξ 0) hK (hvu ▸ hfz) u.2 rfl hact
          have hee : u.1 / 2 = e := by omega
          rw [hee] at hp
          rw [he, vt_bwd] at hvu
          exact no_present_head hW' (by have := u.2; omega) hp hvu
    · have hnP : u.1 / 2 ∉ hatEdgeId ξ n '' Set.range q := by
        rintro ⟨p, ⟨i', rfl⟩, hpe⟩
        obtain ⟨i'', hi''⟩ := (hq.2.1 i').1
        exact hhat ⟨i'', by rw [hi'', hpe]⟩
      have hFL : F ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
        have hmem : u.1 / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
          rw [hside]; exact Or.inl huC
        rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
        · exact absurd h1 hnP
        · exact leftFaces_of_edge hnP hf hfs hF1
      rcases leftFaces_prime_or_hat hc hg hq hW hJ hFL with hP | ⟨fh, hfh, rfl⟩
      · exact hP
      · exfalso
        obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
        obtain ⟨eh', ⟨i'', hi''⟩, hde, -⟩ := bdLeak_face_image hc hg hs0 hF1
        exact hhat ⟨i'', by rw [hi'', hde]⟩
  refine ⟨⟨F, hFP, _, hF2⟩, fun hroot => ?_⟩
  rw [hroot] at hF2
  have e1 : 2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) / 2 =
      hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) := by omega
  have e2 : decide ((2 * hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) ^^^ 1) % 2 = 1) = true := by
    rw [xor1_even]; simp
  rw [e1, e2] at hF2
  exact hat_right_not_prime hc hF2 hFP

include hq in
/-- **`hQadv` for `Q = C ∪ A`.** -/
theorem beta_Gadv (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    (hside : SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) (fun i => hatEdgeId ξ n (q i)))
    {j k0 : ℕ} (hK : k0 ≤ n + j)
    (hfz : p41Fz (stageN (shiftSeq ξ 0) k0)
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (u : Fin (2 * (stageN (shiftSeq ξ 0) (n + j)).E.length))
    (hvu : (stageN (shiftSeq ξ 0) (n + j)).vt u.1 =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail)
    (huG : u.1 / 2 ∈ PrimeEdges ξ n ∪
      hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)
    (hne : u.1 ≠ 2 * hatEdgeId ξ n (q 0))
    (hout : u.1 ∉ (stageN (shiftSeq ξ 0) (n + j)).outerCycle) :
    ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) (good_stageN (shiftSeq ξ 0) (n + j))).rot u).1 / 2 ∈
        PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true ∧
      ((kmapCM (stageN (shiftSeq ξ 0) (n + j)) (good_stageN (shiftSeq ξ 0) (n + j))).rot u).1 ≠
        2 * hatEdgeId ξ n (q 0) := by
  have hW' : (stageN (shiftSeq ξ 0) n).UL = [(stageN (shiftSeq ξ 0) n).active] := hW
  have hxe : endId (shiftSeq ξ 0) n false =
      ((stageN (shiftSeq ξ 0) n).edge (stageN (shiftSeq ξ 0) n).active).tail := endId_false_eq' _ n
  have heS : u.1 / 2 < (stageN (shiftSeq ξ 0) (n + j)).E.length := by have := u.2; omega
  have hnP : u.1 / 2 ∉ hatEdgeId ξ n '' Set.range q := by
    rintro ⟨p, ⟨i, rfl⟩, hpe⟩
    rcases Nat.even_or_odd' u.1 with ⟨e, he | he⟩
    · have hee : u.1 / 2 = e := by omega
      have h1 := edgeEnd_tail_eq (shiftSeq ξ 0) heS
      rw [he, vt_fwd, ← hee] at hvu
      rw [hvu, ← hxe, ← hpe] at h1
      have hi0 : i = 0 := isInfGeodesic_tail_injective hP (h1.trans hP.1.symm)
      apply hne
      rw [he, ← hee, ← hpe, hi0]
    · have hee : u.1 / 2 = e := by omega
      have hact : IsActiveEdge (shiftSeq ξ 0) (u.1 / 2) := by
        obtain ⟨i', hi'⟩ := (hq.2.1 i).1
        rw [← hpe, ← hi', hatEdgeId_lam]; exact ⟨_, rfl⟩
      have hp := frozen_active_present (shiftSeq ξ 0) hK (hvu ▸ hfz) u.2 rfl hact
      rw [hee] at hp
      rw [he, vt_bwd] at hvu
      exact no_present_head hW' (by omega) hp hvu
  obtain ⟨F, hF1, hF2⟩ := rot_face u hout
  have hFL : F ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
    have hmem : u.1 / 2 ∈ SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true := by
      rw [hside]; exact huG
    rcases mem_sideEdgesHalf_true.1 hmem with h1 | ⟨f, hf, hfs⟩
    · exact absurd h1 hnP
    · exact leftFaces_of_edge hnP hf hfs hF1
  refine ⟨?_, fun hroot => ?_⟩
  · rw [← hside]
    refine mem_sideEdgesHalf_true.2 (Or.inr ⟨F, hFL, ?_⟩)
    cases hb : decide ((((kmapCM (stageN (shiftSeq ξ 0) (n + j)) (good_stageN (shiftSeq ξ 0) (n + j))).rot u).1 ^^^ 1) % 2 = 1) with
    | false => rw [hb] at hF2; exact Or.inl hF2
    | true => rw [hb] at hF2; exact Or.inr hF2
  · rw [hroot] at hF2
    have e1 : 2 * hatEdgeId ξ n (q 0) / 2 = hatEdgeId ξ n (q 0) := by omega
    have e2 : decide ((2 * hatEdgeId ξ n (q 0) ^^^ 1) % 2 = 1) = true := by
      rw [xor1_even]; simp
    rw [e1, e2] at hF2
    exact hJ F ⟨_, ⟨q 0, ⟨0, rfl⟩, rfl⟩, F, hF2, ReflTransGen.refl⟩ hFL

end BipolarBusemann.Internal.Section4

end
