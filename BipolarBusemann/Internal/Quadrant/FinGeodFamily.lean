module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.LeftmostExists

/-!
# Extreme elements of a splice-closed family of source-sink paths (packet G3, part 1)

The proof of `CutGlue.existsUnique_leftmostGeodesic` uses about the set of XDP geodesics only that
its members are simple source-sink paths, that the set is finite, that all members have the same
length (for uniqueness) and that two members through a common vertex can be spliced.  We isolate
this as `SpliceFamily` and prove, for a bipolar map `M`:

* `exists_leftmost_family`, `exists_rightmost_family`: a family has a member `P` such that every
  member lies in the closed right side (resp. left side) of `P`;
* `leftmost_family_unique`, `rightmost_family_unique`: uniqueness for families of paths of equal
  length.

`SpliceFamily.nonvacuous` shows that the set of XDP geodesics is such a family.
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

/-- A finite family of simple source-sink paths of `M` such that for two members
`A ++ p :: B` and `A' ++ q :: B'` whose darts `p`, `q` start at the same vertex, either `q` already
lies on the first path or the spliced path `A ++ q :: B'` is again a member. -/
structure SpliceFamily (M : DirectedMapWithMissing (Fin N)) (𝒢 : Set (List (Fin N))) : Prop where
  finite : 𝒢.Finite
  ssPath : ∀ P ∈ 𝒢, IsSSPath M P
  splice : ∀ {A B A' B' : List (Fin N)} {p q : Fin N}, A ++ p :: B ∈ 𝒢 → A' ++ q :: B' ∈ 𝒢 →
    dartTailVertex M p = dartTailVertex M q → q ∈ A ++ p :: B ∨ A ++ q :: B' ∈ 𝒢

theorem ssPath_dart (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s) (ht : IsSinkV M t)
    {Q : List (Fin N)} (hQ : IsSSPath M Q) : IsDartPathFromTo M s t Q := by
  obtain ⟨s', t', hs', ht', hp, -⟩ := hQ
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  rw [hs₀ s' hs', ← hs₀ s hs] at hp
  rw [ht₀ t' ht', ← ht₀ t ht] at hp
  exact hp

theorem exists_cutSetup_st (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {P : List (Fin N)} (hP : IsSSPath M P) :
    ∃ side, CutSetup M P side s t := by
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB hP
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  have e1 : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
  have e2 : t' = t := (ht₀ t' hC.snk).trans (ht₀ t ht).symm
  subst e1 e2
  exact ⟨side, hC⟩

section Claim

variable {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}

/-- The induction along a path `Q`: if every dart of `Q` starting at a vertex of `P` is on `P` or
has colour `c`, then so is every dart of `Q`. -/
theorem claim_of_case1 (hC : CutSetup M P side s t) (c : Bool) {Q : List (Fin N)}
    (hQd : IsDartPathFromTo M s t Q)
    (case1 : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B →
      (∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q) →
      q ∈ P ∨ side q = c) :
    ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B → q ∈ P ∨ side q = c := by
  have hm := hC.noMissing
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro q B hQe
    apply case1 [] q B hQe
    obtain ⟨p0, ps, hPe⟩ := List.exists_cons_of_ne_nil hC.ne_nil
    refine ⟨[], p0, ps, by simpa using hPe, ?_⟩
    have h1 : dartTailVertex M p0 = s := hC.path.2.1 p0 (by rw [hPe]; simp)
    have h2 : dartTailVertex M q = s := hQd.2.1 q (by rw [hQe]; simp)
    rw [h1, h2]
  | append_singleton A a ih =>
    intro q B hQe
    by_cases hc : ∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q
    · exact case1 _ q B hQe hc
    have hqt : M.tail q := (hQd.1.1 q (by rw [hQe]; simp)).2
    have hqnt : dartTailVertex M q ≠ t := fun e =>
      hC.snk ⟨dartHeadVertex M q, by rw [← e]; exact FaceShape.step_of_tail hm hqt⟩
    have hnop : ¬ CutSetup.OnPath M P (dartTailVertex M q) := fun hop =>
      hc (hC.onPath_tail hop hqnt)
    have hchain : M.rot.SameCycle (M.edgeInv a) q := by
      have hch := hQd.1.2
      rw [hQe, List.append_assoc] at hch
      have hch' := (List.isChain_append.mp hch).2.1
      simp only [List.singleton_append] at hch'
      rw [List.isChain_cons_cons] at hch'
      exact hch'.1
    have hhead : dartHeadVertex M a = dartTailVertex M q := (head_eq_tail_iff M a q).mp hchain
    have haP : a ∉ P := fun haP => hnop ⟨a, haP, Or.inr hhead⟩
    have hside : side a = c := by
      rcases ih a (q :: B) (by rw [hQe]; simp) with h1 | h1
      · exact absurd h1 haP
      · exact h1
    have hat : M.tail a := (hQd.1.1 a (by rw [hQe]; simp)).2
    have haP' : M.edgeInv a ∉ P := fun h' => by
      have := hC.tail_of_mem h'
      exact (FaceShape.tail_edgeInv hm a).mp this hat
    have e1 : side (M.edgeInv a) = side a := hC.col.2.2.2 a (by tauto)
    have hv : ¬ CutSetup.OnPath M P (dartTailVertex M (M.edgeInv a)) := by
      have : dartTailVertex M (M.edgeInv a) = dartTailVertex M q := hhead
      rw [this]; exact hnop
    have := hC.side_eq_of_not_onPath hv hchain
    right
    rw [this, e1, hside]

end Claim

section Extreme

variable {𝒢 : Set (List (Fin N))}

/-- Two darts with the same tail on the same path coincide, in terms of the scan: the scan
positions of distinct darts at a vertex differ. -/
theorem scan_ne {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
    (hC : CutSetup M P side s t) {a₀ : Fin N} (ha₀ : SrcRef M s a₀) {p ref q : Fin N}
    (hr : CutSetup.IsRef M P s a₀ ref p) (hq : dartTailVertex M q = dartTailVertex M p)
    (hqp : q ≠ p) :
    scanIdx M.toCombinatorialMap.rot⁻¹ ref q ≠ scanIdx M.toCombinatorialMap.rot⁻¹ ref p := by
  intro he
  have h1 := (scanIdx_spec (hC.ref_sameCycle ha₀ hr (y := q) hq)).2
  have h2 := (scanIdx_spec (hC.ref_sameCycle ha₀ hr (y := p) rfl)).2
  rw [he] at h1
  exact hqp (h1.symm.trans h2)

theorem leftmost_of_min_family (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) {s t : MapVertex M}
    (hs : IsSourceV M s) (ht : IsSinkV M t) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    {P : List (Fin N)} (hP : P ∈ 𝒢)
    (hmin : ∀ Q ∈ 𝒢, keyAux M a₀ P ≤ keyAux M a₀ Q) :
    ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P false := by
  intro Q hQ
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB (hF.ssPath P hP)
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  have hss : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
  have htt : t' = t := (ht₀ t' hC.snk).trans (ht₀ t ht).symm
  subst hss htt
  have hQd := ssPath_dart hB hC.src hC.snk (hF.ssPath Q hQ)
  have hm := hC.noMissing
  have case1 : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B →
      (∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q) →
      q ∈ P ∨ side q = false := by
    intro A q B hQe ⟨A_P, p, B_P, hPe, hpq⟩
    by_cases hqp : q = p
    · left; rw [hqp, hPe]; simp
    have hP' : A_P ++ p :: B_P ∈ 𝒢 := hPe ▸ hP
    have hQ' : A ++ q :: B ∈ 𝒢 := hQe ▸ hQ
    rcases hF.splice hP' hQ' hpq with h1 | hsp
    · left; rw [hPe]; exact h1
    right
    by_contra hne
    have htrue : side q = true := by simpa using hne
    have hr := hC.isRef_nextRef (a₀ := a₀) hPe
    have hqt : M.tail q := (hQd.1.1 q (by rw [hQe]; simp)).2
    have lc := (hC.local_colour ha₀ (by rw [hPe]; simp) hr hqt hpq.symm hqp).mp htrue
    have hle := hmin _ hsp
    rw [hPe, keyAux_append, keyAux_append] at hle
    have hlt : keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (q :: B) <
        keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (p :: B_P) := by
      have h1 : keyAux M (nextRef M a₀ A_P) (q :: B) < keyAux M (nextRef M a₀ A_P) (p :: B_P) :=
        List.Lex.rel lc
      exact List.Lex.append_left (· < ·) h1 _
    exact absurd hlt (not_lt.mpr hle)
  intro d hd
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hd
  rcases claim_of_case1 hC false hQd case1 A d B hAB with h1 | h1
  · exact Or.inl h1
  · exact (hC.mem_sideDarts_iff false d).mpr (Or.inl h1)



theorem rightmost_of_max_family (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) {s t : MapVertex M}
    (hs : IsSourceV M s) (ht : IsSinkV M t) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    {P : List (Fin N)} (hP : P ∈ 𝒢)
    (hmax : ∀ Q ∈ 𝒢, keyAux M a₀ Q ≤ keyAux M a₀ P) :
    ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P true := by
  intro Q hQ
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB (hF.ssPath P hP)
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  have hss : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
  have htt : t' = t := (ht₀ t' hC.snk).trans (ht₀ t ht).symm
  subst hss htt
  have hQd := ssPath_dart hB hC.src hC.snk (hF.ssPath Q hQ)
  have case1 : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B →
      (∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q) →
      q ∈ P ∨ side q = true := by
    intro A q B hQe ⟨A_P, p, B_P, hPe, hpq⟩
    by_cases hqp : q = p
    · left; rw [hqp, hPe]; simp
    have hP' : A_P ++ p :: B_P ∈ 𝒢 := hPe ▸ hP
    have hQ' : A ++ q :: B ∈ 𝒢 := hQe ▸ hQ
    rcases hF.splice hP' hQ' hpq with h1 | hsp
    · left; rw [hPe]; exact h1
    right
    by_contra hne
    have hr := hC.isRef_nextRef (a₀ := a₀) hPe
    have hqt : M.tail q := (hQd.1.1 q (by rw [hQe]; simp)).2
    have hnl : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A_P) q <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A_P) p := fun hl =>
      hne ((hC.local_colour ha₀ (by rw [hPe]; simp) hr hqt hpq.symm hqp).mpr hl)
    have hlt := lt_of_le_of_ne (not_lt.mp hnl) (scan_ne hC ha₀ hr hpq.symm hqp).symm
    have hle := hmax _ hsp
    rw [hPe, keyAux_append, keyAux_append] at hle
    have hlt2 : keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (p :: B_P) <
        keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (q :: B) := by
      have h1 : keyAux M (nextRef M a₀ A_P) (p :: B_P) < keyAux M (nextRef M a₀ A_P) (q :: B) :=
        List.Lex.rel hlt
      exact List.Lex.append_left (· < ·) h1 _
    exact absurd hlt2 (not_lt.mpr hle)
  intro d hd
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hd
  rcases claim_of_case1 hC true hQd case1 A d B hAB with h1 | h1
  · exact Or.inl h1
  · exact (hC.mem_sideDarts_iff true d).mpr (Or.inl h1)

end Extreme

section Exists

variable {𝒢 : Set (List (Fin N))}

theorem exists_leftmost_family (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) (hne : 𝒢.Nonempty) :
    ∃ P ∈ 𝒢, ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P false := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image 𝒢 (keyAux M a₀) hF.finite hne
  exact ⟨P, hP, leftmost_of_min_family hB hF hs ht ha₀ hP hmin⟩

theorem exists_rightmost_family (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) (hne : 𝒢.Nonempty) :
    ∃ P ∈ 𝒢, ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P true := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨P, hP, hmax⟩ := Set.exists_max_image 𝒢 (keyAux M a₀) hF.finite hne
  exact ⟨P, hP, rightmost_of_max_family hB hF hs ht ha₀ hP hmax⟩

/-- A tail dart in the closed side `c` of `P` that is not on `P` has colour `c`. -/
theorem side_eq_of_mem_sideDarts {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
    (hC : CutSetup M P side s t) (c : Bool) {q : Fin N} (hqP : q ∉ P) (hq : M.tail q)
    (hmem : q ∈ SideDarts M P c) : side q = c := by
  have hm := hC.noMissing
  have hq' : M.edgeInv q ∉ P := fun h' => by
    have := hC.tail_of_mem h'
    exact (FaceShape.tail_edgeInv hm q).mp this hq
  have e1 : side (M.edgeInv q) = side q := hC.col.2.2.2 q (by tauto)
  rcases (hC.mem_sideDarts_iff c q).mp hmem with h1 | h1
  · exact h1
  · rw [e1] at h1; exact h1

/-- Two extreme members of a family that diverge at a dart: contradiction. -/
theorem extreme_div_false (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) (c : Bool)
    {P P' A B B' : List (Fin N)} {p p' : Fin N} (hP : P ∈ 𝒢) (hP' : P' ∈ 𝒢)
    (h1 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P c)
    (h2 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P' c) (hPe : P = A ++ p :: B)
    (hPe' : P' = A ++ p' :: B') (hpp : p ≠ p') : False := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  obtain ⟨side, s1, t1, hC⟩ := exists_cutSetup hB (hF.ssPath P hP)
  obtain ⟨side', s2, t2, hC'⟩ := exists_cutSetup hB (hF.ssPath P' hP')
  have hss : s1 = s := (hs₀ s1 hC.src).trans (hs₀ s hs).symm
  have hss' : s2 = s := (hs₀ s2 hC'.src).trans (hs₀ s hs).symm
  subst hss hss'
  have hm := hC.noMissing
  have hr := hC.isRef_nextRef (a₀ := a₀) hPe
  have hr' := hC'.isRef_nextRef (a₀ := a₀) hPe'
  have hpt : M.tail p := hC.tail_of_mem (by rw [hPe]; simp)
  have hp't : M.tail p' := hC'.tail_of_mem (by rw [hPe']; simp)
  have htail : dartTailVertex M p = dartTailVertex M p' :=
    (hC.isRef_tail ha₀ hr).symm.trans (hC'.isRef_tail ha₀ hr')
  have hp'P : p' ∉ P := fun h' => hpp (hC.tail_inj (by rw [hPe]; simp) h' htail)
  have hpP' : p ∉ P' := fun h' => hpp (hC'.tail_inj h' (by rw [hPe']; simp) htail)
  have s1' : side p' = c := side_eq_of_mem_sideDarts hC c hp'P hp't
    (h1 P' hP' p' (by rw [hPe']; simp))
  have s2' : side' p = c := side_eq_of_mem_sideDarts hC' c hpP' hpt
    (h2 P hP p (by rw [hPe]; simp))
  have lc1 := hC.local_colour ha₀ (p := p) (by rw [hPe]; simp) hr hp't htail.symm (Ne.symm hpp)
  have lc2 := hC'.local_colour ha₀ (p := p') (by rw [hPe']; simp) hr' hpt htail hpp
  have n1 := scan_ne hC ha₀ hr htail.symm (Ne.symm hpp)
  have n2 := scan_ne hC' ha₀ hr' htail hpp
  cases c
  · have a1 : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p' <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p := fun h => by
      have := lc1.mpr h; rw [s1'] at this; exact absurd this (by decide)
    have a2 : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p' := fun h => by
      have := lc2.mpr h; rw [s2'] at this; exact absurd this (by decide)
    omega
  · have a1 := lc1.mp s1'
    have a2 := lc2.mp s2'
    omega


/-- Uniqueness of the extreme member (leftmost for `c = false`, rightmost for `c = true`) of a
family of paths of equal length. -/
theorem extreme_family_unique (hB : IsBipolar M) (hF : SpliceFamily M 𝒢)
    (hlen : ∀ P ∈ 𝒢, ∀ Q ∈ 𝒢, P.length = Q.length) (c : Bool) {P P' : List (Fin N)}
    (hP : P ∈ 𝒢) (hP' : P' ∈ 𝒢)
    (h1 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P c)
    (h2 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P' c) : P = P' := by
  by_contra hne
  obtain ⟨A, p, p', B, B', hPe, hPe', hpp⟩ := exists_divergence (hlen P hP P' hP') hne
  exact extreme_div_false hB hF c hP hP' h1 h2 hPe hPe' hpp

theorem exists_divergence_gen {α : Type*} {l l' : List α} (hne : l ≠ l') :
    (∃ A a a' B B', l = A ++ a :: B ∧ l' = A ++ a' :: B' ∧ a ≠ a') ∨
      (∃ r R, l' = l ++ r :: R) ∨ (∃ r R, l = l' ++ r :: R) := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact absurd rfl hne
    | cons y l'' => exact Or.inr (Or.inl ⟨y, l'', by simp⟩)
  | cons x l ih =>
    cases l' with
    | nil => exact Or.inr (Or.inr ⟨x, l, by simp⟩)
    | cons y l'' =>
      by_cases hxy : x = y
      · subst hxy
        rcases ih (l' := l'') (fun e => hne (by rw [e])) with
          ⟨A, a, a', B, B', h1, h2, h3⟩ | ⟨r, R, h⟩ | ⟨r, R, h⟩
        · exact Or.inl ⟨x :: A, a, a', B, B', by simp [h1], by simp [h2], h3⟩
        · exact Or.inr (Or.inl ⟨r, R, by simp [h]⟩)
        · exact Or.inr (Or.inr ⟨r, R, by simp [h]⟩)
      · exact Or.inl ⟨[], x, y, l, l'', rfl, rfl, hxy⟩

/-- Two distinct simple source-sink paths: neither is a proper prefix of the other. -/
theorem no_proper_prefix (hB : IsBipolar M) {P P' : List (Fin N)} (hP : IsSSPath M P)
    (hP' : IsSSPath M P') (r : Fin N) (R : List (Fin N)) : P' ≠ P ++ r :: R := by
  intro he
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  have hd := ssPath_dart hB hs ht hP
  have hd' := ssPath_dart hB hs ht hP'
  rw [he] at hd'
  obtain ⟨v, h1, h2⟩ := (isDartPathFromTo_append_iff s t P (r :: R)).mp hd'
  have hv : v = t := isDartPathFromTo_endpoint h1 hd
  obtain ⟨side, hC⟩ := exists_cutSetup_st hB hs ht hP'
  apply hC.tail_ne_snk (q := r) (by rw [he]; simp)
  rw [← hv]
  exact h2.2.1 r (by simp)

theorem extreme_family_unique_gen (hB : IsBipolar M) (hF : SpliceFamily M 𝒢) (c : Bool)
    {P P' : List (Fin N)} (hP : P ∈ 𝒢) (hP' : P' ∈ 𝒢)
    (h1 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P c)
    (h2 : ∀ Q ∈ 𝒢, ∀ d ∈ Q, d ∈ SideDarts M P' c) : P = P' := by
  by_contra hne
  rcases exists_divergence_gen hne with ⟨A, p, p', B, B', hPe, hPe', hpp⟩ | ⟨r, R, e⟩ | ⟨r, R, e⟩
  · exact extreme_div_false hB hF c hP hP' h1 h2 hPe hPe' hpp
  · exact no_proper_prefix hB (hF.ssPath P hP) (hF.ssPath P' hP') r R e
  · exact no_proper_prefix hB (hF.ssPath P' hP') (hF.ssPath P hP) r R e

end Exists

end FinGeod

end BipolarBusemann

end
