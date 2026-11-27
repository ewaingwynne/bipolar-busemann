module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesOuter
public import BipolarBusemann.Internal.CutGlue.PiecesVertices

/-!
# Vertices, sources and sinks of the cut pieces (packet CG5, part 6)

`vmap` embeds the vertices of a restriction `M'` into the vertices of `M`; directed steps of `M'`
map to directed steps of `M`.  Hence `M'` is acyclic.  Every vertex of the closed side `c` other
than the source (resp. sink) of `M` has an incoming (resp. outgoing) dart of `M'`: for vertices on
`P` this is a dart of `P`, for the other vertices all darts have the same colour so the incoming
dart of `M` already lies in the side.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

section Vmap

variable {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}

/-- The embedding of the vertices of a restriction. -/
def vmap (hR : IsRestriction M M' ι) : MapVertex M' → MapVertex M :=
  Quotient.map ι (fun _ _ hab => restr_sameCycle_of hR hab)

theorem vmap_tail (hR : IsRestriction M M' ι) (d : Fin N') :
    vmap hR (dartTailVertex M' d) = dartTailVertex M (ι d) := rfl

theorem vmap_head (hR : IsRestriction M M' ι) (d : Fin N') :
    vmap hR (dartHeadVertex M' d) = dartHeadVertex M (ι d) := by
  change Quotient.mk _ (ι (M'.edgeInv d)) = Quotient.mk _ (M.edgeInv (ι d))
  rw [hR.1]

theorem vmap_injective (hR : IsRestriction M M' ι) : Function.Injective (vmap hR) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound (restr_sameCycle_of' hR (Quotient.exact hab))

theorem directedStep_vmap (hR : IsRestriction M M' ι) {u v : MapVertex M'}
    (h : M'.directedStep u v) : M.directedStep (vmap hR u) (vmap hR v) := by
  obtain ⟨d, hm, ht, rfl, rfl⟩ := h
  refine ⟨ι d, ?_, (hR.2.2.2 d).mp ht, rfl, ?_⟩
  · intro hmiss; exact hm ((hR.2.2.1 d).mpr hmiss)
  · change Quotient.mk _ (M.edgeInv (ι d)) = Quotient.mk _ (ι (M'.edgeInv d))
    rw [hR.1]

theorem isAcyclic_restrict (hR : IsRestriction M M' ι) (hA : M.IsAcyclic) : M'.IsAcyclic := by
  intro v hv
  exact hA (vmap hR v) (Relation.TransGen.lift (vmap hR) (fun _ _ h => directedStep_vmap hR h) v v hv)

end Vmap

/-- If `v ≠ s` lies on the simple path (a list of vertices), it is the head of a dart of `P`. -/
theorem exists_head_of_mem_pathVertices :
    ∀ (l : List (Fin N)) (hl : l ≠ []) (_ : l.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d'))
      (v : MapVertex M), v ∈ pathVertices M l → v ≠ dartTailVertex M (l.head hl) →
      ∃ p ∈ l, dartHeadVertex M p = v := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl
  | cons a l ih =>
    intro _ hc v hv hne
    cases l with
    | nil =>
      have hv2 : v = dartTailVertex M a ∨ v = dartHeadVertex M a := by
        simpa [pathVertices] using hv
      rcases hv2 with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨a, by simp, rfl⟩
    | cons b l' =>
      rw [List.isChain_cons_cons] at hc
      have hab : dartHeadVertex M a = dartTailVertex M b :=
        (FaceShape.vtx_eq_iff M (M.edgeInv a) b).mpr hc.1
      have hv' : v = dartTailVertex M a ∨ v ∈ pathVertices M (b :: l') := by
        simpa [pathVertices, List.getLast?_cons_cons] using hv
      rcases hv' with rfl | hv'
      · exact absurd rfl hne
      · by_cases hvb : v = dartTailVertex M b
        · exact ⟨a, by simp, by rw [hab, hvb]⟩
        · obtain ⟨p, hp, hpv⟩ := ih (by simp) hc.2 v hv' (by simpa using hvb)
          exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem exists_head_ne_s {v : MapVertex M} (hv : OnPath M P v) (hne : v ≠ s) :
    ∃ p ∈ P, dartHeadVertex M p = v := by
  refine exists_head_of_mem_pathVertices P h.ne_nil h.path.1.2 v ((h.onPath_iff v).mp hv) ?_
  obtain ⟨p₀, rest, hP⟩ : ∃ p₀ rest, P = p₀ :: rest := by
    cases hl : P with
    | nil => exact absurd hl h.ne_nil
    | cons p₀ rest => exact ⟨p₀, rest, rfl⟩
  have : dartTailVertex M (P.head h.ne_nil) = s := by
    have := h.path.2.1 p₀ (by rw [hP]; rfl)
    simp [hP, this]
  rwa [this]

theorem exists_tail_ne_t {v : MapVertex M} (hv : OnPath M P v) (hne : v ≠ t) :
    ∃ p ∈ P, dartTailVertex M p = v := by
  have hv' := (h.onPath_iff v).mp hv
  simp only [pathVertices, List.mem_append, List.mem_map] at hv'
  rcases hv' with ⟨p, hp, hpv⟩ | hv'
  · exact ⟨p, hp, hpv⟩
  · exfalso
    obtain ⟨q, hq, hqv⟩ : ∃ q, P.getLast? = some q ∧ dartHeadVertex M q = v := by
      cases hl : P.getLast? with
      | none => simp [hl] at hv'
      | some q => simp [hl] at hv'; exact ⟨q, rfl, hv'.symm⟩
    exact hne (hqv.symm.trans (h.path.2.2.1 q (by rw [hq]; rfl)))

variable {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
  (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c)

include hR hr

/-- If `d` is a forward dart of the side, with head vertex `vmap w`, then `w` has an incoming dart
in `M'`. -/
theorem step_in_of_dart {d : Fin N} (hd : d ∈ Set.range ι) (ht : M.tail d) {w : MapVertex M'}
    (hw : dartHeadVertex M d = vmap hR w) : ∃ u, M'.directedStep u w := by
  obtain ⟨d₁, rfl⟩ := hd
  refine ⟨dartTailVertex M' d₁, d₁, ?_, (hR.2.2.2 d₁).mpr ht, rfl, ?_⟩
  · intro hmiss; exact h.noMissing _ ((hR.2.2.1 d₁).mp hmiss)
  · apply vmap_injective hR
    rw [← hw, ← vmap_head hR]
    rfl

theorem step_out_of_dart {d : Fin N} (hd : d ∈ Set.range ι) (ht : M.tail d) {w : MapVertex M'}
    (hw : dartTailVertex M d = vmap hR w) : ∃ u, M'.directedStep w u := by
  obtain ⟨d₁, rfl⟩ := hd
  refine ⟨dartHeadVertex M' d₁, d₁, ?_, (hR.2.2.2 d₁).mpr ht, ?_, rfl⟩
  · intro hmiss; exact h.noMissing _ ((hR.2.2.1 d₁).mp hmiss)
  · apply vmap_injective hR
    rw [← hw]
    rfl

theorem mem_range_of_not_onPath {d₁ : Fin N'}
    (hv : ¬ OnPath M P (dartTailVertex M (ι d₁))) {e : Fin N}
    (he : dartTailVertex M e = dartTailVertex M (ι d₁)) : e ∈ Set.range ι := by
  have hmemd : ι d₁ ∈ SideDarts M P c := hr ▸ ⟨d₁, rfl⟩
  rw [h.mem_sideDarts_iff] at hmemd
  have hns : ¬ (ι d₁ ∈ P ∨ M.edgeInv (ι d₁) ∈ P) := by
    rintro (h1 | h1)
    · exact hv ⟨_, h1, Or.inl rfl⟩
    · exact hv ⟨_, h1, Or.inr (by unfold dartHeadVertex; rw [M.edgeInv_invol]; rfl)⟩
  rw [h.col.2.2.2 _ hns] at hmemd
  have hc : side (ι d₁) = c := by rcases hmemd with h1 | h1 <;> exact h1
  have hrot : M.rot.SameCycle (ι d₁) e := (FaceShape.vtx_eq_iff M (ι d₁) e).mp he.symm
  have := h.side_eq_of_not_onPath hv hrot
  rw [hr, h.mem_sideDarts_iff]
  exact Or.inl (this.trans hc)

theorem exists_incoming {w : MapVertex M'} (hw : vmap hR w ≠ s) : ∃ u, M'.directedStep u w := by
  obtain ⟨d', rfl⟩ := Quotient.exists_rep w
  have hvt : vmap hR (Quotient.mk _ d') = dartTailVertex M (ι d') := rfl
  have hnsrc : ¬ IsSourceV M (dartTailVertex M (ι d')) := by
    intro hsrc
    obtain ⟨_, _, huniq⟩ := h.bip.exists_source
    exact hw (hvt ▸ ((huniq _ hsrc).trans (huniq s h.src).symm))
  have hinc : ∃ u, M.directedStep u (dartTailVertex M (ι d')) := by
    unfold IsSourceV at hnsrc; push Not at hnsrc; exact hnsrc
  obtain ⟨u, d, hdm, hdt, hdu, hdv⟩ := hinc
  by_cases hon : OnPath M P (dartTailVertex M (ι d'))
  · obtain ⟨p, hp, hpv⟩ := h.exists_head_ne_s hon (hvt ▸ hw)
    exact h.step_in_of_dart hR hr (by rw [hr]; exact (h.seam_mem c hp).1) (h.tail_of_mem hp)
      (by rw [hpv, hvt])
  · have he : M.edgeInv d ∈ Set.range ι :=
      h.mem_range_of_not_onPath hR hr hon (by rw [← hdv]; rfl)
    have hd : d ∈ Set.range ι := by
      have := (h.sideDarts_closed c) _ (hr ▸ he)
      rw [M.edgeInv_invol] at this
      rw [hr]; exact this
    exact h.step_in_of_dart hR hr hd hdt (by rw [hvt, ← hdv]; rfl)

theorem exists_outgoing {w : MapVertex M'} (hw : vmap hR w ≠ t) : ∃ u, M'.directedStep w u := by
  obtain ⟨d', rfl⟩ := Quotient.exists_rep w
  have hvt : vmap hR (Quotient.mk _ d') = dartTailVertex M (ι d') := rfl
  have hnsnk : ¬ IsSinkV M (dartTailVertex M (ι d')) := by
    intro hsnk
    obtain ⟨_, _, huniq⟩ := h.bip.exists_sink
    exact hw (hvt ▸ ((huniq _ hsnk).trans (huniq t h.snk).symm))
  have hout : ∃ u, M.directedStep (dartTailVertex M (ι d')) u := by
    unfold IsSinkV at hnsnk; push Not at hnsnk; exact hnsnk
  obtain ⟨u, d, hdm, hdt, hdu, hdv⟩ := hout
  by_cases hon : OnPath M P (dartTailVertex M (ι d'))
  · obtain ⟨p, hp, hpv⟩ := h.exists_tail_ne_t hon (hvt ▸ hw)
    exact h.step_out_of_dart hR hr (by rw [hr]; exact (h.seam_mem c hp).1) (h.tail_of_mem hp)
      (by rw [hpv, hvt])
  · have hd : d ∈ Set.range ι :=
      h.mem_range_of_not_onPath hR hr hon (by rw [← hdu]; rfl)
    exact h.step_out_of_dart hR hr hd hdt (by rw [hvt, ← hdu]; rfl)

end CutSetup

end CutGlue

end BipolarBusemann

end
