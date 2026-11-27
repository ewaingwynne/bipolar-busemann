module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesVmap
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen

/-!
# The cut pieces are bipolar, with the expected boundary lengths (packet CG5)

Let `M` be bipolar, `P` a simple source-sink path (`IsSSPath`; for the application a geodesic) and
`(M', ι)` a restriction of `M` to the closed left side `SideDarts M P true` (resp. closed right
side `SideDarts M P false`) whose marked face contains the reversed darts of `P` (resp. the darts of
`P`).  Then

* `isBipolar_cutLeft` (resp. `isBipolar_cutRight`): `IsBipolar M'`;
* `leftLen M' = leftLen M` and `rightLen M' = |P|` for the left piece;
  `leftLen M'' = |P|` and `rightLen M'' = rightLen M` for the right piece.

For the paper's Lemma 2.19 the lengths are `ℓ`, `|P| = h` and `h`, `r`.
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

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

variable {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
  (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c)

include hR hr

omit h hR in
theorem boundary_subset_range : boundarySet M P side c ⊆ Set.range ι := fun _ hd => hr ▸ hd.1

theorem isSourceV_iff (w : MapVertex M') : IsSourceV M' w ↔ vmap hR w = s := by
  constructor
  · intro hw
    by_contra hne
    exact hw (h.exists_incoming hR hr hne)
  · rintro hw ⟨u, hu⟩
    exact h.src ⟨vmap hR u, hw ▸ directedStep_vmap hR hu⟩

theorem isSinkV_iff (w : MapVertex M') : IsSinkV M' w ↔ vmap hR w = t := by
  constructor
  · intro hw
    by_contra hne
    exact hw (h.exists_outgoing hR hr hne)
  · rintro hw ⟨u, hu⟩
    exact h.snk ⟨vmap hR u, hw ▸ directedStep_vmap hR hu⟩

theorem exists_vmap_source : ∃ s' : MapVertex M', vmap hR s' = s := by
  obtain ⟨p₀, rest, hP⟩ : ∃ p₀ rest, P = p₀ :: rest := by
    cases hl : P with
    | nil => exact absurd hl h.ne_nil
    | cons p₀ rest => exact ⟨p₀, rest, rfl⟩
  have hp : p₀ ∈ P := by rw [hP]; simp
  obtain ⟨b, hb⟩ : p₀ ∈ Set.range ι := by rw [hr]; exact (h.seam_mem c hp).1
  refine ⟨dartTailVertex M' b, ?_⟩
  rw [vmap_tail, hb]
  exact h.path.2.1 p₀ (by rw [hP]; rfl)

theorem exists_vmap_sink : ∃ t' : MapVertex M', vmap hR t' = t := by
  obtain ⟨q, hq⟩ : ∃ q, P.getLast? = some q := by
    cases hl : P.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ne_nil
    | some q => exact ⟨q, rfl⟩
  have hp : q ∈ P := List.mem_of_getLast? hq
  obtain ⟨b, hb⟩ : M.edgeInv q ∈ Set.range ι := by rw [hr]; exact (h.seam_mem c hp).2
  refine ⟨dartTailVertex M' b, ?_⟩
  rw [vmap_tail, hb]
  exact h.path.2.2.1 q (by rw [hq]; rfl)

/-- The external face of the piece contains a dart at the source and a dart at the sink. -/
theorem outer_at_source {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c) :
    ∃ d, M'.IsOuter d ∧ vmap hR (dartTailVertex M' d) = s := by
  have key : ∀ e ∈ boundarySet M P side c, dartTailVertex M e = s →
      ∃ d, M'.IsOuter d ∧ vmap hR (dartTailVertex M' d) = s := by
    intro e he hes
    obtain ⟨d, rfl⟩ := boundary_subset_range hr he
    exact ⟨d, (h.isOuter_iff hR hr hd₀ hb₀ d).mpr he, hes⟩
  obtain ⟨p₀, rest, hP⟩ : ∃ p₀ rest, P = p₀ :: rest := by
    cases hl : P with
    | nil => exact absurd hl h.ne_nil
    | cons p₀ rest => exact ⟨p₀, rest, rfl⟩
  have hp₀ : dartTailVertex M p₀ = s := h.path.2.1 p₀ (by rw [hP]; rfl)
  cases c
  · exact key p₀ ((h.mem_boundary_false p₀).mpr (Or.inr (by rw [hP]; simp))) hp₀
  · obtain ⟨y, a, c', ha, hc', hall, hT, hF, hys, hyt⟩ := h.outer_run
    have hyo : M.IsOuter y := (hall y).mpr ⟨0, by omega, rfl⟩
    exact key y ((h.mem_boundary_true y).mpr (Or.inl ⟨h.noMissing y, hT 0 ha, hyo⟩)) hys

theorem outer_at_sink {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c) :
    ∃ d, M'.IsOuter d ∧ vmap hR (dartTailVertex M' d) = t := by
  have key : ∀ e ∈ boundarySet M P side c, dartTailVertex M e = t →
      ∃ d, M'.IsOuter d ∧ vmap hR (dartTailVertex M' d) = t := by
    intro e he hes
    obtain ⟨d, rfl⟩ := boundary_subset_range hr he
    exact ⟨d, (h.isOuter_iff hR hr hd₀ hb₀ d).mpr he, hes⟩
  obtain ⟨q, hq⟩ : ∃ q, P.getLast? = some q := by
    cases hl : P.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ne_nil
    | some q => exact ⟨q, rfl⟩
  have hqP : q ∈ P := List.mem_of_getLast? hq
  have hqh : dartHeadVertex M q = t := h.path.2.2.1 q (by rw [hq]; rfl)
  cases c
  · obtain ⟨y, a, c', ha, hc', hall, hT, hF, hys, hyt⟩ := h.outer_run
    have hyo : M.IsOuter (M.toCombinatorialMap.faceSucc^[a] y) :=
      (hall _).mpr ⟨a, by omega, rfl⟩
    refine key _ ((h.mem_boundary_false _).mpr (Or.inl ⟨h.noMissing _, ?_, hyo⟩)) hyt
    have := hF 0 hc'
    simpa using this
  · refine key (M.edgeInv q) ((h.mem_boundary_true _).mpr (Or.inr (by rw [M.edgeInv_invol]; exact hqP))) ?_
    exact hqh

theorem isBipolar_restrict {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀)
    (hb₀ : ι d₀ ∈ boundarySet M P side c) : IsBipolar M' := by
  obtain ⟨s', hs'⟩ := h.exists_vmap_source hR hr
  obtain ⟨t', ht'⟩ := h.exists_vmap_sink hR hr
  have hsrc : ∀ w, IsSourceV M' w → w = s' := fun w hw =>
    vmap_injective hR (((h.isSourceV_iff hR hr w).mp hw).trans hs'.symm)
  have hsnk : ∀ w, IsSinkV M' w → w = t' := fun w hw =>
    vmap_injective hR (((h.isSinkV_iff hR hr w).mp hw).trans ht'.symm)
  refine ⟨fun d hm => h.noMissing (ι d) ((hR.2.2.1 d).mp hm), (h.planar_restrict hR hr).1,
    isAcyclic_restrict hR h.bip.acyclic, ⟨s', (h.isSourceV_iff hR hr s').mpr hs', hsrc⟩,
    ⟨t', (h.isSinkV_iff hR hr t').mpr ht', hsnk⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨d, hd, hdv⟩ := h.outer_at_source hR hr hd₀ hb₀
    refine ⟨d, hd, ?_⟩
    rw [hsrc v hv]
    exact vmap_injective hR (hdv.trans hs'.symm)
  · intro v hv
    obtain ⟨d, hd, hdv⟩ := h.outer_at_sink hR hr hd₀ hb₀
    refine ⟨d, hd, ?_⟩
    rw [hsnk v hv]
    exact vmap_injective hR (hdv.trans ht'.symm)

theorem card_outer {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c)
    (Q : Fin N → Prop) :
    Nat.card {e' : Fin N' // M'.IsOuter e' ∧ ¬ M'.missing e' ∧ Q (ι e')} =
      {d | d ∈ boundarySet M P side c ∧ Q d}.ncard := by
  have e : {e' : Fin N' | M'.IsOuter e' ∧ ¬ M'.missing e' ∧ Q (ι e')} =
      ι ⁻¹' {d | d ∈ boundarySet M P side c ∧ Q d} := by
    ext e'
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [h.isOuter_iff hR hr hd₀ hb₀ e']
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, fun hm => h.noMissing _ ((hR.2.2.1 e').mp hm), h3⟩
  have := Set.ncard_preimage_of_injective_subset_range (f := ι) ι.injective
    (s := {d | d ∈ boundarySet M P side c ∧ Q d}) (fun d hd => boundary_subset_range hr hd.1)
  rw [← this, ← e]
  rfl

theorem leftLen_restrict {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c) :
    leftLen M' = {d | d ∈ boundarySet M P side c ∧ M.tail d}.ncard := by
  rw [← h.card_outer hR hr hd₀ hb₀ M.tail]
  unfold leftLen
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [hR.2.2.2 e])

theorem rightLen_restrict {d₀ : Fin N'} (hd₀ : M'.IsOuter d₀) (hb₀ : ι d₀ ∈ boundarySet M P side c) :
    rightLen M' = {d | d ∈ boundarySet M P side c ∧ ¬ M.tail d}.ncard := by
  rw [← h.card_outer hR hr hd₀ hb₀ (fun d => ¬ M.tail d)]
  unfold rightLen
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [hR.2.2.2 e])

end CutSetup

theorem leftLen_eq_ncard (M : DirectedMapWithMissing (Fin N)) : leftLen M = M.ulDarts.ncard := by
  unfold leftLen
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by
    simp only [DirectedMapWithMissing.ulDarts, Set.mem_ofPred_eq]; tauto)

theorem rightLen_eq_ncard (M : DirectedMapWithMissing (Fin N)) : rightLen M = M.lrDarts.ncard := by
  unfold rightLen
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by
    simp only [DirectedMapWithMissing.lrDarts, Set.mem_ofPred_eq]; tauto)

theorem ncard_mem_path {P : List (Fin N)} (hn : P.Nodup) : {d | d ∈ P}.ncard = P.length := by
  have : {d | d ∈ P} = (P.toFinset : Set (Fin N)) := by ext d; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]

theorem ncard_edgeInv_mem_path (M : DirectedMapWithMissing (Fin N)) {P : List (Fin N)}
    (hn : P.Nodup) : {d | M.edgeInv d ∈ P}.ncard = P.length := by
  have : {d | M.edgeInv d ∈ P} = M.edgeInv ⁻¹' {d | d ∈ P} := rfl
  rw [this, Set.ncard_preimage_of_injective_subset_range M.toCombinatorialMap.edgeInv.injective
    (fun d _ => M.toCombinatorialMap.edgeInv.surjective d |>.imp fun _ h => h), ncard_mem_path hn]

end CutGlue

end BipolarBusemann

end
