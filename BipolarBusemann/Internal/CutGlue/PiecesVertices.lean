module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesFaces

/-!
# Counting vertices and edges of the cut pieces (packet CG5, part 3)

For a bipolar map `M` with simple source-sink path `P` (`CutSetup`) and restrictions `M'` to the
closed sides `SideDarts M P c`:

* the vertices of `M'` are the vertices of `M` touching `SideDarts M P c` (`numVertices_restrict`);
* a vertex touches both closed sides iff it lies on `P` (`inter_vertices`), and there are
  `|P| + 1` of them (`ncard_onPath`);
* `numVertices M + (|P| + 1) = V_true + V_false` (`numVertices_eq`);
* `2 * numEdges M' = |SideDarts M P c|` and the two sides overlap in the `2|P|` seam darts
  (`two_mul_numEdges_restrict`, `numEdges_sum`).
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

/-- The number of vertices as a cardinality of a set of vertices. -/
theorem numVertices_eq_ncard (M : DirectedMapWithMissing (Fin N)) :
    M.toCombinatorialMap.numVertices = (Set.univ : Set (MapVertex M)).ncard := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  unfold CombinatorialMap.numVertices
  convert rfl

/-- The vertices touching a set of darts. -/
def touch (M : DirectedMapWithMissing (Fin N)) (S : Set (Fin N)) : Set (MapVertex M) :=
  {v | ∃ d ∈ S, dartTailVertex M d = v}

theorem numVertices_restrict {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
    (hR : IsRestriction M M' ι) :
    M'.toCombinatorialMap.numVertices = (touch M (Set.range ι)).ncard := by
  rw [numVertices_eq_ncard]
  let vmap : MapVertex M' → MapVertex M :=
    Quotient.map ι (fun a b hab => restr_sameCycle_of hR hab)
  have hinj : Function.Injective vmap := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact Quotient.sound (restr_sameCycle_of' hR (Quotient.exact hab))
  have himg : vmap '' Set.univ = touch M (Set.range ι) := by
    ext v
    constructor
    · rintro ⟨q, -, rfl⟩
      induction q using Quotient.inductionOn with
      | _ a => exact ⟨ι a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨a, rfl⟩, rfl⟩
      exact ⟨Quotient.mk _ a, trivial, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

theorem two_mul_numEdges_restrict {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')}
    {ι : Fin N' ↪ Fin N} :
    2 * M'.toCombinatorialMap.numEdges = (Set.range ι).ncard := by
  rw [CombinatorialMap.two_mul_numEdges, Set.ncard_range_of_injective ι.injective]
  simp

theorem two_mul_numEdges (M : DirectedMapWithMissing (Fin N)) :
    2 * M.toCombinatorialMap.numEdges = N := by
  rw [CombinatorialMap.two_mul_numEdges]; simp

/-- The list of vertices of a path. -/
def pathVertices (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : List (MapVertex M) :=
  P.map (dartTailVertex M) ++ (P.getLast?.map (dartHeadVertex M)).toList

theorem head_mem_pathVertices (hc : P.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d')) :
    ∀ p ∈ P, dartHeadVertex M p ∈ pathVertices M P := by
  induction P with
  | nil => intro p hp; simp at hp
  | cons a l ih =>
    intro p hp
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hp
      subst hp
      simp [pathVertices]
    | cons b l' =>
      rw [List.isChain_cons_cons] at hc
      have hab : dartHeadVertex M a = dartTailVertex M b :=
        (FaceShape.vtx_eq_iff M (M.edgeInv a) b).mpr hc.1
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hab]; simp [pathVertices]
      · have := ih hc.2 p hp'
        simp only [pathVertices, List.map_cons, List.getLast?_cons_cons, List.mem_append,
          List.mem_cons] at this ⊢
        tauto

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem onPath_iff (v : MapVertex M) : OnPath M P v ↔ v ∈ pathVertices M P := by
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · simp only [pathVertices, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, hp, rfl⟩
    · exact head_mem_pathVertices h.path.1.2 p hp
  · intro hv
    simp only [pathVertices, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨p, hp, rfl⟩ | hv
    · exact ⟨p, hp, Or.inl rfl⟩
    · obtain ⟨p, hp, hpv⟩ : ∃ p, P.getLast? = some p ∧ dartHeadVertex M p = v := by
        cases hl : P.getLast? with
        | none => simp [hl] at hv
        | some p => simp [hl] at hv; exact ⟨p, rfl, hv.symm⟩
      exact ⟨p, List.mem_of_getLast? hp, Or.inr hpv⟩

theorem ncard_onPath : {v | OnPath M P v}.ncard = P.length + 1 := by
  have hn : (pathVertices M P).Nodup := h.simple.2
  have : {v | OnPath M P v} = ((pathVertices M P).toFinset : Set (MapVertex M)) := by
    ext v; simp [h.onPath_iff]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]
  obtain ⟨p, hp⟩ : ∃ p, P.getLast? = some p := by
    cases hl : P.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ne_nil
    | some p => exact ⟨p, rfl⟩
  simp [pathVertices, hp]

theorem inter_vertices :
    touch M (SideDarts M P true) ∩ touch M (SideDarts M P false) = {v | OnPath M P v} := by
  ext v
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, ⟨d', hd', hdd'⟩⟩
    by_contra hv
    have hns : ¬ (d ∈ P ∨ M.edgeInv d ∈ P) := by
      rintro (h1 | h1)
      · exact hv ⟨d, h1, Or.inl rfl⟩
      · exact hv ⟨_, h1, Or.inr (by unfold dartHeadVertex; rw [M.edgeInv_invol]; rfl)⟩
    have hns' : ¬ (d' ∈ P ∨ M.edgeInv d' ∈ P) := by
      rintro (h1 | h1)
      · exact hv ⟨d', h1, Or.inl hdd'⟩
      · exact hv ⟨_, h1, Or.inr (by unfold dartHeadVertex; rw [M.edgeInv_invol]; exact hdd')⟩
    have hc : M.rot.SameCycle d d' := (FaceShape.vtx_eq_iff M d d').mp hdd'.symm
    have e1 := h.side_eq_of_not_onPath hv hc
    rw [h.mem_sideDarts_iff] at hd hd'
    rw [h.col.2.2.2 d hns] at hd
    rw [h.col.2.2.2 d' hns'] at hd'
    have a1 : side d = true := by rcases hd with h1 | h1 <;> exact h1
    have a2 : side d' = false := by rcases hd' with h1 | h1 <;> exact h1
    rw [a1] at e1; rw [a2] at e1; exact absurd e1 (by decide)
  · rintro ⟨p, hp, rfl | rfl⟩
    · refine ⟨⟨p, ?_, rfl⟩, ⟨p, ?_, rfl⟩⟩
      · rw [h.mem_sideDarts_iff]; exact Or.inl (h.side_of_mem hp)
      · rw [h.mem_sideDarts_iff]; exact Or.inr (h.side_edgeInv_of_mem hp)
    · refine ⟨⟨M.edgeInv p, ?_, rfl⟩, ⟨M.edgeInv p, ?_, rfl⟩⟩
      · rw [h.mem_sideDarts_iff, M.edgeInv_invol]; exact Or.inr (h.side_of_mem hp)
      · rw [h.mem_sideDarts_iff]; exact Or.inl (h.side_edgeInv_of_mem hp)

theorem union_vertices :
    touch M (SideDarts M P true) ∪ touch M (SideDarts M P false) = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  obtain ⟨d, rfl⟩ := Quotient.exists_rep v
  have : d ∈ SideDarts M P true ∪ SideDarts M P false := by
    rw [sideDarts_union h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩]; trivial
  rcases this with h1 | h1
  · exact Or.inl ⟨d, h1, rfl⟩
  · exact Or.inr ⟨d, h1, rfl⟩

theorem numVertices_eq :
    M.toCombinatorialMap.numVertices + (P.length + 1) =
      (touch M (SideDarts M P true)).ncard + (touch M (SideDarts M P false)).ncard := by
  rw [← h.ncard_onPath, ← h.inter_vertices, numVertices_eq_ncard,
    ← h.union_vertices, Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)]

theorem ncard_seam : {d | d ∈ P ∨ M.edgeInv d ∈ P}.ncard = 2 * P.length := by
  have hn : P.Nodup := IsSimplePath.nodup h.simple
  have e : {d | d ∈ P ∨ M.edgeInv d ∈ P} = (P.toFinset : Set (Fin N)) ∪
      (P.toFinset.image M.edgeInv : Set (Fin N)) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, List.mem_toFinset, Finset.mem_image]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr ⟨_, h1, M.edgeInv_invol d⟩
    · rintro (h1 | ⟨p, hp, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr (by rw [M.edgeInv_invol]; exact hp)
  have hdis : Disjoint (P.toFinset : Set (Fin N)) (P.toFinset.image M.edgeInv : Set (Fin N)) := by
    refine Set.disjoint_left.mpr fun d hd hd' => ?_
    simp only [Finset.mem_coe, List.mem_toFinset, Finset.mem_image] at hd hd'
    obtain ⟨p, hp, rfl⟩ := hd'
    exact h.not_mem_edgeInv_of_mem hp hd
  rw [e, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ M.toCombinatorialMap.edgeInv.injective,
    List.toFinset_card_of_nodup hn]
  ring

theorem numEdges_sum {N₁ N₂ : ℕ} {M₁ : DirectedMapWithMissing (Fin N₁)}
    {M₂ : DirectedMapWithMissing (Fin N₂)} {ι₁ : Fin N₁ ↪ Fin N} {ι₂ : Fin N₂ ↪ Fin N}
    (h₁ : Set.range ι₁ = SideDarts M P true) (h₂ : Set.range ι₂ = SideDarts M P false) :
    M₁.toCombinatorialMap.numEdges + M₂.toCombinatorialMap.numEdges =
      M.toCombinatorialMap.numEdges + P.length := by
  have e := Set.ncard_union_add_ncard_inter (SideDarts M P true) (SideDarts M P false)
    (Set.toFinite _) (Set.toFinite _)
  rw [sideDarts_union h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩, Set.ncard_univ,
    sideDarts_inter h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩, h.ncard_seam] at e
  have a1 := two_mul_numEdges_restrict (M' := M₁) (ι := ι₁)
  have a2 := two_mul_numEdges_restrict (M' := M₂) (ι := ι₂)
  have a3 := two_mul_numEdges M
  rw [h₁] at a1; rw [h₂] at a2
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at e
  omega

end CutSetup

end CutGlue

end BipolarBusemann

end
