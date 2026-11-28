/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideLink

/-!
# Prop 3.7, geometry, step 13: the edge set of `M̂^side_s` on a bead (packet G5b; S37.6)

`dsl_dict`: for a dart `d'` of the side piece `Ml` of a bead, the edge `eid K (ι d')` lies in `DsetZ ζ side p s`
iff `d' ∈ dslF Ml side s`, given the boundary link of the `s`-th boundary vertex.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N Nl : ℕ}

theorem dsl_dict (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) (hm : ∀ d, ¬ M.missing d) {g : List (Fin N)}
    (hgt : ∀ d ∈ g, M.tail d) {p : ℕ → ℕ}
    (hP : ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, eid K d = e)) (side : Bool)
    {Ml : DirectedMapWithMissing (Fin Nl)} {ι : Fin Nl ↪ Fin N} (hR : IsRestriction M Ml ι)
    (hr : Set.range ι = SideDarts M g side) (s : ℕ) (u0 : MapVertex Ml)
    (hu0 : bdyVtxZ ζ side s = some (phiV K hR u0)) (hu0' : ∀ u, bdyVtxF Ml side s u ↔ u = u0)
    (d' : Fin Nl) :
    eid K (ι d') ∈ DsetZ ζ side p s ↔ d' ∈ dslF Ml side s := by
  have hmem : eid K (ι d') ∈ SideEdgesHalf ζ (Set.range p) side :=
    (eid_mem_iff_range hg.1 hc.1 hc.2 K hm hgt hP side hr _).mpr ⟨d', rfl⟩
  have hlt := eid_lt K hg.1 hc.1 (ι d')
  have hact : IsActiveEdge ζ (eid K (ι d')) := isActive_of_lt hg.1 hc.1 (by
    have := E_length_at_cut hg.1 hc.1; omega)
  have hmissM : ∀ f, ¬ Ml.missing f := fun f hf => hm _ ((hR.2.2.1 f).mp hf)
  have hanc := fun a' u' => anc_iff hg hc K hm hgt hP side hR hr a' u'
  -- a forward dart of the edge
  obtain ⟨f, hf, hft⟩ : ∃ f, (f = d' ∨ f = Ml.edgeInv d') ∧ Ml.tail f := by
    by_cases ht : Ml.tail d'
    · exact ⟨d', Or.inl rfl, ht⟩
    · refine ⟨Ml.edgeInv d', Or.inr rfl, ?_⟩
      have := Ml.tail_iff d' (hmissM d')
      by_contra h2
      exact ht (this.mpr h2)
  have hef : eid K (ι f) = eid K (ι d') := by
    rcases hf with rfl | rfl
    · rfl
    · rw [hR.1, eid_edgeInv]
  obtain ⟨e1, e2⟩ := fwd_ends_side hg.1 hc.1 K hR hft
  rw [hef] at e1 e2
  constructor
  · rintro ⟨-, -, a, b, u, ha, hb, hu, h1, h2⟩
    rw [hu0] at hu
    have hu' : u = phiV K hR u0 := (Option.some.inj hu).symm
    rw [e1] at ha
    rw [e2] at hb
    have ha' := (Option.some.inj ha).symm
    have hb' := (Option.some.inj hb).symm
    subst hu' ha' hb'
    exact ⟨f, hf, hft, hmissM f, u0, (hu0' u0).mpr rfl, (hanc _ _).mpr h1, (hanc _ _).mpr h2⟩
  · rintro ⟨f2, hf2, hf2t, -, u, hu, h1, h2⟩
    have hu' := (hu0' u).mp hu
    subst hu'
    have hef2 : eid K (ι f2) = eid K (ι d') := by
      rcases hf2 with rfl | rfl
      · rfl
      · rw [hR.1, eid_edgeInv]
    obtain ⟨e1', e2'⟩ := fwd_ends_side hg.1 hc.1 K hR hf2t
    rw [hef2] at e1' e2'
    exact ⟨hmem, hact, _, _, _, e1', e2', hu0, (hanc _ _).mp h1, (hanc _ _).mp h2⟩

end BipolarBusemann.Internal.Quadrant

end
