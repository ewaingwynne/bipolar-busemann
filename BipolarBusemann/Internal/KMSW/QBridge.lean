module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMapPlanar

/-!
# Vertex ids are the vertices of the map (packet K4a)

For a reachable state `s` the vertex id `s.vt d` of a dart is a complete invariant of its rotation cycle:
`s.vt x = s.vt y ↔ rot.SameCycle x y` (the map has exactly `nv` vertices, by `χ = 2` and the count
invariant).  Consequently directed steps, sources and sinks of the completed map are read on the ids.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

theorem Good.vt_lt (h : Good s) (d : Fin (2 * s.E.length)) : s.vt d.1 < s.nv := by
  have hlt : d.1 / 2 < s.E.length := by have := d.2; omega
  have := h.inv.wf.edge_lt hlt
  unfold vt
  split_ifs
  · exact this.1
  · exact this.2

theorem Good.numVertices_eq (h : Good s) : (kmapCM s h).numVertices = s.nv := by
  have hE := Good.numEdges h
  have hF := Good.numFaces h
  have hc := h.geo.count
  have hχ := Good.eulerChar_eq_two h
  unfold CombinatorialMap.eulerChar at hχ
  omega

/-- The vertex id determines the rotation cycle of a dart. -/
theorem Good.vt_eq_iff (h : Good s) {x y : Fin (2 * s.E.length)} :
    s.vt x.1 = s.vt y.1 ↔ (kmapCM s h).rot.SameCycle x y := by
  classical
  refine ⟨fun hxy => ?_, fun hxy => Good.vt_sameCycle h hxy⟩
  have hex : ∀ v : Fin s.nv, ∃ d : Fin (2 * s.E.length), s.vt d.1 = v.1 := by
    intro v
    obtain ⟨e, he, hev⟩ := h.geo.surj v.1 v.2
    rcases hev with hev | hev
    · exact ⟨⟨2 * e, by omega⟩, by simp [vt_fwd, hev]⟩
    · exact ⟨⟨2 * e + 1, by omega⟩, by simp [vt_bwd, hev]⟩
  choose dOf hdOf using hex
  let g : Fin s.nv → CombinatorialMap.VertexQuotient (kmapCM s h) := fun v =>
    Quotient.mk (Equiv.Perm.SameCycle.setoid (kmapCM s h).rot) (dOf v)
  have hinj : Function.Injective g := by
    intro v w hvw
    have hsc : (kmapCM s h).rot.SameCycle (dOf v) (dOf w) := Quotient.exact hvw
    have := Good.vt_sameCycle h hsc
    rw [hdOf v, hdOf w] at this
    exact Fin.ext this
  have hcard : Fintype.card (CombinatorialMap.VertexQuotient (kmapCM s h)) = Fintype.card (Fin s.nv) := by
    have := Good.numVertices_eq h
    simpa [CombinatorialMap.numVertices] using this
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard.symm⟩
  have key : ∀ z : Fin (2 * s.E.length),
      Quotient.mk (Equiv.Perm.SameCycle.setoid (kmapCM s h).rot) z = g ⟨s.vt z.1, Good.vt_lt h z⟩ := by
    intro z
    obtain ⟨v, hv⟩ := hbij.2 (Quotient.mk _ z)
    have hsc : (kmapCM s h).rot.SameCycle (dOf v) z := Quotient.exact hv
    have := Good.vt_sameCycle h hsc
    rw [hdOf v] at this
    have e : (⟨s.vt z.1, Good.vt_lt h z⟩ : Fin s.nv) = v := Fin.ext this.symm
    rw [e]; exact hv.symm
  have e : (⟨s.vt x.1, Good.vt_lt h x⟩ : Fin s.nv) = ⟨s.vt y.1, Good.vt_lt h y⟩ := Fin.ext hxy
  have h1 : Quotient.mk (Equiv.Perm.SameCycle.setoid (kmapCM s h).rot) x =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (kmapCM s h).rot) y := by
    rw [key x, key y, e]
  exact Quotient.exact h1

end KState

end BipolarBusemann

end
