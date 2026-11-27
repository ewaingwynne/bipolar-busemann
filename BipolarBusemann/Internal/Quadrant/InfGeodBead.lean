module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutXdp
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach
public import BipolarBusemann.Internal.Quadrant.StructureBead

/-!
# Directed paths between bead vertices stay in the bead (packet G4, part 1)

For an `A ∩ B` time `m + 1` (`n = m + 1`), a directed path of the quadrant map between two vertices of
the bead `M̂_{0,n-1}` (ids `< (stageN ζ m).nv`) only visits vertices `< (stageN ζ m).nv`
(`path_vertices_lt`), and an active edge with both endpoints in the bead is an edge of the stage `m`
(`edge_lt_of_ends`).  Consequently the XDP distance between two bead vertices only depends on the bead.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

section Bead

variable {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
  (hB : ζ ∈ quadB (m + 1))

include hL hA hB

/-- Every vertex of the bead reaches the cut vertex. -/
theorem reach_cut {v : ℕ} (hv : v < (stageN ζ m).nv) :
    Quiver.Reachable (hpOf ζ v) (hpOf ζ (endId ζ (m + 1) false)) :=
  ((bead_vertex_iff hL hA hB v).mp hv).2

/-- The vertices of a path between bead vertices are bead vertices. -/
theorem path_vertices_lt {u v : HalfPlane ζ} (hu : hpNat u < (stageN ζ m).nv)
    (hv : hpNat v < (stageN ζ m).nv) (r : Quiver.Path u v) :
    ∀ w ∈ r.vertices, hpNat w < (stageN ζ m).nv := by
  intro w hw
  by_contra hwN
  rw [not_lt] at hwN
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hL hA
  obtain ⟨r1, r2, rfl⟩ := r.exists_eq_comp_of_mem_vertices hw
  have hc : hpOf ζ (endId ζ (m + 1) false) ∈ r1.vertices := by
    rcases path_visits_cut hL hUR hz hB hu r1 with h | h
    · omega
    · exact h
  obtain ⟨r11, r12, rfl⟩ := r1.exists_eq_comp_of_mem_vertices hc
  obtain ⟨q⟩ := reach_cut hL hA hB hv
  have hcl := path_length_zero_of_closed (r12.comp (r2.comp q))
  rw [Quiver.Path.length_comp, Quiver.Path.length_comp] at hcl
  have h0 : r12.length = 0 := by omega
  have := Quiver.Path.eq_of_length_zero r12 h0
  have h2 : endId ζ (m + 1) false = hpNat w := this
  omega

/-- An active edge with both endpoints in the bead is an edge of the stage `m`. -/
theorem edge_lt_of_ends {e u w : ℕ} (he : IsActiveEdge ζ e) (hu : edgeEnd ζ e false = some u)
    (hw : edgeEnd ζ e true = some w) (huN : u < (stageN ζ m).nv) (hwN : w < (stageN ζ m).nv) :
    e < (stageN ζ m).E.length := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  obtain ⟨k0, hk0, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨k, hk1, hk2⟩ : ∃ k, k0 ≤ k ∧ m + 1 ≤ k :=
    ⟨max k0 (m + 1), le_max_left _ _, le_max_right _ _⟩
  have hek : e < (stageN ζ k).E.length := lt_of_lt_of_le hk0 (KState.stageN_E_mono ζ hk1)
  have hu0 := hu
  rw [edgeEnd_tail_eq ζ hek, Option.some.injEq] at hu
  have := (cutInv_all hL hUR hz hB hk2).e1 e hge hek
  have hcu : u = endId ζ (m + 1) false := by
    rw [endId_succ_east_nil hUR hz]
    rcases this with h1 | h1
    · rw [← hu]; exact h1
    · omega
  subst hcu
  let a : hpOf ζ (endId ζ (m + 1) false) ⟶ hpOf ζ w := ⟨e, he, hu0, hw⟩
  obtain ⟨q⟩ := reach_cut hL hA hB hwN
  have hcl := path_length_zero_of_closed (a.toPath.comp q)
  rw [Quiver.Path.length_comp] at hcl
  simp at hcl

end Bead

end BipolarBusemann.Internal.Quadrant

end
