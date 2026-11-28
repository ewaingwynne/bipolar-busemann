/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideFace
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach

/-!
# Prop 3.7, geometry, step 4: ancestors of a bead vertex lie in the bead (packet G5b; S37.6)

Let `m + 1` be a cut time of a good sample path.

* `EdgeStep ζ S a b`: an active edge with id in `S` from the vertex `a` to the vertex `b`;
* `exists_reach_zero`: every endpoint of an active edge is reachable from the source `0`;
* `ancestor_lt`: a vertex joined by a chain of active edges to a vertex of the bead
  `M̂_{0,m}` (id `< nv`) is itself a vertex of the bead (cut property, acyclicity, and
  `bead_vertex_iff`);
* `edge_lt_of_ends_lt`: an active edge with both endpoints in the bead is an old edge, `e < m + 1`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

/-- One step of vertices along an active edge with id in `S`. -/
def EdgeStep (ζ : ℕ → Step) (S : Set ℕ) (a b : ℕ) : Prop :=
  ∃ e ∈ S, IsActiveEdge ζ e ∧ edgeEnd ζ e false = some a ∧ edgeEnd ζ e true = some b

theorem edgeStep_arrow {S : Set ℕ} {a b : ℕ} (h : EdgeStep ζ S a b) :
    Nonempty (hpOf ζ a ⟶ hpOf ζ b) := by
  obtain ⟨e, -, h1, h2, h3⟩ := h
  exact ⟨⟨e, h1, h2, h3⟩⟩

theorem reachable_of_rtg {S : Set ℕ} {a u : ℕ}
    (h : Relation.ReflTransGen (EdgeStep ζ S) a u) : Quiver.Reachable (hpOf ζ a) (hpOf ζ u) := by
  induction h with
  | refl => exact Quiver.Reachable.refl _
  | tail _ hstep ih =>
    obtain ⟨arr⟩ := edgeStep_arrow hstep
    exact ih.trans ⟨Quiver.Path.nil.cons arr⟩

/-- Every endpoint of an active edge lies below `nv` of some cut stage `≥ n`, and is reachable from `0`. -/
theorem exists_reach_zero (hg : BeadGood ζ) {e a : ℕ} (he : IsActiveEdge ζ e) {σ : Bool}
    (ha : edgeEnd ζ e σ = some a) : Quiver.Reachable (hpOf ζ 0) (hpOf ζ a) := by
  obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨m', hm', hc⟩ := exists_cut_ge hg k
  have hk' : e < (stageN ζ m').E.length := lt_of_lt_of_le hk (KState.stageN_E_mono ζ hm')
  have hw := (inv_stageN ζ m').wf
  have hlt : a < (stageN ζ m').nv := by
    have := hw.edge_lt hk'
    rcases σ with _ | _
    · rw [edgeEnd_tail_eq ζ hk', Option.some.injEq] at ha
      rw [← ha]; exact this.1
    · rw [edgeEnd_head_eq ζ hk', Option.some.injEq] at ha
      rw [← ha]; exact this.2
  exact ((bead_vertex_iff hg.1 hc.1 hc.2 a).mp hlt).1

/-- Ancestors of a vertex of the bead are vertices of the bead. -/
theorem ancestor_lt (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {S : Set ℕ} {a u : ℕ}
    (h : Relation.ReflTransGen (EdgeStep ζ S) a u) (hu : u < (stageN ζ m).nv) :
    a < (stageN ζ m).nv := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b, hab, hbu⟩
  · exact hu
  · obtain ⟨e, -, he, h1, -⟩ := hab
    have h0 := exists_reach_zero hg he h1
    have hr := reachable_of_rtg h
    have hu' := ((bead_vertex_iff hg.1 hc.1 hc.2 u).mp hu).2
    exact (bead_vertex_iff hg.1 hc.1 hc.2 a).mpr ⟨h0, hr.trans hu'⟩

/-- An active edge with both endpoints in the bead is an old edge. -/
theorem edge_lt_of_ends_lt (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {e a b : ℕ}
    (he : IsActiveEdge ζ e) (ha : edgeEnd ζ e false = some a) (hb : edgeEnd ζ e true = some b)
    (hal : a < (stageN ζ m).nv) (hbl : b < (stageN ζ m).nv) : e < m + 1 := by
  by_contra hne
  push Not at hne
  have hE := E_length_at_cut hg.1 hc.1
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hg.1 hc.1
  obtain ⟨k0, hk0, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨k, hk1, hk2⟩ : ∃ k, k0 ≤ k ∧ m + 1 ≤ k := ⟨max k0 (m + 1), le_max_left _ _, le_max_right _ _⟩
  have hek : e < (stageN ζ k).E.length := lt_of_lt_of_le hk0 (KState.stageN_E_mono ζ hk1)
  have h1 := (cutInv_all hg.1 hUR hz hc.2 hk2).e1 e (by omega) hek
  have ha0 := ha
  rw [edgeEnd_tail_eq ζ hek, Option.some.injEq] at ha
  have hal' : ((stageN ζ k).edge e).tail < (stageN ζ m).nv := by rw [ha]; exact hal
  have hac : a = endId ζ (m + 1) false := by
    rw [endId_succ_east_nil hUR hz, ← ha]
    rcases h1 with h | h
    · exact h
    · omega
  have harrow : hpOf ζ (endId ζ (m + 1) false) ⟶ hpOf ζ b :=
    ⟨e, he, by rw [← hac]; exact ha0, hb⟩
  obtain ⟨p⟩ := ((bead_vertex_iff hg.1 hc.1 hc.2 b).mp hbl).2
  have hcl := path_length_zero_of_closed ((Quiver.Path.nil.cons harrow).comp p)
  rw [Quiver.Path.length_comp] at hcl
  simp at hcl

end BipolarBusemann.Internal.Quadrant

end
