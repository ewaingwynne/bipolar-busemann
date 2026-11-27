/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach
public import BipolarBusemann.Internal.Quadrant.StructureLemma38

/-!
# The two boundary chains of the stage map at a cut time (packet G78b)

At an `A_{m+1} ∩ B_{m+1}` time, the upper-left list `UL` and the lower-right list `LR` of the stage
`stageN ζ m` are two forward chains of present edges from the source `0` to the sink
`endId ζ (m+1) false`.  Every cut vertex `λ̂_j^-` (`1 ≤ j ≤ m`, `A_j ∩ B_j`) is an end vertex of an edge
of each of the two chains (cut property).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem fw_last_head {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) (hl : l ≠ []) :
    (s.edge (l.getLast hl)).head = b := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons e l ih =>
    rw [KState.FW_cons_iff] at h
    by_cases hl' : l = []
    · subst hl'
      have := KState.FW_nil_iff.mp h.2
      simpa using this
    · have := ih h.2 hl'
      simpa [List.getLast_cons hl'] using this

/-- The stage at a cut time: `UL` and `LR` are forward chains from `0` to the sink. -/
theorem stage_boundary_chains {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) :
    (stageN ζ m).FW 0 (stageN ζ m).UL (endId ζ (m + 1) false) ∧
      (stageN ζ m).FW 0 (stageN ζ m).LR (endId ζ (m + 1) false) := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hI := inv_stageN ζ m
  have hG := KState.good_stageN ζ m
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hG.geo.ex
  rw [hUR] at h2
  rw [hLL] at h3
  have e1 := KState.FW_nil_iff.mp h2
  have e2 := KState.FW_nil_iff.mp h3
  subst e1 e2
  obtain ⟨a, l, hUL⟩ := List.exists_cons_of_ne_nil hI.wf.ne
  have ha0 : a0 = 0 := by
    have hh := KState.FW_cons_iff.mp (hUL ▸ h1)
    have := (hI.L0 0 a (by simp [hUL])).mpr ⟨rfl, hLL⟩
    omega
  subst ha0
  have hne : (stageN ζ m).UL ≠ [] := hI.wf.ne
  have hlast := fw_last_head h1 hne
  have hact : (stageN ζ m).active = (stageN ζ m).UL.getLast hne := by
    unfold KState.active
    rw [List.getLast?_eq_getLast_of_ne_nil hne]; rfl
  have ht : t1 = endId ζ (m + 1) false := by
    by_contra hne'
    have hlt : t1 < (stageN ζ m).nv := by
      rw [← hlast]
      exact (hI.wf.edge_lt (hI.wf.lt _ (by simp [List.getLast_mem hne]))).2
    obtain ⟨e, he, hte⟩ := hout t1 hlt hne'
    have := hI.snk_pres e he (hpres e he).1
    apply this
    rw [hte]
    simp only [KState.urV, hUR, List.map_nil, List.mem_singleton]
    rw [hact]; exact hlast.symm
  subst ht
  exact ⟨h1, h4⟩

/-- A forward chain of present edges is a directed path of the quadrant map, whose vertices are the
start and the heads of the edges. -/
theorem fw_path {ζ : ℕ → Step} {m : ℕ} {a b : ℕ} {l : List ℕ} (h : (stageN ζ m).FW a l b)
    (hl : ∀ e ∈ l, e < (stageN ζ m).E.length ∧ ((stageN ζ m).edge e).missing = false) :
    ∃ p : Quiver.Path (hpOf ζ a) (hpOf ζ b),
      ∀ v, v ∈ p.vertices → v = a ∨ ∃ e ∈ l, ((stageN ζ m).edge e).head = v := by
  induction l generalizing a with
  | nil =>
    have := KState.FW_nil_iff.mp h
    subst this
    exact ⟨Quiver.Path.nil, fun v hv => by simp at hv; exact Or.inl hv⟩
  | cons e l ih =>
    obtain ⟨ht, h'⟩ := KState.FW_cons_iff.mp h
    have he := hl e (by simp)
    obtain ⟨p, hp⟩ := ih h' (fun x hx => hl x (by simp [hx]))
    have arr : hpOf ζ a ⟶ hpOf ζ ((stageN ζ m).edge e).head :=
      ⟨e, (isActiveEdge_iff ζ e).mpr ⟨m, he.1, he.2⟩, by rw [edgeEnd_tail_eq ζ he.1, ht]; rfl,
        edgeEnd_head_eq ζ he.1⟩
    refine ⟨(Quiver.Path.nil.cons arr).comp p, fun v hv => ?_⟩
    rw [Quiver.Path.vertices_comp] at hv
    have h1 : (Quiver.Path.nil.cons arr : Quiver.Path (hpOf ζ a) _).vertices =
      [a, ((stageN ζ m).edge e).head] := rfl
    rw [h1] at hv
    have hv' : v ∈ ([a] : List (HalfPlane ζ)) ++ p.vertices := hv
    rw [List.mem_append] at hv'
    revert hv'
    intro hv
    rcases hv with hv | hv
    · exact Or.inl (List.mem_singleton.mp hv)
    · rcases hp v hv with hv | ⟨e', he', hv⟩
      · exact Or.inr ⟨e, by simp, hv.symm⟩
      · exact Or.inr ⟨e', by simp [he'], hv⟩

/-- At a cut time `m + 1`, an earlier cut vertex `λ̂_j^-` (`1 ≤ j ≤ m`) is a vertex of the stage, differs from
the source and the sink, and is the head of an edge of each of the chains `UL` and `LR`. -/
theorem earlier_cut_on_chains {ζ : ℕ → Step} (hg : BeadGood ζ) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hAj : ζ ∈ quadA j) (hBj : ζ ∈ quadB j) :
    endId ζ j false ≠ 0 ∧ endId ζ j false ≠ endId ζ (m + 1) false ∧
      endId ζ j false < (stageN ζ m).nv ∧
      (∃ e ∈ (stageN ζ m).UL, ((stageN ζ m).edge e).head = endId ζ j false) ∧
      (∃ e ∈ (stageN ζ m).LR, ((stageN ζ m).edge e).head = endId ζ j false) := by
  obtain ⟨hL, hinf⟩ := hg
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  set c := endId ζ (j' + 1) false with hc
  set ĉ := endId ζ (m + 1) false with hĉ
  have hI := inv_stageN ζ m
  have hIj := inv_stageN ζ j'
  obtain ⟨-, -, -, hcj, -⟩ := lemma_3_8_second hL hAj
  have hcm : c < (stageN ζ m).nv := lt_of_lt_of_le hcj (nv_stageN_mono ζ (by omega))
  have hdist := ((lemma_3_8_iff hL hinf (j' + 1)).mpr ⟨hAj, hBj⟩).2
  have hdist' := ((lemma_3_8_iff hL hinf (m + 1)).mpr ⟨hA, hB⟩).2
  have hc0 : c ≠ 0 := by
    have := hdist 0 (by omega)
    rw [endId_zero_false] at this
    exact fun h => this h.symm
  have hcĉ : c ≠ ĉ := hdist' (j' + 1) (by omega)
  have hĉge : (stageN ζ j').nv ≤ ĉ := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, ⟨q⟩⟩ := (bead_vertex_iff hL hAj hBj ĉ).mp hlt
    obtain ⟨-, ⟨r⟩⟩ := (bead_vertex_iff hL hA hB c).mp hcm
    have hcl := path_length_zero_of_closed (q.comp r)
    rw [Quiver.Path.length_comp] at hcl
    have hq : q.length = 0 := by omega
    exact hcĉ (Quiver.Path.eq_of_length_zero q hq).symm
  obtain ⟨hULc, hLRc⟩ := stage_boundary_chains hL hA
  have hpres : ∀ e ∈ (stageN ζ m).UL, e < (stageN ζ m).E.length ∧
      ((stageN ζ m).edge e).missing = false := fun e he =>
    ⟨hI.wf.lt e (by simp [he]), hI.wf.ul e he⟩
  have hpres' : ∀ e ∈ (stageN ζ m).LR, e < (stageN ζ m).E.length ∧
      ((stageN ζ m).edge e).missing = false := fun e he =>
    ⟨hI.wf.lt e (by simp [he]), hI.wf.lr e he⟩
  have hx : hpNat (hpOf ζ 0) < (stageN ζ j').nv := by
    have := hIj.nv2; simp only [hpNat, hpOf]; omega
  have hy : (stageN ζ j').nv ≤ hpNat (hpOf ζ ĉ) := hĉge
  refine ⟨hc0, hcĉ, hcm, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := fw_path hULc hpres
    have hmem := cut_property hL hAj hBj hx hy p
    rcases hp c hmem with h | h
    · exact absurd h hc0
    · exact h
  · obtain ⟨p, hp⟩ := fw_path hLRc hpres'
    have hmem := cut_property hL hAj hBj hx hy p
    rcases hp c hmem with h | h
    · exact absurd h hc0
    · exact h

end BipolarBusemann.Internal.Quadrant

end
