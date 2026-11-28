module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Quad
public import BipolarBusemann.Internal.Section4.Thm17Bridge
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge

/-!
# `thm_1_7_iv`: the single-edge bead (packet B10b, S17.5 (1))

If the first step of the quadrant walk is `east` and `B_1` holds (the first bead is the single edge `λ̂_0`), then in the
quiver of the quadrant map the cut vertex is `1`, `XDP(0, 1) = 1` and `XDP(1, 1) = 0` (every directed path `0 → 1` is the
edge `λ̂_0`: no path leaves the cut vertex and returns).  The event has probability `ν(east) = c > 0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory Quiver

/-- The single-edge bead: the stage `m_{0,0}` and the cut vertex `1`. -/
structure T17One (ζ : ℕ → Step) : Prop where
  hL : ∀ j, 0 ≤ (ZwalkN ζ j).1
  hA : ζ ∈ quadA 1
  hB : ζ ∈ quadB 1

theorem T17One.hz {ζ : ℕ → Step} (h : T17One ζ) : ζ 0 = Step.east := (lemma_3_8_second h.hL h.hA).1
theorem T17One.hUR {ζ : ℕ → Step} (h : T17One ζ) : (stageN ζ 0).UR = [] := (lemma_3_8_second h.hL h.hA).2.1

theorem T17One.zid {ζ : ℕ → Step} (h : T17One ζ) : endId ζ 1 false = 1 := by
  have := endId_succ_east_nil (ζ := ζ) (m := 0) h.hUR h.hz
  rw [this]
  simp [stageN, KState.init, KState.edge, KState.active]

theorem T17One.nv {ζ : ℕ → Step} : (stageN ζ 0).nv = 2 := rfl

theorem T17One.pathP {ζ : ℕ → Step} (h : T17One ζ) : ∀ (c : HalfPlane ζ) (p : Quiver.Path (hpOf ζ 0) c),
    (hpNat c = 0 ∧ p.length = 0) ∨ (hpNat c = 1 ∧ p.length = 1) ∨ (1 < hpNat c ∧ hpOf ζ 1 ∈ p.vertices) := by
  intro c p
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons c' c p' e ih =>
    obtain ⟨hact, hu, hw⟩ := e.2
    have hc0 : hpNat c ≠ 0 := by
      intro h0
      exact source_no_in ζ hact ((hw : edgeEnd ζ e.1 true = some (hpNat c)).trans (congrArg some h0))
    have hmem : ∀ x : HalfPlane ζ, x ∈ p'.vertices → x ∈ (p'.cons e).vertices := by
      intro x hx
      rw [Quiver.Path.mem_vertices_cons]
      exact Or.inl hx
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hz⟩
    · -- `c' = 0`
      right; left
      obtain ⟨hem, htl, hhd⟩ := t17_old_edge (u := hpNat c') h.hL h.hUR h.hz h.hB hact hu
        (by rw [T17One.nv]; omega) (by rw [h.zid]; omega)
      have hE : (stageN ζ 0).E.length = 1 := rfl
      have he0 : e.1 = 0 := by omega
      have hhead : ((stageN ζ 0).edge e.1).head = 1 := by
        rw [he0]; rfl
      have h4 : some (hpNat c) = some ((stageN ζ 0).edge e.1).head :=
        (hw : edgeEnd ζ e.1 true = some (hpNat c)).symm.trans hhd
      have h5 := Option.some.inj h4
      refine ⟨by omega, ?_⟩
      simp only [Quiver.Path.length_cons]
      omega
    · -- `c' = 1`
      right; right
      by_cases hc : 1 < hpNat c
      · refine ⟨hc, hmem _ ?_⟩
        have : hpOf ζ 1 = c' := h1.symm
        rw [this]
        exact Quiver.Path.end_mem_vertices p'
      · exfalso
        have hc1 : hpNat c = 1 := by omega
        have hc1' : c = hpOf ζ 1 := hc1
        subst hc1'
        exact t17_no_cycle (x := c') (y := hpOf ζ 1) h1 Quiver.Path.nil e Quiver.Path.nil
    · right; right
      by_cases hc : 1 < hpNat c
      · exact ⟨hc, hmem _ hz⟩
      · exfalso
        have hc1 : hpNat c = 1 := by omega
        have hc1' : c = hpOf ζ 1 := hc1
        subst hc1'
        obtain ⟨p1, p2, -⟩ := p'.exists_eq_comp_of_mem_vertices hz
        exact t17_no_cycle (x := hpOf ζ 1) (y := hpOf ζ 1) rfl p2 e Quiver.Path.nil

theorem T17One.dist_zero {ζ : ℕ → Step} (h : T17One ζ) (X : XDPKind) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ 0) (hpOf ζ 1) = (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have e0 : hpOf ζ 0 ⟶ hpOf ζ 1 :=
    ⟨lamId ζ 0, ⟨0, rfl⟩, by
      rw [edgeEnd_lamId, endId_zero_false]; rfl, by
      rw [edgeEnd_lamId, t17_endId_zero_true]; rfl⟩
  refine t17_dist_of_all_len X e0.toPath rfl fun p => ?_
  rcases h.pathP _ p with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · exact absurd h1 (by simp [hpOf])
  · exact h2
  · exact absurd h1 (lt_irrefl _)

theorem T17One.dist_one {ζ : ℕ → Step} (X : XDPKind) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ 1) (hpOf ζ 1) = (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  t17_dist_of_all_len X Quiver.Path.nil rfl fun p => path_length_zero_of_closed p

/-- The cylinder of the word `[east]`. -/
def t17Cyl1 : Set (ℕ → Step) := {ζ | ∀ i (h : i < ([Step.east] : List Step).length), ζ i = ([Step.east] : List Step)[i]}

theorem t17_one_of_cyl {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl1) (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hB : ζ ∈ quadB 1) : T17One ζ := by
  have hz : ζ 0 = Step.east := by simpa using hζ 0 (by simp)
  refine ⟨hL, ?_, hB⟩
  intro j hj
  have : j = 0 := by omega
  subst this
  simp [ZwalkN, hz, Step.vec]

theorem t17_prob_one_pos (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    0 < μ (t17Cyl1 ∩ quadB 1) := by
  have hok : ∀ j ≤ ([Step.east] : List Step).length, 0 ≤ (partSum [Step.east] j).1 := by
    intro j hj
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> simp [partSum, Step.vec]
  have h := quadrantLaw_cyl_inter_quadB' W hμ [Step.east] hok (n := 1) rfl
  change μ (t17Cyl1 ∩ quadB 1) = _ at h
  rw [h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [nu_east_eq]
  exact BipolarBusemann.Internal.Walk.c_pos W

end BipolarBusemann.Internal.Section4

end
