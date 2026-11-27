module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureBead

/-!
# Lemma 3.8, second statement: the bead as the set of vertices between the cut vertices (packet G1)

For `n = m + 1` with `A_n ∩ B_n`, the vertices of `M̂_{0,n-1}` (the ids `< (stageN ζ m).nv`) are exactly
the vertices lying on a directed path of the quadrant map from the source `λ̂_0^- = 0` to `λ̂_n^-`:
`v < N ↔ Reachable 0 v ∧ Reachable v λ̂_n^-` (in the quiver `HalfPlane ζ`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem PR_mono (ζ : ℕ → Step) {k k' : ℕ} (h : k ≤ k') {a b : ℕ}
    (hpr : KState.PR (stageN ζ k) a b) : KState.PR (stageN ζ k') a b := by
  obtain ⟨e, he, hm, ht, hh⟩ := hpr
  obtain ⟨h1, h2⟩ := KState.stageN_edge_ends ζ h he
  exact ⟨e, lt_of_lt_of_le he (KState.stageN_E_mono ζ h), KState.stageN_present ζ h he hm,
    h1.trans ht, h2.trans hh⟩

theorem rtg_PR_mono (ζ : ℕ → Step) {k k' : ℕ} (h : k ≤ k') {a b : ℕ}
    (hr : Relation.ReflTransGen (KState.PR (stageN ζ k)) a b) :
    Relation.ReflTransGen (KState.PR (stageN ζ k')) a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail (PR_mono ζ h h')

/-- A directed path in the quadrant map is a chain of present edges at some stage. -/
theorem path_stage {ζ : ℕ → Step} {a b : HalfPlane ζ} (r : Quiver.Path a b) :
    ∃ k, Relation.ReflTransGen (KState.PR (stageN ζ k)) a b ∧
      (0 < r.length → Relation.TransGen (KState.PR (stageN ζ k)) a b) := by
  induction r with
  | nil => exact ⟨0, Relation.ReflTransGen.refl, fun h => absurd h (by simp)⟩
  | @cons b' y' r' a' ih =>
    obtain ⟨k, hk, -⟩ := ih
    obtain ⟨k', he, hm⟩ := (isActiveEdge_iff ζ a'.1).mp a'.2.1
    have hpr : KState.PR (stageN ζ k') b' y' :=
      ⟨a'.1, he, hm, (Option.some.inj ((edgeEnd_tail_eq ζ he).symm.trans a'.2.2.1)),
        (Option.some.inj ((edgeEnd_head_eq ζ he).symm.trans a'.2.2.2))⟩
    have hk2 : Relation.ReflTransGen (KState.PR (stageN ζ (max k k'))) a b' :=
      rtg_PR_mono ζ (le_max_left k k') hk
    refine ⟨max k k', hk2.tail (PR_mono ζ (le_max_right _ _) hpr), fun _ => ?_⟩
    exact Relation.TransGen.tail' hk2 (PR_mono ζ (le_max_right _ _) hpr)

/-- The quadrant map is acyclic: a closed directed path is empty. -/
theorem path_length_zero_of_closed {ζ : ℕ → Step} {a : HalfPlane ζ} (r : Quiver.Path a a) :
    r.length = 0 := by
  by_contra hne
  obtain ⟨k, -, h⟩ := path_stage r
  exact (KState.good_stageN ζ k).acyc _ (h (Nat.pos_of_ne_zero hne))

/-- **Lemma 3.8, second statement**: the vertices of `M̂_{0,n-1}` are exactly the vertices on a directed
path of the quadrant map from the source `0` to `λ̂_n^-`. -/
theorem bead_vertex_iff {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) (v : ℕ) :
    v < (stageN ζ m).nv ↔ (Quiver.Reachable (hpOf ζ 0) (hpOf ζ v) ∧
      Quiver.Reachable (hpOf ζ v) (hpOf ζ (endId ζ (m + 1) false))) := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hS := inv_stageN ζ m
  have hw := hS.wf
  have hac := (KState.good_stageN ζ m).acyc
  set N := (stageN ζ m).nv with hN
  set c := endId ζ (m + 1) false with hc
  have hN0 : 0 < N := by have := hS.nv2; omega
  -- arrows of the stage
  have arrow : ∀ e (he : e < (stageN ζ m).E.length),
      ((stageN ζ m).edge e).tail < N ∧ ((stageN ζ m).edge e).head < N ∧
      Nonempty (hpOf ζ ((stageN ζ m).edge e).tail ⟶ hpOf ζ ((stageN ζ m).edge e).head) := by
    intro e he
    have := hw.edge_lt he
    exact ⟨this.1, this.2, ⟨⟨e, (hpres e he).2, edgeEnd_tail_eq ζ he, edgeEnd_head_eq ζ he⟩⟩⟩
  constructor
  · intro hv
    have hlt : ∀ u : Fin N, Quiver.Reachable (hpOf ζ 0) (hpOf ζ u) ∧
        Quiver.Reachable (hpOf ζ u) (hpOf ζ c) := by
      let r : Fin N → Fin N → Prop := fun a b => Relation.TransGen (KState.PR (stageN ζ m)) a b
      have hirr : ∀ a, ¬ r a a := fun a h => hac a h
      have _ : IsTrans (Fin N) r := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
      have _ : Std.Irrefl r := ⟨hirr⟩
      have _ : IsTrans (Fin N) (fun a b => r b a) := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      have _ : Std.Irrefl (fun a b => r b a) := ⟨hirr⟩
      have wf1 : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
      have wf2 : WellFounded (fun a b => r b a) := Finite.wellFounded_of_trans_of_irrefl _
      have h1 : ∀ u : Fin N, Quiver.Reachable (hpOf ζ 0) (hpOf ζ u) := by
        intro u
        induction u using wf1.induction with
        | _ u ih =>
          by_cases hu0 : (u : ℕ) = 0
          · rw [hu0]
          · obtain ⟨e, he, hhe⟩ := hin u u.2 hu0
            obtain ⟨ht, hh, ⟨a⟩⟩ := arrow e he
            have hr : r ⟨_, ht⟩ u := by
              refine Relation.TransGen.single ⟨e, he, (hpres e he).1, rfl, hhe⟩
            obtain ⟨p⟩ := ih _ hr
            rw [hhe] at a
            exact ⟨p.cons a⟩
      have h2 : ∀ u : Fin N, Quiver.Reachable (hpOf ζ u) (hpOf ζ c) := by
        intro u
        induction u using wf2.induction with
        | _ u ih =>
          by_cases huc : (u : ℕ) = c
          · rw [huc]
          · obtain ⟨e, he, hte⟩ := hout u u.2 huc
            obtain ⟨ht, hh, ⟨a⟩⟩ := arrow e he
            have hr : r u ⟨_, hh⟩ := by
              refine Relation.TransGen.single ⟨e, he, (hpres e he).1, hte, rfl⟩
            obtain ⟨p⟩ := ih _ hr
            rw [hte] at a
            exact ⟨(Quiver.Path.nil.cons a).comp p⟩
      exact fun u => ⟨h1 u, h2 u⟩
    exact hlt ⟨v, hv⟩
  · rintro ⟨⟨r1⟩, ⟨r2⟩⟩
    by_contra hv
    have hvN : N ≤ v := by omega
    rcases path_visits_cut hL hUR hz hB (x := hpOf ζ 0) (by simpa using hN0) r1 with h | h
    · exact hv h
    · obtain ⟨p, q, -⟩ := r1.exists_eq_comp_of_mem_vertices h
      have hcl := path_length_zero_of_closed (q.comp r2)
      rw [Quiver.Path.length_comp] at hcl
      have hq : q.length = 0 := by omega
      have := Quiver.Path.eq_of_length_zero q hq
      have h2 : c = v := this
      omega

/-- **Lemma 3.8, second statement** (almost surely, all `n = m + 1` with `A_n ∩ B_n`). -/
theorem ae_bead_vertex_iff (W : Weights) {μ : MeasureTheory.Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ, ζ ∈ quadA (m + 1) → ζ ∈ quadB (m + 1) → ∀ v : ℕ,
      (v < (stageN ζ m).nv ↔ (Quiver.Reachable (hpOf ζ 0) (hpOf ζ v) ∧
        Quiver.Reachable (hpOf ζ v) (hpOf ζ (endId ζ (m + 1) false)))) := by
  filter_upwards [ae_L_nonneg W hμ] with ζ hL m hA hB v
  exact bead_vertex_iff hL hA hB v

end BipolarBusemann.Internal.Quadrant

end
