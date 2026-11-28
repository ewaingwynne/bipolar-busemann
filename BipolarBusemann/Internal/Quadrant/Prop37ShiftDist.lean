/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37ShiftStage
public import BipolarBusemann.Internal.Quadrant.InfGeodDict

/-!
# Prop 3.7, shift-bead lemma, step 2: the quadrant map after a cut is the quadrant map of the shifted walk

Let `n = m + 1` be a cut time of a good quadrant walk `ζ` and `ψ = θ_n ζ = shiftN n ζ`.  With
`a = |E_m|`, `nv0 = nv_m`, `c = λ̂_n^-` and the vertex map `φ = shV nv0 c` (`0 ↦ c`, `v ↦ nv0 + v - 1`),
the active edges of `ψ` are the active edges of `ζ` with id `≥ a` shifted by `a`
(`isActiveEdge_shift_iff`), with endpoints transported by `φ` (`edgeEnd_shift`), and `λ̂_{n+j}^- = φ(λ̂_j^-(ψ))`
(`endId_shift`).  Directed paths of `ψ` from the source map to directed paths of `ζ` from `c` of the same
length (`pathLift`), and conversely (`pathDown`, using the cut property and acyclicity).  Hence
(`dist_endId_shift`) `XDP_{M̂(ζ)}(λ̂_n^-, λ̂_{n+j}^-) = XDP_{M̂(ψ)}(λ̂_0^-, λ̂_j^-)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.KState BipolarBusemann.Infrastructure.Walk

section Shift

variable {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
  (hB : ζ ∈ quadB (m + 1))

/-- The vertex map of the shifted copy. -/
abbrev shiftPhi (ζ : ℕ → Step) (m : ℕ) : ℕ → ℕ := shV (stageN ζ m).nv (endId ζ (m + 1) false)

theorem shiftPhi_zero : shiftPhi ζ m 0 = endId ζ (m + 1) false := by simp [shiftPhi, shV]

theorem shiftPhi_pos {v : ℕ} (hv : v ≠ 0) : shiftPhi ζ m v = (stageN ζ m).nv + v - 1 := by
  simp [shiftPhi, shV, hv]

include hL hA in
theorem c_lt_nv : endId ζ (m + 1) false < (stageN ζ m).nv := (lemma_3_8_second hL hA).2.2.2.1

include hL hA in
theorem shiftPhi_inj {u v : ℕ} (h : shiftPhi ζ m u = shiftPhi ζ m v) : u = v := by
  have hc := c_lt_nv hL hA
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · rw [hu, hv]
  · rw [hu, shiftPhi_zero, shiftPhi_pos hv] at h; omega
  · rw [hv, shiftPhi_zero, shiftPhi_pos hu] at h; omega
  · rw [shiftPhi_pos hu, shiftPhi_pos hv] at h; omega

include hL hA hB in
theorem lamId_shift (j : ℕ) : lamId ζ (m + 1 + j) = (stageN ζ m).E.length + lamId (shiftN (m + 1) ζ) j := by
  have h := shiftRel_stageN hL hA hB j
  exact h.active (inv_stageN _ j).wf.ne

include hL hA hB in
theorem endId_shift (j : ℕ) (σ : Bool) :
    endId ζ (m + 1 + j) σ = shiftPhi ζ m (endId (shiftN (m + 1) ζ) j σ) := by
  have h := shiftRel_stageN hL hA hB j
  have hl : (stageN (shiftN (m + 1) ζ) j).active < (stageN (shiftN (m + 1) ζ) j).E.length :=
    (inv_stageN _ j).wf.lt _ (by simp [(inv_stageN _ j).wf.active_mem])
  unfold endId
  simp only
  rw [h.active (inv_stageN _ j).wf.ne, h.edge hl]
  cases σ <;> rfl

include hL hA hB in
theorem edgeEnd_shift_of_lt {j e : ℕ} (he : e < (stageN (shiftN (m + 1) ζ) j).E.length) (σ : Bool) :
    edgeEnd ζ ((stageN ζ m).E.length + e) σ = (edgeEnd (shiftN (m + 1) ζ) e σ).map (shiftPhi ζ m) := by
  have h := shiftRel_stageN hL hA hB j
  have he' : (stageN ζ m).E.length + e < (stageN ζ (m + 1 + j)).E.length := by rw [h.length]; omega
  rw [edgeEnd_eq ζ he' σ, edgeEnd_eq _ he σ, h.edge he]
  cases σ <;> rfl

include hL hA hB in
/-- Active edges of the shifted walk are active edges of `ζ` shifted by `a`. -/
theorem isActiveEdge_shift {e : ℕ} (he : IsActiveEdge (shiftN (m + 1) ζ) e) :
    IsActiveEdge ζ ((stageN ζ m).E.length + e) := by
  obtain ⟨j, rfl⟩ := he
  exact ⟨m + 1 + j, lamId_shift hL hA hB j⟩

include hL hA hB in
theorem exists_shift_of_ge {e' : ℕ} (he : IsActiveEdge ζ e') (hge : (stageN ζ m).E.length ≤ e') :
    ∃ e, e' = (stageN ζ m).E.length + e ∧ IsActiveEdge (shiftN (m + 1) ζ) e := by
  obtain ⟨i, rfl⟩ := he
  by_cases hi : i ≤ m
  · exfalso
    have h1 := KState.lamId_lt ζ i
    have h2 := KState.stageN_E_mono ζ hi
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = m + 1 + j := ⟨i - (m + 1), by omega⟩
    exact ⟨lamId (shiftN (m + 1) ζ) j, lamId_shift hL hA hB j, ⟨j, rfl⟩⟩

include hL hA hB in
/-- The ends of an active edge of the shifted walk. -/
theorem edgeEnd_shift {e : ℕ} (he : IsActiveEdge (shiftN (m + 1) ζ) e) (σ : Bool) :
    ∃ u, edgeEnd (shiftN (m + 1) ζ) e σ = some u ∧ edgeEnd ζ ((stageN ζ m).E.length + e) σ = some (shiftPhi ζ m u) := by
  obtain ⟨j, rfl⟩ := he
  have hlt := KState.lamId_lt (shiftN (m + 1) ζ) j
  rw [edgeEnd_shift_of_lt hL hA hB hlt σ]
  rw [edgeEnd_eq _ hlt σ]
  exact ⟨_, rfl, rfl⟩

include hL hA hB in
/-- Directed paths of the shifted walk map to directed paths of `ζ`, of the same length. -/
theorem pathLift {a b : HalfPlane (shiftN (m + 1) ζ)} (r : Quiver.Path a b) :
    ∃ r' : Quiver.Path (hpOf ζ (shiftPhi ζ m (hpNat a))) (hpOf ζ (shiftPhi ζ m (hpNat b))),
      r'.length = r.length := by
  induction r with
  | nil => exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b' c' r a ih =>
    obtain ⟨r', hr'⟩ := ih
    obtain ⟨he, h1, h2⟩ := a.2
    obtain ⟨u, hu, hu'⟩ := edgeEnd_shift hL hA hB he false
    obtain ⟨v, hv, hv'⟩ := edgeEnd_shift hL hA hB he true
    have hu1 : hpNat b' = u := Option.some.inj (h1.symm.trans hu)
    have hv1 : hpNat c' = v := Option.some.inj (h2.symm.trans hv)
    have hact := isActiveEdge_shift hL hA hB he
    subst hu1 hv1
    exact ⟨r'.cons ⟨(stageN ζ m).E.length + a.1, hact, hu', hv'⟩, by simp [hr']⟩

include hL hA hB in
/-- Directed paths of `ζ` between vertices of the copy come from directed paths of the shifted walk. -/
theorem pathDown {x y : HalfPlane ζ} (r : Quiver.Path x y)
    (hv : ∀ w ∈ r.vertices, ∃ u, shiftPhi ζ m u = w) :
    ∀ u v : ℕ, shiftPhi ζ m u = hpNat x → shiftPhi ζ m v = hpNat y →
      ∃ r' : Quiver.Path (hpOf (shiftN (m + 1) ζ) u) (hpOf (shiftN (m + 1) ζ) v),
        r'.length = r.length := by
  induction r with
  | nil =>
    intro u v hu hv'
    have : u = v := shiftPhi_inj hL hA (hu.trans hv'.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b y r a ih =>
    intro u v hu hv'
    have hvr : ∀ w ∈ r.vertices, ∃ u, shiftPhi ζ m u = w := fun w hw =>
      hv w (by rw [Quiver.Path.mem_vertices_cons]; exact Or.inl hw)
    obtain ⟨ub, hub⟩ := hv _ (by
      rw [Quiver.Path.mem_vertices_cons]; exact Or.inl (Quiver.Path.end_mem_vertices r))
    obtain ⟨r', hr'⟩ := ih hvr u ub hu hub
    obtain ⟨he, h1, h2⟩ := a.2
    have hge : (stageN ζ m).E.length ≤ a.1 := by
      by_contra hlt
      rw [not_le] at hlt
      have hw := (inv_stageN ζ m).wf.edge_lt hlt
      have t1 : ((stageN ζ m).edge a.1).tail = hpNat b :=
        Option.some.inj ((edgeEnd_tail_eq ζ hlt).symm.trans h1)
      have t2 : ((stageN ζ m).edge a.1).head = hpNat y :=
        Option.some.inj ((edgeEnd_head_eq ζ hlt).symm.trans h2)
      have hbc : hpNat b < (stageN ζ m).nv := by rw [← t1]; exact hw.1
      have hyc : hpNat y < (stageN ζ m).nv := by rw [← t2]; exact hw.2
      have hub0 : ub = 0 := by
        by_contra hne
        have := shiftPhi_pos (ζ := ζ) (m := m) hne
        have hh : hpNat b = shiftPhi ζ m ub := hub.symm
        omega
      have hv0 : v = 0 := by
        by_contra hne
        have := shiftPhi_pos (ζ := ζ) (m := m) hne
        have hh : hpNat y = shiftPhi ζ m v := hv'.symm
        omega
      have hby : hpNat b = hpNat y := by
        rw [← hub, ← hv', hub0, hv0]
      have hby' : b = y := hby
      subst hby'
      have := path_length_zero_of_closed (a.toPath)
      simp at this
    obtain ⟨e0, he0, hact0⟩ := exists_shift_of_ge hL hA hB he hge
    obtain ⟨u1, hu1, hu1'⟩ := edgeEnd_shift hL hA hB hact0 false
    obtain ⟨v1, hv1, hv1'⟩ := edgeEnd_shift hL hA hB hact0 true
    rw [← he0] at hu1' hv1'
    have e1 : u1 = ub := shiftPhi_inj hL hA
      ((Option.some.inj (hu1'.symm.trans h1) : shiftPhi ζ m u1 = b).trans hub.symm)
    have e2 : v1 = v := shiftPhi_inj hL hA
      ((Option.some.inj (hv1'.symm.trans h2) : shiftPhi ζ m v1 = y).trans hv'.symm)
    subst e1 e2
    exact ⟨r'.cons ⟨e0, hact0, hu1, hv1⟩, by simp [hr']⟩

include hL hA hB in
/-- `pathLift`, with the endpoints given up to equality. -/
theorem pathLift' {a b : HalfPlane (shiftN (m + 1) ζ)} (r : Quiver.Path a b) {x y : HalfPlane ζ}
    (hx : hpNat x = shiftPhi ζ m (hpNat a)) (hy : hpNat y = shiftPhi ζ m (hpNat b)) :
    ∃ r' : Quiver.Path x y, r'.length = r.length := by
  have hx' : x = hpOf ζ (shiftPhi ζ m (hpNat a)) := hx
  have hy' : y = hpOf ζ (shiftPhi ζ m (hpNat b)) := hy
  subst hx' hy'
  exact pathLift hL hA hB r

include hL hA hB in
/-- The vertices of a directed path from `c` to a vertex of the copy are in the copy. -/
theorem vertices_img {x y : HalfPlane ζ} (r : Quiver.Path x y) (hx : hpNat x = endId ζ (m + 1) false)
    {v : ℕ} (hy : hpNat y = shiftPhi ζ m v) : ∀ w ∈ r.vertices, ∃ u, shiftPhi ζ m u = hpNat w := by
  intro w hw
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  by_cases hwc : hpNat w < (stageN ζ m).nv
  · refine ⟨0, ?_⟩
    rw [shiftPhi_zero]
    have hx' : x = hpOf ζ (endId ζ (m + 1) false) := hx
    subst hx'
    obtain ⟨r1, r2, rfl⟩ := r.exists_eq_comp_of_mem_vertices hw
    by_cases hv0 : v = 0
    · have hy' : y = hpOf ζ (endId ζ (m + 1) false) := by
        have h0 : hpNat y = endId ζ (m + 1) false := by rw [hy, hv0, shiftPhi_zero]
        exact h0
      subst hy'
      have := path_length_zero_of_closed (r1.comp r2)
      rw [Quiver.Path.length_comp] at this
      exact (Quiver.Path.eq_of_length_zero r1 (by omega)).symm ▸ rfl
    · have hyge : (stageN ζ m).nv ≤ hpNat y := by
        have := shiftPhi_pos (ζ := ζ) (m := m) hv0
        have hh : hpNat y = shiftPhi ζ m v := hy
        have := (inv_stageN ζ m).nv2
        omega
      rcases path_visits_cut hL hUR hz hB hwc r2 with h | h
      · omega
      · obtain ⟨r21, r22, rfl⟩ := r2.exists_eq_comp_of_mem_vertices h
        have := path_length_zero_of_closed (r1.comp r21)
        rw [Quiver.Path.length_comp] at this
        exact (Quiver.Path.eq_of_length_zero r1 (by omega)).symm ▸ rfl
  · refine ⟨hpNat w - (stageN ζ m).nv + 1, ?_⟩
    rw [shiftPhi_pos (by omega)]
    omega

include hL hA hB in
/-- **Shift-bead lemma, distances.**  The XDP distance in the quadrant map of `ζ` from the cut vertex `c`
to the image of a vertex `v` of the copy is the XDP distance in the quadrant map of the shifted walk from
its source to `v`. -/
theorem dist_shiftPhi (X : XDPKind) (v : ℕ) :
    X.dist (hpOf ζ (endId ζ (m + 1) false)) (hpOf ζ (shiftPhi ζ m v)) =
      X.dist (hpOf (shiftN (m + 1) ζ) 0) (hpOf (shiftN (m + 1) ζ) v) := by
  refine dist_eq_of_lengths X (fun p => ?_) (fun q => ?_)
  · obtain ⟨q, hq⟩ := pathDown hL hA hB p (vertices_img hL hA hB p rfl rfl) 0 v
      (by rw [shiftPhi_zero]) rfl
    exact ⟨q, hq⟩
  · obtain ⟨p, hp⟩ := pathLift' hL hA hB q (x := hpOf ζ (endId ζ (m + 1) false))
      (y := hpOf ζ (shiftPhi ζ m v)) (by rw [shiftPhi_zero]) rfl
    exact ⟨p, hp⟩

include hL hA hB in
/-- **Shift-bead lemma, cut vertices.**  `XDP(λ̂_n^-, λ̂_{n+j}^-)` in the quadrant map of `ζ` equals
`XDP(λ̂_0^-, λ̂_j^-)` in the quadrant map of `θ_n ζ`. -/
theorem dist_endId_shift (X : XDPKind) (j : ℕ) :
    X.dist (hpOf ζ (endId ζ (m + 1) false)) (hpOf ζ (endId ζ (m + 1 + j) false)) =
      X.dist (hpOf (shiftN (m + 1) ζ) (endId (shiftN (m + 1) ζ) 0 false))
        (hpOf (shiftN (m + 1) ζ) (endId (shiftN (m + 1) ζ) j false)) := by
  rw [endId_shift hL hA hB j false, endId_zero_false, dist_shiftPhi hL hA hB X]

end Shift

end BipolarBusemann.Internal.Quadrant

end
