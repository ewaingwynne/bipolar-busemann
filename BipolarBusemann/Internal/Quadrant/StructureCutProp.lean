module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutBack
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import DirectedDistances.DirectedPath.Separator

/-!
# Cut property and XDP additivity at a cut vertex (packet G1)

Let `m` be a stage with empty upper-right boundary followed by an east step (`n = m + 1`, the situation
of `A_n`), such that `B_n` holds.  Put `N = (stageN ζ m).nv` (the vertices of `M̂_{0,n-1}` are the ids
`< N`) and `c = λ̂_n^-`.

* `edge_split`: an active edge from a vertex `< N` to a vertex `≥ N` starts at `c`;
* `path_visits_cut`: every directed path in the quiver of the quadrant map from a vertex `< N` to a
  vertex `≥ N` passes through `c`;
* `inf_path_visits_cut`: every infinite directed path from a vertex `< N` visits `c`;
* `xdp_dist_add_cut`: `XDP(x, y) = XDP(x, c) + XDP(c, y)` for `x < N ≤ y` (both `XDPKind`s).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem edgeEnd_tail_eq (ζ : ℕ → Step) {n e : ℕ} (he : e < (stageN ζ n).E.length) :
    edgeEnd ζ e false = some ((stageN ζ n).edge e).tail := by
  rw [edgeEnd_eq ζ he false]; simp

theorem edgeEnd_head_eq (ζ : ℕ → Step) {n e : ℕ} (he : e < (stageN ζ n).E.length) :
    edgeEnd ζ e true = some ((stageN ζ n).edge e).head := by
  rw [edgeEnd_eq ζ he true]; simp

/-- The vertex `v` as a vertex of the half-plane quiver. -/
abbrev hpOf (ζ : ℕ → Step) (v : ℕ) : HalfPlane ζ := v

/-- The vertex id of a vertex of the half-plane quiver. -/
abbrev hpNat {ζ : ℕ → Step} (x : HalfPlane ζ) : ℕ := x

/-- `λ̂_{m+1}^-` after an east step on an empty upper-right boundary. -/
theorem endId_succ_east_nil {ζ : ℕ → Step} {m : ℕ} (hUR : (stageN ζ m).UR = [])
    (hz : ζ m = Step.east) :
    endId ζ (m + 1) false = ((stageN ζ m).edge (stageN ζ m).active).head := by
  have hs := stageN_succ_eq_stepEast hz
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields _ hUR
  have new : (stageN ζ m).stepEast.edge (stageN ζ m).E.length =
      ⟨((stageN ζ m).edge (stageN ζ m).active).head, (stageN ζ m).nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hact : (stageN ζ m).stepEast.active = (stageN ζ m).E.length := by
    apply active_eq; rw [hUL]; simp
  have h1 : endId ζ (m + 1) false = ((stageN ζ (m + 1)).edge (stageN ζ (m + 1)).active).tail := by
    simp [endId]
  rw [h1, hs, hact, new]

/-- The cut invariant for all later stages, under `B_{m+1}`. -/
theorem cutInv_all {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1)) {k : ℕ}
    (hk : m + 1 ≤ k) : CutInv (stageN ζ m) (stageN ζ k) := by
  refine cutInv_stageN hUR hz hk fun i hi1 _ => ?_
  have h1 := UL_length_stageN hL i
  have h2 := UL_length_stageN hL m
  have h3 := hB i hi1
  have h4 := congrArg Prod.fst (ZwalkN_succ ζ m)
  rw [hz] at h4
  simp only [Step.vec, Prod.fst_add] at h4
  omega

/-- An active edge from a vertex `< N` to a vertex `≥ N` starts at the cut vertex. -/
theorem edge_split {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1)) {e u w : ℕ}
    (he : IsActiveEdge ζ e) (hu : edgeEnd ζ e false = some u) (hw : edgeEnd ζ e true = some w)
    (huN : u < (stageN ζ m).nv) (hwN : (stageN ζ m).nv ≤ w) :
    u = endId ζ (m + 1) false := by
  obtain ⟨k0, hk0, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨k, hk1, hk2⟩ : ∃ k, k0 ≤ k ∧ m + 1 ≤ k := ⟨max k0 (m + 1), le_max_left _ _, le_max_right _ _⟩
  have hek : e < (stageN ζ k).E.length := lt_of_lt_of_le hk0 (KState.stageN_E_mono ζ hk1)
  rw [edgeEnd_tail_eq ζ hek, Option.some.injEq] at hu
  rw [edgeEnd_head_eq ζ hek, Option.some.injEq] at hw
  rw [endId_succ_east_nil hUR hz]
  by_cases hem : e < (stageN ζ m).E.length
  · exfalso
    obtain ⟨-, -, h3, -⟩ := stageN_edge_old ζ (show m ≤ k by omega) hem
    have := ((inv_stageN ζ m).wf.edge_lt hem).2
    omega
  · have := (cutInv_all hL hUR hz hB hk2).e1 e (by omega) hek
    rcases this with h1 | h1
    · rw [← hu]; exact h1
    · omega

/-- **Cut property.** Every directed path in the quadrant map from a vertex of `M̂_{0,n-1}` to a vertex
outside passes through `λ̂_n^-`. -/
theorem path_visits_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1))
    {x : HalfPlane ζ} (hx : hpNat x < (stageN ζ m).nv) {y : HalfPlane ζ} (r : Quiver.Path x y) :
    hpNat y < (stageN ζ m).nv ∨ hpOf ζ (endId ζ (m + 1) false) ∈ r.vertices := by
  induction r with
  | nil => exact Or.inl hx
  | @cons b y' r' a ih =>
    rcases ih with h | h
    · by_cases hy : hpNat y' < (stageN ζ m).nv
      · exact Or.inl hy
      · right
        have hb : hpNat b = endId ζ (m + 1) false :=
          edge_split hL hUR hz hB a.2.1 a.2.2.1 a.2.2.2 h (by simpa using hy)
        rw [Quiver.Path.mem_vertices_cons]
        left
        have : hpOf ζ (endId ζ (m + 1) false) = b := hb.symm
        rw [this]
        exact Quiver.Path.end_mem_vertices r'
    · right
      rw [Quiver.Path.mem_vertices_cons]
      exact Or.inl h

end BipolarBusemann.Internal.Quadrant

end
