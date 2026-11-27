module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureCutProp
public import DirectedDistances.DirectedPath.LongestDistance

/-!
# Infinite paths through a cut vertex, and XDP additivity (packet G1)

Continuation of `StructureCutProp` with the same hypotheses (`UR_m = []`, east step at `m`, `B_{m+1}`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The first `b + 1` edges of an infinite path of active edges all exist and are present at a
common stage. -/
theorem exists_stage_prefix {ζ : ℕ → Step} (p : ℕ → ℕ) (hp : ∀ i, IsActiveEdge ζ (p i)) (b : ℕ) :
    ∃ k, ∀ i ≤ b, p i < (stageN ζ k).E.length ∧ ((stageN ζ k).edge (p i)).missing = false := by
  induction b with
  | zero =>
    obtain ⟨k, hk, hm⟩ := (isActiveEdge_iff ζ _).mp (hp 0)
    exact ⟨k, fun i hi => by obtain rfl : i = 0 := by omega
                             exact ⟨hk, hm⟩⟩
  | succ b ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk', hm'⟩ := (isActiveEdge_iff ζ _).mp (hp (b + 1))
    refine ⟨max k k', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (b + 1) with h | h
    · obtain ⟨h1, h2⟩ := hk i (by omega)
      exact ⟨lt_of_lt_of_le h1 (KState.stageN_E_mono ζ (le_max_left _ _)),
        KState.stageN_present ζ (le_max_left _ _) h1 h2⟩
    · obtain rfl : i = b + 1 := by omega
      exact ⟨lt_of_lt_of_le hk' (KState.stageN_E_mono ζ (le_max_right _ _)),
        KState.stageN_present ζ (le_max_right _ _) hk' hm'⟩

/-- An infinite directed path of active edges cannot stay in a finite set of vertices. -/
theorem inf_path_escapes {ζ : ℕ → Step} (p : ℕ → ℕ) (hp : ∀ i, IsActiveEdge ζ (p i))
    (hch : ∀ i, edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) (t : ℕ → ℕ)
    (ht : ∀ i, edgeEnd ζ (p i) false = some (t i)) (N : ℕ) : ∃ i, N ≤ t i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := exists_stage_prefix p hp N
  let f : Fin (N + 1) → Fin N := fun i => ⟨t i, hcon i⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hteq : t a = t b := by simpa [f] using congrArg Fin.val hfab
  -- the list of the first `N + 1` edges
  let l : List ℕ := (List.range (N + 1)).map p
  have hl : ∀ i (hi : i ≤ N), l[i]? = some (p i) := by
    intro i hi; simp [l, List.getElem?_map, hi, Nat.lt_succ_of_le hi]
  have htk : ∀ i ≤ N, ((stageN ζ k).edge (p i)).tail = t i := by
    intro i hi
    have := ht i
    rw [edgeEnd_tail_eq ζ (hk i hi).1] at this
    exact Option.some.inj this
  have hhk : ∀ i, i + 1 ≤ N → ((stageN ζ k).edge (p i)).head = t (i + 1) := by
    intro i hi
    have h1 := hch i
    rw [edgeEnd_head_eq ζ (hk i (by omega)).1, ht (i + 1)] at h1
    exact Option.some.inj h1
  have hlist : ∀ e ∈ l, e < (stageN ζ k).E.length ∧ ((stageN ζ k).edge e).missing = false := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact hk i (by simpa [Nat.lt_succ_iff] using List.mem_range.mp hi)
  have hchain : ∀ i a' b', l[i]? = some a' → l[i+1]? = some b' →
      ((stageN ζ k).edge a').head = ((stageN ζ k).edge b').tail := by
    intro i a' b' ha hb
    have hi : i + 1 ≤ N := by
      by_contra hn
      have : l[i+1]? = none := by simp [l, List.getElem?_map, show ¬ (i + 1 < N + 1) by omega]
      rw [this] at hb; simp at hb
    rw [hl i (by omega)] at ha
    rw [hl (i + 1) hi] at hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    rw [hhk i hi, htk (i + 1) hi]
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have hac := (KState.good_stageN ζ k).acyc
  rcases Nat.lt_or_gt_of_ne hab' with hlt | hlt
  · have := tails_transGen l hlist hchain b a (p a) (p b) hlt (hl a (by omega)) (hl b (by omega))
    rw [htk a (by omega), htk b (by omega), hteq] at this
    exact hac _ this
  · have := tails_transGen l hlist hchain a b (p b) (p a) hlt (hl b (by omega)) (hl a (by omega))
    rw [htk a (by omega), htk b (by omega), hteq] at this
    exact hac _ this

/-- Every infinite directed path from a vertex of `M̂_{0,n-1}` visits `λ̂_n^-`. -/
theorem inf_path_visits_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1)) {x : ℕ}
    (hx : x < (stageN ζ m).nv) (p : ℕ → ℕ) (hp : ∀ i, IsActiveEdge ζ (p i))
    (hch : ∀ i, edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false)
    (h0 : edgeEnd ζ (p 0) false = some x) :
    x = endId ζ (m + 1) false ∨ ∃ i, edgeEnd ζ (p i) true = some (endId ζ (m + 1) false) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hxc, hvis⟩ := hcon
  -- tails of the path
  have hex : ∀ i, ∃ v, edgeEnd ζ (p i) false = some v := by
    intro i
    obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ _).mp (hp i)
    exact ⟨_, edgeEnd_tail_eq ζ hk⟩
  choose t ht using hex
  have hhead : ∀ i, ∃ w, edgeEnd ζ (p i) true = some w := by
    intro i
    obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ _).mp (hp i)
    exact ⟨_, edgeEnd_head_eq ζ hk⟩
  have hlt : ∀ i, t i < (stageN ζ m).nv := by
    intro i
    induction i with
    | zero =>
      have := (ht 0).symm.trans h0
      have h1 := Option.some.inj this
      omega
    | succ i ih =>
      by_contra hge
      have hge' : (stageN ζ m).nv ≤ t (i + 1) := by omega
      have hw : edgeEnd ζ (p i) true = some (t (i + 1)) := (hch i).trans (ht (i + 1))
      have hc := edge_split hL hUR hz hB (hp i) (ht i) hw ih hge'
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have := (ht 0).symm.trans h0
        have h1 := Option.some.inj this
        exact hxc (h1.symm.trans hc)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        apply hvis j
        rw [hch j, ht (j + 1), hc]
  obtain ⟨i, hi⟩ := inf_path_escapes p hp hch t ht (stageN ζ m).nv
  exact absurd (hlt i) (by omega)

/-! ### Additivity of the extremal distances at a compulsory vertex -/

section Separator

variable {V : Type*} [Quiver V] {a b c : V}

theorem cutLdp_le_add (hb : ∀ r : Quiver.Path a c, b ∈ r.vertices) :
    DirectedDistances.ldp a c ≤ DirectedDistances.ldp a b + DirectedDistances.ldp b c := by
  unfold DirectedDistances.ldp
  refine iSup_le fun r => ?_
  obtain ⟨p, q, heq⟩ := r.exists_eq_comp_of_mem_vertices (hb r)
  rw [heq, Quiver.Path.length_comp]
  have h1 := DirectedDistances.length_le_ldp p
  have h2 := DirectedDistances.length_le_ldp q
  have := add_le_add h1 h2
  unfold DirectedDistances.ldp at this
  push_cast at this ⊢
  exact this

theorem cutLdp_eq_coe (h : Quiver.Reachable a b) :
    DirectedDistances.ldp a b =
      ((⨆ p : Quiver.Path a b, (p.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
  let _ : Nonempty (Quiver.Path a b) := h
  unfold DirectedDistances.ldp
  rw [WithBot.coe_iSup ⟨⊤, fun _ ⟨_, h⟩ => h ▸ le_top⟩]

theorem cut_add_le_ldp (hab : Quiver.Reachable a b) (hbc : Quiver.Reachable b c) :
    DirectedDistances.ldp a b + DirectedDistances.ldp b c ≤ DirectedDistances.ldp a c := by
  let _ : Nonempty (Quiver.Path a b) := hab
  let _ : Nonempty (Quiver.Path b c) := hbc
  have hac : Quiver.Reachable a c := hab.trans hbc
  rw [cutLdp_eq_coe hab, cutLdp_eq_coe hbc, cutLdp_eq_coe hac, ← WithBot.coe_add,
    WithBot.coe_le_coe]
  refine ENat.iSup_add_iSup_le fun p q => ?_
  have := le_iSup (fun r : Quiver.Path a c => (r.length : ℕ∞)) (p.comp q)
  simpa [Quiver.Path.length_comp] using this

/-- LDP is additive at a vertex visited by every path. -/
theorem cutLdp_eq_add (hb : ∀ r : Quiver.Path a c, b ∈ r.vertices) :
    DirectedDistances.ldp a c = DirectedDistances.ldp a b + DirectedDistances.ldp b c := by
  by_cases hab : Quiver.Reachable a b
  · by_cases hbc : Quiver.Reachable b c
    · exact le_antisymm (cutLdp_le_add hb) (cut_add_le_ldp hab hbc)
    · have hac : ¬ Quiver.Reachable a c := by
        rintro ⟨r⟩
        obtain ⟨p, q, -⟩ := r.exists_eq_comp_of_mem_vertices (hb r)
        exact hbc ⟨q⟩
      rw [DirectedDistances.ldp_eq_bot_iff_not_reachable.mpr hac,
        DirectedDistances.ldp_eq_bot_iff_not_reachable.mpr hbc, WithBot.add_bot]
  · have hac : ¬ Quiver.Reachable a c := by
      rintro ⟨r⟩
      obtain ⟨p, q, -⟩ := r.exists_eq_comp_of_mem_vertices (hb r)
      exact hab ⟨p⟩
    rw [DirectedDistances.ldp_eq_bot_iff_not_reachable.mpr hac,
      DirectedDistances.ldp_eq_bot_iff_not_reachable.mpr hab, WithBot.bot_add]

/-- Both extremal distances are additive at a vertex visited by every path. -/
theorem cutXdp_eq_add (X : XDPKind) (hb : ∀ r : Quiver.Path a c, b ∈ r.vertices) :
    X.dist a c = X.dist a b + X.dist b c := by
  cases X with
  | ldp => exact cutLdp_eq_add hb
  | sdp =>
    show ((DirectedDistances.sdp a c : ℕ∞) : WithBot ℕ∞) =
      ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞) + ((DirectedDistances.sdp b c : ℕ∞) : WithBot ℕ∞)
    rw [DirectedDistances.sdp_eq_add_of_forall_mem_vertices hb, WithBot.coe_add]

end Separator

/-- **XDP additivity across a cut vertex.** For `x` in `M̂_{0,n-1}` and `y` outside it,
`XDP(x, y) = XDP(x, λ̂_n^-) + XDP(λ̂_n^-, y)` (longest and shortest alike). -/
theorem xdp_dist_add_cut (X : XDPKind) {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1))
    {x y : HalfPlane ζ} (hx : hpNat x < (stageN ζ m).nv) (hy : (stageN ζ m).nv ≤ hpNat y) :
    X.dist x y = X.dist x (hpOf ζ (endId ζ (m + 1) false)) +
      X.dist (hpOf ζ (endId ζ (m + 1) false)) y := by
  apply cutXdp_eq_add
  intro r
  rcases path_visits_cut hL hUR hz hB hx r with h | h
  · omega
  · exact h

end BipolarBusemann.Internal.Quadrant

end
