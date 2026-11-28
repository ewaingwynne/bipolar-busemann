module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodGlue

/-!
# The path bridge (packet G4c, part 2)

An infinite XDP geodesic `p` of the quadrant map from a vertex `x` of a bead `B_m` (`x` not the cut
vertex) restricts to an XDP geodesic `g` of the bead map from `x` to its sink `c_m`
(`path_bridge`): the edges of `p` that are old (`< m + 1`) are exactly the edges of `g`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

section Chain

variable {ζ : ℕ → Step}

/-- The edges `p s, …, p (s + n - 1)` of a chain form a path of the quadrant quiver. -/
theorem chain_path {p : ℕ → ℕ} (hp : ∀ i, IsActiveEdge ζ (p i)) {t : ℕ → ℕ}
    (htl : ∀ i, edgeEnd ζ (p i) false = some (t i))
    (hth : ∀ i, edgeEnd ζ (p i) true = some (t (i + 1))) (s n : ℕ) :
    ∃ r : Quiver.Path (hpOf ζ (t s)) (hpOf ζ (t (s + n))), r.length = n ∧
      ∀ a, s ≤ a → a ≤ s + n → hpOf ζ (t a) ∈ r.vertices := by
  induction n with
  | zero =>
    refine ⟨Quiver.Path.nil, rfl, fun a h1 h2 => ?_⟩
    have : a = s := by omega
    subst this
    simp [Quiver.Path.vertices]
  | succ n ih =>
    obtain ⟨r, hr, hv⟩ := ih
    let a : hpOf ζ (t (s + n)) ⟶ hpOf ζ (t (s + n + 1)) := ⟨p (s + n), hp _, htl _, hth _⟩
    refine ⟨r.cons a, by simp [hr], fun b h1 h2 => ?_⟩
    rw [Quiver.Path.mem_vertices_cons]
    by_cases hb : b ≤ s + n
    · exact Or.inl (hv b h1 hb)
    · have : b = s + n + 1 := by omega
      subst this
      exact Or.inr rfl

end Chain

section Bridge

variable {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
  (hB : ζ ∈ quadB (m + 1)) {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M)
  (K : KIso (stageN ζ m) M)

include hL hA hB hb

/-- **The path bridge.**  An infinite XDP geodesic from a bead vertex (other than the cut vertex)
restricts to a dart XDP geodesic of the bead map to its sink; old edges of the path are exactly the
edges of the dart geodesic. -/
theorem path_bridge (X : XDPKind) {x : ℕ} {xv tv : MapVertex M}
    (hxv : vid (KState.good_stageN ζ m) K xv = x) (htv : IsSinkV M tv)
    (hxc : x ≠ endId ζ (m + 1) false) {p : ℕ → ℕ} (hp : IsInfGeodesicHP X ζ x p) :
    ∃ g : List (Fin N), IsDartGeodesic M X xv tv g ∧
      g.map (eid K) = (List.range g.length).map p ∧ ∀ i, p i < m + 1 → i < g.length := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  obtain ⟨hp0, hpc, hpd⟩ := hp
  have hs := KState.good_stageN ζ m
  have hEm : (stageN ζ m).E.length = m + 1 := E_length_at_cut hL hA
  have hxN : x < (stageN ζ m).nv := by rw [← hxv]; exact vid_lt K xv
  have hex : ∀ i, ∃ w, edgeEnd ζ (p i) false = some w := fun i => by
    obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ _).mp (hpc i).1
    exact ⟨_, edgeEnd_tail_eq ζ hk⟩
  choose t ht using hex
  have hth : ∀ i, edgeEnd ζ (p i) true = some (t (i + 1)) := fun i => by
    rw [(hpc i).2]; exact ht (i + 1)
  have ht0 : t 0 = x := Option.some.inj ((ht 0).symm.trans hp0)
  have hvis := inf_path_visits_cut hL hUR hz hB hxN p (fun i => (hpc i).1) (fun i => (hpc i).2) hp0
  obtain ⟨j, hj⟩ : ∃ j, t (j + 1) = endId ζ (m + 1) false := by
    rcases hvis with h | ⟨i, hi⟩
    · exact absurd h hxc
    · exact ⟨i, Option.some.inj ((hth i).symm.trans hi)⟩
  -- all the vertices before the cut are in the bead
  have htN : ∀ a, a ≤ j + 1 → t a < (stageN ζ m).nv := by
    obtain ⟨r, -, hrv⟩ := chain_path (fun i => (hpc i).1) ht hth 0 (j + 1)
    have hu : hpNat (hpOf ζ (t 0)) < (stageN ζ m).nv := by
      change t 0 < _
      rw [ht0]; exact hxN
    have hv : hpNat (hpOf ζ (t (0 + (j + 1)))) < (stageN ζ m).nv := by
      change t (0 + (j + 1)) < _
      rw [Nat.zero_add, hj]; exact hcN
    intro a ha
    exact path_vertices_lt hL hA hB hu hv r _ (hrv a (Nat.zero_le _) (by omega))
  have hel : ∀ a, a ≤ j → p a < m + 1 := by
    intro a ha
    have := edge_lt_of_ends hL hA hB (hpc a).1 (ht a) (hth a) (htN a (by omega))
      (htN (a + 1) (by omega))
    omega
  have base : ∀ a, a ≤ j → ∃ d : Fin N, M.tail d ∧ ¬ M.missing d ∧ eid K d = p a ∧
      vid hs K (dartTailVertex M d) = t a ∧ vid hs K (dartHeadVertex M d) = t (a + 1) := by
    intro a ha
    have hl := hel a ha
    have hl' : p a < (stageN ζ m).E.length := by omega
    obtain ⟨d, hd, hde⟩ := dart_of_edge K hl' (hpres _ hl').1
    obtain ⟨e', hk, he', hm', h1, h2⟩ := dart_edge hs K hd
    have hee : e' = p a := by omega
    subst hee
    refine ⟨d, hd, hb.noMissing d, by unfold eid; omega, ?_, ?_⟩
    · rw [h1]
      have := (ht a).symm.trans (by rw [edgeEnd_tail_eq ζ he'])
      exact (Option.some.inj this).symm
    · rw [h2]
      have := (hth a).symm.trans (by rw [edgeEnd_head_eq ζ he'])
      exact (Option.some.inj this).symm
  have base' : ∀ a, ∃ d : Fin N, a ≤ j → (M.tail d ∧ ¬ M.missing d ∧ eid K d = p a ∧
      vid hs K (dartTailVertex M d) = t a ∧ vid hs K (dartHeadVertex M d) = t (a + 1)) := by
    intro a
    by_cases h : a ≤ j
    · obtain ⟨d, hd⟩ := base a h
      exact ⟨d, fun _ => hd⟩
    · obtain ⟨d, -⟩ := base 0 (Nat.zero_le _)
      exact ⟨d, fun h' => absurd h' h⟩
  have hvx : ∀ a, ∃ w : MapVertex M, a ≤ j + 1 → vid hs K w = t a := by
    intro a
    by_cases h : a ≤ j + 1
    · obtain ⟨w, hw⟩ := exists_vertex_vid hL hA hb K (htN a h)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨xv, fun h' => absurd h' h⟩
  choose d hd using base'
  choose v hv using hvx
  have hv0 : v 0 = xv := vid_inj hs K ((hv 0 (Nat.zero_le _)).trans (ht0.trans hxv.symm))
  have hvj : v (j + 1) = tv := by
    apply vid_inj hs K
    rw [hv _ le_rfl, hj]
    exact ((isSinkV_iff_vid hL hA K tv).mp htv).symm
  have hdt : ∀ a < j + 1, dartTailVertex M (d a) = v a := fun a ha =>
    vid_inj hs K (((hd a (by omega)).2.2.2.1).trans (hv a (by omega)).symm)
  have hdh : ∀ a < j + 1, dartHeadVertex M (d a) = v (a + 1) := fun a ha =>
    vid_inj hs K (((hd a (by omega)).2.2.2.2).trans (hv (a + 1) (by omega)).symm)
  have hpath := isDartPathFromTo_seq d v (j + 1)
    (fun a ha => ⟨(hd a (by omega)).2.1, (hd a (by omega)).1⟩) hdt hdh
  rw [hv0, hvj] at hpath
  refine ⟨(List.range (j + 1)).map d, ⟨hpath, ?_⟩, ?_⟩
  · obtain ⟨u, w, hu, hw, hdist⟩ := hpd 0 j (Nat.zero_le _)
    have hux : u = x := (Option.some.inj (hu.symm.trans hp0))
    have hwc : w = endId ζ (m + 1) false := by
      have := Option.some.inj ((hw.symm.trans (hth j)))
      rw [this, hj]
    subst hux hwc
    have h3 := dist_vid hL hA hB K X xv tv
    have h1 : vidH (m := m) (ζ := ζ) K xv = u := hxv
    have h2 : vidH (m := m) (ζ := ζ) K tv = endId ζ (m + 1) false :=
      (isSinkV_iff_vid hL hA K tv).mp htv
    rw [h1, h2] at h3
    rw [← h3, hdist]
    simp
  · have hlen : ((List.range (j + 1)).map d).length = j + 1 := by simp
    refine ⟨?_, ?_⟩
    · rw [hlen, List.map_map]
      apply List.map_congr_left
      intro a ha
      exact (hd a (by have := List.mem_range.mp ha; omega)).2.2.1
    · intro i hi
      rw [hlen]
      by_contra hgt
      obtain ⟨n, rfl⟩ : ∃ n, i = j + 1 + n := ⟨i - (j + 1), by omega⟩
      obtain ⟨r', hr', -⟩ := chain_path (fun i => (hpc i).1) ht hth (j + 1) n
      let a : hpOf ζ (t (j + 1 + n)) ⟶ hpOf ζ (t (j + 1 + n + 1)) :=
        ⟨p (j + 1 + n), (hpc _).1, ht _, hth _⟩
      have hl' : p (j + 1 + n) < (stageN ζ m).E.length := by omega
      have hhd : t (j + 1 + n + 1) < (stageN ζ m).nv := by
        have h1 := ((inv_stageN ζ m).wf.edge_lt hl').2
        have h2 := Option.some.inj ((hth (j + 1 + n)).symm.trans (edgeEnd_head_eq ζ hl'))
        rw [h2]; exact h1
      obtain ⟨q⟩ := reach_cut hL hA hB hhd
      rw [← hj] at q
      have hcl := path_length_zero_of_closed ((r'.cons a).comp q)
      simp [Quiver.Path.length_comp, hr'] at hcl

end Bridge

end BipolarBusemann.Internal.Quadrant

end
