module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodFrame

/-!
# Gluing finite geodesics into an infinite geodesic (packet G4, part 4, step S36.8)

`IsBeadGeod ζ X x E`: the edge-id list `E` is that of an XDP geodesic of a bead map from a vertex of id `x`.
`isInfGeodesicHP_of_beadGeod`: a function `p : ℕ → ℕ` all of whose initial segments are such lists is an
infinite XDP geodesic of the quadrant map.  `exists_inf_of_frames` builds `p` from the frames of a base.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The intended reading of the frozen `IsInfGeodesic`: the same clauses, with the XDP distance taken in
the quiver `HalfPlane ζ` (in the frozen definition the instance resolves to the preorder quiver on `ℕ`, see
the report of packet G4; `IsInfGeodesic` is unsatisfiable as frozen). -/
def IsInfGeodesicHP (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  edgeEnd ζ (p 0) false = some x ∧
  (∀ i, IsActiveEdge ζ (p i) ∧ edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) ∧
  ∀ a b : ℕ, a ≤ b → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
    XDPKind.dist (V := HalfPlane ζ) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)

/-- `E` is the edge-id list of an XDP geodesic of a bead map starting at a vertex of id `x`. -/
def IsBeadGeod (ζ : ℕ → Step) (X : XDPKind) (x : ℕ) (E : List ℕ) : Prop :=
  ∃ (m : ℕ) (BM : BeadMap ζ m) (u v : MapVertex BM.M) (g : List (Fin BM.N)),
    IsCut ζ m ∧ vid (KState.good_stageN ζ m) BM.K u = x ∧ IsDartGeodesic BM.M X u v g ∧
      E = g.map (eid BM.K)

section Dart

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) {N : ℕ}
  {M : DirectedMapWithMissing (Fin N)} (K : KIso (stageN ζ m) M)

include hL hA

theorem dart_ends {d : Fin N} (hm : ¬ M.missing d) (ht : M.tail d) :
    IsActiveEdge ζ (eid K d) ∧
      edgeEnd ζ (eid K d) false = some (vid (KState.good_stageN ζ m) K (dartTailVertex M d)) ∧
      edgeEnd ζ (eid K d) true = some (vid (KState.good_stageN ζ m) K (dartHeadVertex M d)) := by
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
  obtain ⟨e, hk, he, hmm, h3, h4⟩ := dart_edge (KState.good_stageN ζ m) K ht
  have : eid K d = e := by unfold eid; omega
  rw [this]
  exact ⟨(hpres e he).2, by rw [edgeEnd_tail_eq ζ he, h3], by rw [edgeEnd_head_eq ζ he, h4]⟩

theorem chain_vid {d d' : Fin N} (h : M.rot.SameCycle (M.edgeInv d) d') :
    vid (KState.good_stageN ζ m) K (dartHeadVertex M d) =
      vid (KState.good_stageN ζ m) K (dartTailVertex M d') := by
  congr 1
  exact Quotient.sound h

end Dart

/-- A function all of whose initial segments are bead geodesic edge lists is an infinite XDP
geodesic. -/
theorem isInfGeodesicHP_of_beadGeod (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (X : XDPKind) {x : ℕ} (p : ℕ → ℕ)
    (h : ∀ n, ∃ E, IsBeadGeod ζ X x E ∧ n ≤ E.length ∧ ∀ i < E.length, p i = E.getD i 0) :
    IsInfGeodesicHP X ζ x p := by
  -- every initial segment is realised by darts of a bead
  have key : ∀ n, ∃ (m : ℕ) (BM : BeadMap ζ m) (u v : MapVertex BM.M) (g : List (Fin BM.N)),
      IsCut ζ m ∧ vid (KState.good_stageN ζ m) BM.K u = x ∧ IsDartGeodesic BM.M X u v g ∧
        n ≤ g.length ∧ ∀ i (hi : i < g.length), p i = eid BM.K g[i] := by
    intro n
    obtain ⟨E, ⟨m, BM, u, v, g, hc, hu, hg, rfl⟩, hn, hp⟩ := h n
    refine ⟨m, BM, u, v, g, hc, hu, hg, by simpa using hn, fun i hi => ?_⟩
    have := hp i (by simpa using hi)
    rw [this]
    simp [List.getD_eq_getElem?_getD, hi]
  have hhead : ∀ {m : ℕ} {BM : BeadMap ζ m} {u v : MapVertex BM.M} {g : List (Fin BM.N)},
      IsDartPathFromTo BM.M u v g → ∀ (hi : 0 < g.length), dartTailVertex BM.M g[0] = u := by
    intro m BM u v g hg hi
    rcases g with _ | ⟨a, l⟩
    · simp at hi
    · exact hg.2.1 a (by simp)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, BM, u, v, g, hc, hu, hg, hn, hp⟩ := key 1
    have hi : 0 < g.length := by omega
    have := (dart_ends hL hc.1 BM.K (hg.1.1.1 g[0] (by simp)).1 (hg.1.1.1 g[0] (by simp)).2).2.1
    rw [hp 0 hi, hhead hg.1 hi, hu] at *
    exact this
  · intro i
    obtain ⟨m, BM, u, v, g, hc, hu, hg, hn, hp⟩ := key (i + 2)
    have hi : i < g.length := by omega
    have hi1 : i + 1 < g.length := by omega
    have hd := hg.1.1.1 g[i] (by simp)
    have hd1 := hg.1.1.1 g[i + 1] (by simp)
    refine ⟨?_, ?_⟩
    · rw [hp i hi]; exact (dart_ends hL hc.1 BM.K hd.1 hd.2).1
    · rw [hp i hi, hp (i + 1) hi1, (dart_ends hL hc.1 BM.K hd.1 hd.2).2.2,
        (dart_ends hL hc.1 BM.K hd1.1 hd1.2).2.1]
      have hch := List.isChain_iff_getElem.mp hg.1.1.2 i hi1
      rw [chain_vid hL hc.1 BM.K hch]
  · intro a b hab
    obtain ⟨m, BM, u, v, g, hc, hu, hg, hn, hp⟩ := key (b + 1)
    have hb : b < g.length := by omega
    have h1 : g.take a ++ g.drop a = g := List.take_append_drop a g
    have h2 : (g.drop a).take (b - a + 1) ++ (g.drop a).drop (b - a + 1) = g.drop a :=
      List.take_append_drop _ _
    have h3 : (g.drop a).drop (b - a + 1) = g.drop (b + 1) := by
      rw [List.drop_drop]; congr 1; omega
    have hsplit : g = g.take a ++ ((g.drop a).take (b - a + 1) ++ g.drop (b + 1)) := by
      rw [← h3, h2, h1]
    have hgs : IsDartGeodesic BM.M X u v (g.take a ++ ((g.drop a).take (b - a + 1) ++ g.drop (b + 1))) := by
      rw [← hsplit]; exact hg
    obtain ⟨v1, -, hBC⟩ := dartGeodesic_split hgs
    obtain ⟨v2, hB', -⟩ := dartGeodesic_split hBC
    have hlen : ((g.drop a).take (b - a + 1)).length = b - a + 1 := by
      simp only [List.length_take, List.length_drop]; omega
    have hpos : 0 < ((g.drop a).take (b - a + 1)).length := by omega
    have h0 : ((g.drop a).take (b - a + 1))[0] = g[a] := by
      simp [List.getElem_take, List.getElem_drop]
    have hbb : b - a < ((g.drop a).take (b - a + 1)).length := by omega
    have hlast : ((g.drop a).take (b - a + 1))[b - a] = g[b] := by
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hdart : ¬ BM.M.missing g[a] ∧ BM.M.tail g[a] := hg.1.1.1 g[a] (by simp)
    have hdartb : ¬ BM.M.missing g[b] ∧ BM.M.tail g[b] := hg.1.1.1 g[b] (by simp)
    have hv1 : dartTailVertex BM.M g[a] = v1 := by
      rw [← h0]; exact hhead hB'.1 hpos
    have hv2 : dartHeadVertex BM.M g[b] = v2 := by
      rw [← hlast]
      apply hB'.1.2.2.1
      rw [List.getLast?_eq_getElem?]
      simp only [hlen]
      rw [show b - a + 1 - 1 = b - a by omega]
      simp [List.getElem?_eq_getElem hbb]
    refine ⟨vid (KState.good_stageN ζ m) BM.K v1, vid (KState.good_stageN ζ m) BM.K v2, ?_, ?_, ?_⟩
    · rw [hp a (by omega), ← hv1]; exact (dart_ends hL hc.1 BM.K hdart.1 hdart.2).2.1
    · rw [hp b hb, ← hv2]; exact (dart_ends hL hc.1 BM.K hdartb.1 hdartb.2).2.2
    · have := dist_vid hL hc.1 hc.2 BM.K X v1 v2
      show XDPKind.dist (V := HalfPlane ζ) X (vidH (m := m) (ζ := ζ) BM.K v1) (vidH (m := m) (ζ := ζ) BM.K v2) = _
      rw [this, hB'.2, hlen]

section Exists

theorem exists_cut_ge (hg : BeadGood ζ) (n : ℕ) : ∃ m, n ≤ m ∧ IsCut ζ m := by
  obtain ⟨n', hmem, hn'⟩ := hg.2.exists_gt (n + 1)
  obtain ⟨h1, hA, hB⟩ := hmem
  refine ⟨n' - 1, by omega, ?_, ?_⟩
  · rw [show n' - 1 + 1 = n' by omega]; exact hA
  · rw [show n' - 1 + 1 = n' by omega]; exact hB

theorem exists_cut_nv (hg : BeadGood ζ) (x : ℕ) : ∃ m, IsCut ζ m ∧ x < (stageN ζ m).nv := by
  have key : ∀ n : ℕ, ∃ m, IsCut ζ m ∧ n ≤ (stageN ζ m).nv := by
    intro n
    induction n with
    | zero => obtain ⟨m, -, hm⟩ := exists_cut_ge hg 0; exact ⟨m, hm, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m, hm, hn⟩ := ih
      obtain ⟨m', hm'1, hm'⟩ := exists_cut_ge hg (m + 1)
      refine ⟨m', hm', ?_⟩
      have h4 := nv_le_endId_of_later hg.1 hm.1 hm.2 hm'.1 hm'1
      obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hg.1 hm'.1
      omega
  obtain ⟨m, hm, hn⟩ := key (x + 1)
  exact ⟨m, hm, by omega⟩

theorem getD_eq_of_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) {i : ℕ} (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- **S36.8, existence.**  For a good sample path, every vertex `x` is the start of a glued infinite
geodesic whose initial segments are the geodesics of the frames of a base bead. -/
theorem exists_infGeodesicHP (hg : BeadGood ζ) (X : XDPKind) (left : Bool) (x : ℕ) :
    ∃ p : ℕ → ℕ, IsInfGeodesicHP X ζ x p := by
  obtain ⟨m0, hc0, hx⟩ := exists_cut_nv hg x
  obtain ⟨b⟩ := exists_base hg.1 hc0.1 hx
  let P : ℕ → Prop := fun m => IsCut ζ m ∧ m0 + 1 ≤ m
  have hinf : (setOf P).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨m, hm, hmc⟩ := exists_cut_ge hg (max a m0 + 1)
    exact ⟨m, ⟨hmc, by omega⟩, by omega⟩
  obtain ⟨mk, hmk, hmono⟩ : ∃ mk : ℕ → ℕ, (∀ k, P (mk k)) ∧ StrictMono mk :=
    ⟨Nat.nth P, fun k => Nat.nth_mem_of_infinite hinf k, Nat.nth_strictMono hinf⟩
  let F : ∀ k, Frame b X left (mk k) := fun k =>
    Classical.choice (exists_frame hg b hc0 X left (hmk k).2 (hmk k).1)
  let E : ℕ → List ℕ := fun k => (F k).eids
  have hstep : ∀ k, ∃ k', E (k + 1) = E k ++ k' ∧ k' ≠ [] := fun k =>
    frame_prefix hg b hc0 X left (hmk k).2 (hmk k).1 (by have := hmono (show k < k + 1 by omega); omega)
      (hmk (k + 1)).1 (F k) (F (k + 1))
  have hpre : ∀ j k, j ≤ k → E j <+: E k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih =>
      obtain ⟨k', hk', -⟩ := hstep k
      exact ih.trans ⟨k', hk'.symm⟩
  have hlen : ∀ k, k ≤ (E k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨k', hk', hne⟩ := hstep k
      rw [hk']
      have : 0 < k'.length := List.length_pos_iff.mpr hne
      simp only [List.length_append]
      omega
  refine ⟨fun i => (E (i + 1)).getD i 0, ?_⟩
  apply isInfGeodesicHP_of_beadGeod hg.1 X
  intro n
  refine ⟨E (n + 1), ?_, by have := hlen (n + 1); omega, fun i hi => ?_⟩
  · -- the list is the edge list of a bead geodesic
    have hFk := F (n + 1)
    refine ⟨mk (n + 1), (F (n + 1)).bm, vmap (F (n + 1)).hR b.xv, (F (n + 1)).t, (F (n + 1)).g,
      (hmk (n + 1)).1, ?_, ?_, rfl⟩
    · rw [vid_vmap_bead hg.1 (by have := (hmk (n + 1)).2; omega) hc0.1 b.bm.K (F (n + 1)).bm.K
        (F (n + 1)).hR (F (n + 1)).hid, b.hxv]
    · have := (F (n + 1)).hg
      cases left
      · exact this.1
      · exact this.1
  · have hi1 : i < (E (i + 1)).length := by have := hlen (i + 1); omega
    have h1 := getD_eq_of_prefix (hpre (i + 1) (max (i + 1) (n + 1)) (le_max_left _ _)) hi1
    have h2 := getD_eq_of_prefix (hpre (n + 1) (max (i + 1) (n + 1)) (le_max_right _ _)) hi
    exact h1.trans h2.symm

end Exists

end BipolarBusemann.Internal.Quadrant

end
