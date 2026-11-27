/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGeodPot
public import BipolarBusemann.Internal.CutGlue.SeamPoles
public import BipolarBusemann.Internal.CutGlue.SeamEuler
public import BipolarBusemann.Internal.CutGlue.PartsMembership
public import BipolarBusemann.Internal.CutGlue.LeftmostGeodesic

/-!
# The seam as a geodesic of `A` and of `B` (packet CG8, part 2)

* `SeamCfg.seamA`, `SeamCfg.seamB`: the forward dart lists of the right boundary of `A` and of the
  left boundary of `B`; they are dart paths between the poles.
* `SeamCfg.mem_lrDarts_iff`, `SeamCfg.mem_ulDarts_iff`: the external darts of `A` (resp. `B`).
* `SeamCfg.seamA_eq`: if `A` is of class `ML` then its unique geodesic is `seamA`; likewise
  `SeamCfg.seamB_eq` for `MR`.
* `seq_prefix`: the prefix property for a geodesic given as a vertex sequence.
* `exists_source_reachable`: every vertex is reachable from a source.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-! ### Reachability from the source -/

theorem exists_source_reachable (hac : M.IsAcyclic) (v : MapVertex M) :
    ∃ u, IsSourceV M u ∧ Reachable u v := by
  have : IsTrans (MapVertex M) (fun u v => Relation.TransGen M.directedStep u v) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hab hbc⟩
  have : Std.Irrefl (fun u v : MapVertex M => Relation.TransGen M.directedStep u v) :=
    ⟨fun a ha => hac a ha⟩
  have hwf : WellFounded (fun u v : MapVertex M => M.directedStep u v) :=
    Subrelation.wf (fun h => Relation.TransGen.single h)
      (Finite.wellFounded_of_trans_of_irrefl
        (fun u v : MapVertex M => Relation.TransGen M.directedStep u v))
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hv : ∃ u, M.directedStep u v
    · obtain ⟨u, hu⟩ := hv
      obtain ⟨w, hw, ⟨p⟩⟩ := ih u hu
      obtain ⟨d, hm, ht, hd1, hd2⟩ := hu
      let a : u ⟶ v := ⟨⟨d, hm, ht⟩, hd1, hd2⟩
      exact ⟨w, hw, ⟨p.comp a.toPath⟩⟩
    · exact ⟨v, hv, ⟨Path.nil⟩⟩

theorem reachable_from_source (hB : IsBipolar M) {s : MapVertex M} (hs : IsSourceV M s)
    (v : MapVertex M) : Reachable s v := by
  obtain ⟨u, hu, hr⟩ := exists_source_reachable hB.acyclic v
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  rw [hs₀ u hu, ← hs₀ s hs] at hr
  exact hr

theorem reachable_to_sink (hB : IsBipolar M) {t : MapVertex M} (ht : IsSinkV M t)
    (v : MapVertex M) : Reachable v t := by
  obtain ⟨u, hu, hr⟩ := exists_sink_reachable hB.acyclic v
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  rw [ht₀ u hu, ← ht₀ t ht] at hr
  exact hr

/-! ### Dart paths given by sequences -/

theorem isDartPathFromTo_nil (v : MapVertex M) : IsDartPathFromTo M v v [] :=
  ⟨⟨by simp, by simp⟩, by simp, by simp, fun _ => rfl⟩

theorem isDartPathFromTo_seq (d : ℕ → Fin N) (v : ℕ → MapVertex M) (n : ℕ)
    (hp : ∀ t < n, ¬ M.missing (d t) ∧ M.tail (d t))
    (htl : ∀ t < n, dartTailVertex M (d t) = v t)
    (hh : ∀ t < n, dartHeadVertex M (d t) = v (t + 1)) :
    IsDartPathFromTo M (v 0) (v n) ((List.range n).map d) := by
  induction n with
  | zero => exact isDartPathFromTo_nil _
  | succ n ih =>
    rw [List.range_succ, List.map_append, isDartPathFromTo_append_iff]
    refine ⟨v n, ih (fun t ht => hp t (by omega)) (fun t ht => htl t (by omega))
      (fun t ht => hh t (by omega)), ?_⟩
    have := isDartPathFromTo_single (M := M) (d n) (hp n (by omega)).1 (hp n (by omega)).2
    rw [htl n (by omega), hh n (by omega)] at this
    simpa using this

theorem map_range_add {α : Type*} (d : ℕ → α) (i m : ℕ) :
    (List.range (i + m)).map d = (List.range i).map d ++ (List.range m).map (fun t => d (i + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem ext_of_dartGeodesic {X : XDPKind} {s v : MapVertex M} {L : List (Fin N)}
    (h : IsDartGeodesic M X s v L) :
    ∃ p : Quiver.Path s v, ExtremalPath X p ∧ p.length = L.length := by
  obtain ⟨p, hp⟩ := exists_path_of_dartPath L s v h.1
  exact ⟨p, (dist_eq_iff_extremal X p).mp (by rw [hp]; exact h.2), hp⟩

/-- The prefix property for a geodesic given as the dart sequence of a vertex sequence. -/
theorem seq_prefix (hB : IsBipolar M) {X : XDPKind} (d : ℕ → Fin N) (v : ℕ → MapVertex M) (n : ℕ)
    (hp : ∀ t < n, ¬ M.missing (d t) ∧ M.tail (d t))
    (htl : ∀ t < n, dartTailVertex M (d t) = v t)
    (hh : ∀ t < n, dartHeadVertex M (d t) = v (t + 1))
    (hg : IsXDPGeodesic M X ((List.range n).map d)) (hs : IsSourceV M (v 0))
    (ht : IsSinkV M (v n)) {i : ℕ} (hi : i ≤ n) :
    (∃ p : Quiver.Path (v 0) (v i), ExtremalPath X p ∧ p.length = i) ∧
    ∃ p : Quiver.Path (v i) (v n), ExtremalPath X p ∧ p.length = n - i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [map_range_add] at hg
  obtain ⟨w, h1, h2⟩ := geod_split hB hs ht hg
  have e1 := isDartPathFromTo_seq (M := M) d v i (fun t ht => hp t (by omega))
    (fun t ht => htl t (by omega)) (fun t ht => hh t (by omega))
  have hw : w = v i := isDartPathFromTo_endpoint h1.1 e1
  subst hw
  obtain ⟨p1, hp1, hl1⟩ := ext_of_dartGeodesic h1
  obtain ⟨p2, hp2, hl2⟩ := ext_of_dartGeodesic h2
  refine ⟨⟨p1, hp1, by simpa using hl1⟩, ⟨p2, hp2, ?_⟩⟩
  simpa using hl2

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-- The forward darts of the right boundary of `A`, from the source to the sink. -/
def seamA : List (Fin NA) := (List.range C.h).map fun t => C.gA (C.aL (C.h - 1 - t))

/-- The forward darts of the left boundary of `B`, from the source to the sink. -/
def seamB : List (Fin NB) := (List.range C.h).map C.bU

theorem mem_seamA {a : Fin NA} : a ∈ C.seamA ↔ ∃ k < C.h, a = C.gA (C.aL k) := by
  unfold seamA
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨C.h - 1 - t, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨C.h - 1 - k, by omega, by rw [show C.h - 1 - (C.h - 1 - k) = k by omega]⟩

theorem mem_seamB {b : Fin NB} : b ∈ C.seamB ↔ ∃ i < C.h, b = C.bU i := by
  unfold seamB
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem mem_lrDarts_iff {a : Fin NA} : a ∈ A.lrDarts ↔ ∃ k < C.h, a = C.aL k := by
  unfold DirectedMapWithMissing.lrDarts
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hnt, ho⟩
    have hc := (FaceShape.outer_iff_sameCycle C.oA a).mp ho
    obtain ⟨n, hn, rfl⟩ := shape_mem C.shA hc
    by_cases hl : n < C.ℓ
    · exact absurd (shape_b_lt C.shA hl) hnt
    · exact ⟨n - C.ℓ, by omega, by simp only [aL]; congr 2; omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨C.nmA _, C.not_tail_aL hk, C.outer_of_hasA (C.hasA_aL hk)⟩

theorem mem_ulDarts_iff {b : Fin NB} : b ∈ B.ulDarts ↔ ∃ i < C.h, b = C.bU i := by
  unfold DirectedMapWithMissing.ulDarts
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, ht, ho⟩
    have hc := (FaceShape.outer_iff_sameCycle C.oB b).mp ho
    obtain ⟨n, hn, rfl⟩ := shape_mem C.shB hc
    by_cases hl : n < C.h
    · exact ⟨n, hl, rfl⟩
    · exfalso
      have := C.not_tail_bL (k := n - C.h) (by omega)
      apply this
      simp only [bL]
      rwa [show C.h + (n - C.h) = n by omega]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨C.nmB _, C.tail_bU hi, C.outer_of_hasB (C.hasB_bU hi)⟩

theorem tail_seamA {t : ℕ} (ht : t < C.h) :
    dartTailVertex A (C.gA (C.aL (C.h - 1 - t))) = C.vA t := by
  have hk : C.h - t = (C.h - 1 - t) + 1 := by omega
  change _ = dartTailVertex A (C.aL (C.h - t))
  rw [hk, ← C.fA_aL]
  exact (C.vtx_fA _).symm

theorem head_seamA {t : ℕ} (ht : t < C.h) :
    dartHeadVertex A (C.gA (C.aL (C.h - 1 - t))) = C.vA (t + 1) := by
  change dartTailVertex A (C.gA (C.gA _)) = dartTailVertex A (C.aL (C.h - (t + 1)))
  rw [C.gA_gA, show C.h - 1 - t = C.h - (t + 1) by omega]

theorem tail_seamB {t : ℕ} (_ht : t < C.h) : dartTailVertex B (C.bU t) = C.vB t := rfl

theorem head_seamB {t : ℕ} (_ht : t < C.h) : dartHeadVertex B (C.bU t) = C.vB (t + 1) := by
  change dartTailVertex B (B.toCombinatorialMap.edgeInv (C.bU t)) = dartTailVertex B (C.bU (t + 1))
  rw [← C.fB_bU, C.vtx_fB]
  rfl

theorem seamA_path : IsDartPathFromTo A (C.vA 0) (C.vA C.h) C.seamA :=
  isDartPathFromTo_seq (fun t => C.gA (C.aL (C.h - 1 - t))) C.vA C.h
    (fun _ ht => ⟨C.nmA _, C.tail_gA_aL (by omega)⟩) (fun _ ht => C.tail_seamA ht)
    (fun _ ht => C.head_seamA ht)

theorem seamB_path : IsDartPathFromTo B (C.vB 0) (C.vB C.h) C.seamB :=
  isDartPathFromTo_seq C.bU C.vB C.h
    (fun _ ht => ⟨C.nmB _, C.tail_bU ht⟩) (fun _ ht => C.tail_seamB ht)
    (fun _ ht => C.head_seamB ht)

theorem seamA_nodup : C.seamA.Nodup := by
  unfold seamA
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro x hx y hy hxy
  have h1 : C.aL (C.h - 1 - x) = C.aL (C.h - 1 - y) := by
    have := congrArg C.gA hxy
    simpa [C.gA_gA] using this
  simp only [List.mem_range] at hx hy
  have := C.aL_inj (by omega) (by omega) h1
  omega

theorem seamB_nodup : C.seamB.Nodup := by
  unfold seamB
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro x hx y hy hxy
  exact C.bU_inj (by simpa using hx) (by simpa using hy) hxy

theorem vA_zero_isSource : IsSourceV A (C.vA 0) := by
  rw [C.vA_zero]; exact C.srcA

theorem vA_h_isSink : IsSinkV A (C.vA C.h) := by
  rw [C.vA_h]; exact C.snkA

theorem vB_zero_isSource : IsSourceV B (C.vB 0) := C.srcB

theorem vB_h_isSink : IsSinkV B (C.vB C.h) := C.snkB

/-- If `A` is of class `ML` (its right boundary is its unique geodesic), the geodesic is
`seamA`. -/
theorem seamA_eq (hA : IsBipolar A) {X : XDPKind} {P : List (Fin NA)}
    (hP : IsXDPGeodesic A X P) (hmem : ∀ d, d ∈ A.lrDarts ↔ A.edgeInv d ∈ P) :
    C.seamA = P := by
  obtain ⟨s0, hs0, -⟩ := hA.exists_source
  obtain ⟨t0, ht0, -⟩ := hA.exists_sink
  obtain ⟨s, t, hs, ht, hpath, hsimp⟩ := geod_isSSPath hA hs0 ht0 hP
  have hsub : ∀ q ∈ C.seamA, q ∈ P := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := C.mem_seamA.mp hq
    exact (hmem (C.aL k)).mp (C.mem_lrDarts_iff.mpr ⟨k, hk, rfl⟩)
  have hsub' : ∀ q ∈ P, q ∈ C.seamA := by
    intro q hq
    have := (hmem (A.edgeInv q)).mpr (by rw [A.edgeInv_invol]; exact hq)
    obtain ⟨k, hk, hk'⟩ := C.mem_lrDarts_iff.mp this
    refine C.mem_seamA.mpr ⟨k, hk, ?_⟩
    rw [← hk', A.edgeInv_invol]
  have hPnd := IsSimplePath.nodup hsimp
  have hlen : C.seamA.length = P.length :=
    le_antisymm ((C.seamA_nodup.subperm hsub).length_le) ((hPnd.subperm hsub').length_le)
  have hn : (P.map (dartTailVertex A)).Nodup := (List.nodup_append.mp hsimp.2).1
  have hs' : s = C.vA 0 := by
    rw [C.vA_zero]; exact (hA.exists_source.choose_spec.2 s hs).trans
      (hA.exists_source.choose_spec.2 _ C.srcA).symm
  refine eq_of_sub _ _ C.seamA_nodup hsub C.seamA_path.1.2 hpath.1.2 ?_ hlen
    (fun a ha b hb e => List.inj_on_of_nodup_map hn ha hb e)
  intro q hq p hp
  rw [C.seamA_path.2.1 q hq, hpath.2.1 p hp, hs']

theorem seamB_eq (hB : IsBipolar B) {X : XDPKind} {P : List (Fin NB)}
    (hP : IsXDPGeodesic B X P) (hmem : ∀ d, d ∈ B.ulDarts ↔ d ∈ P) :
    C.seamB = P := by
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  obtain ⟨s, t, hs, ht, hpath, hsimp⟩ := geod_isSSPath hB hs0 ht0 hP
  have hsub : ∀ q ∈ C.seamB, q ∈ P := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := C.mem_seamB.mp hq
    exact (hmem (C.bU k)).mp (C.mem_ulDarts_iff.mpr ⟨k, hk, rfl⟩)
  have hsub' : ∀ q ∈ P, q ∈ C.seamB := fun q hq =>
    C.mem_seamB.mpr (C.mem_ulDarts_iff.mp ((hmem q).mpr hq))
  have hPnd := IsSimplePath.nodup hsimp
  have hlen : C.seamB.length = P.length :=
    le_antisymm ((C.seamB_nodup.subperm hsub).length_le) ((hPnd.subperm hsub').length_le)
  have hn : (P.map (dartTailVertex B)).Nodup := (List.nodup_append.mp hsimp.2).1
  have hs' : s = C.vB 0 :=
    (hB.exists_source.choose_spec.2 s hs).trans
      (hB.exists_source.choose_spec.2 _ C.srcB).symm
  refine eq_of_sub _ _ C.seamB_nodup hsub C.seamB_path.1.2 hpath.1.2 ?_ hlen
    (fun a ha b hb e => List.inj_on_of_nodup_map hn ha hb e)
  intro q hq p hp
  rw [C.seamB_path.2.1 q hq, hpath.2.1 p hp, hs']

end SeamCfg

end CutGlue

end BipolarBusemann

end
