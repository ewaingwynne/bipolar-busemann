module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Thm25Final
public import BipolarBusemann.Internal.Maps.FaceShapeRep
public import BipolarBusemann.Frozen.Maps.Rep

/-!
# Marking a representative of `M_{n,ℓ,r}` (packet K67, deliverable 1)

For `M : Rep n ℓ r`, `markRep M` is the final marked map with completed map `M.1`, `UL` the forward run of the
external face from the source (of length `ℓ`), `LR` the reverse of the backward run (of length `r`) and
`UR = LL = []` (by the face-shape lemma FS (iii), `FaceShape.rep_outer_shape`).  The starting dart of the forward
run is the unique external dart `y` with `tail y` and `¬ tail (φ⁻¹ y)` (`markStart`), so `markRep` does not
depend on a choice: it respects `DIso` (`qiso_markRep`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace Thm25

open FaceShape CycleChanges Function

variable {n ℓ r : ℕ}

theorem rep_start (M : Rep n ℓ r) :
    ∃ y : Fin (2 * n), M.1.IsOuter y ∧
      Shape M.1.toCombinatorialMap.faceSucc M.1.tail y ℓ r ∧
      (∀ s, IsSourceV M.1 s → dartTailVertex M.1 y = s) ∧
      (∀ t, IsSinkV M.1 t →
        dartHeadVertex M.1 ((M.1.toCombinatorialMap.faceSucc)^[ℓ - 1] y) = t) := by
  obtain ⟨s, hs, hsu⟩ := M.2.1.exists_source
  obtain ⟨t, ht, htu⟩ := M.2.1.exists_sink
  obtain ⟨y, hyo, hsh, -, -, hys, hyt⟩ := rep_outer_shape M hs ht
  exact ⟨y, hyo, hsh, fun s' hs' => by rw [hys, hsu s' hs'], fun t' ht' => by rw [hyt, htu t' ht']⟩

/-- The starting dart of the forward run of the external face of a representative (the source corner). -/
noncomputable def markStart (M : Rep n ℓ r) : Fin (2 * n) := Classical.choose (rep_start M)

theorem markStart_spec (M : Rep n ℓ r) :
    M.1.IsOuter (markStart M) ∧
      Shape M.1.toCombinatorialMap.faceSucc M.1.tail (markStart M) ℓ r ∧
      (∀ s, IsSourceV M.1 s → dartTailVertex M.1 (markStart M) = s) ∧
      (∀ t, IsSinkV M.1 t →
        dartHeadVertex M.1 ((M.1.toCombinatorialMap.faceSucc)^[ℓ - 1] (markStart M)) = t) :=
  Classical.choose_spec (rep_start M)

/-- The starting dart is the unique external dart with `tail y ∧ ¬ tail (φ⁻¹ y)`. -/
theorem markStart_unique (M : Rep n ℓ r) {y' : Fin (2 * n)} (ho : M.1.IsOuter y') (ht : M.1.tail y')
    (hn : ¬ M.1.tail ((M.1.toCombinatorialMap.faceSucc).symm y')) : y' = markStart M := by
  obtain ⟨hyo, hsh, -, -⟩ := markStart_spec M
  have h1 : (M.1.toCombinatorialMap.faceSucc).SameCycle (markStart M) ((M.1.toCombinatorialMap.faceSucc).symm y') := by
    have h2 : (M.1.toCombinatorialMap.faceSucc).SameCycle (markStart M) y' := hyo.symm.trans ho
    exact h2.trans ⟨-1, by simp⟩
  have := hsh.ft_eq h1 ⟨hn, by simpa using ht⟩
  simpa using this

/-- The marked map of a representative: completed map `M.1`, `UL` the forward run, `LR` the reversed backward
run (as forward darts), `UR = LL = []`, no missing edge. -/
noncomputable def markRep (M : Rep n ℓ r) : QMap (Fin (2 * n)) where
  B := M.1
  miss := fun _ => False
  UL := (List.range ℓ).map (fun i => (M.1.toCombinatorialMap.faceSucc)^[i] (markStart M))
  UR := []
  LR := ((List.range r).map (fun j =>
    M.1.toCombinatorialMap.edgeInv ((M.1.toCombinatorialMap.faceSucc)^[ℓ + j] (markStart M)))).reverse
  LL := []

theorem markRep_outerList (M : Rep n ℓ r) :
    (markRep M).outerList =
      (List.range (ℓ + r)).map (fun i => (M.1.toCombinatorialMap.faceSucc)^[i] (markStart M)) := by
  simp only [QMap.outerList, markRep, List.append_nil, List.reverse_nil, List.map_nil,
    List.reverse_reverse, List.map_map, List.range_add, List.map_append]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp, M.1.toCombinatorialMap.edgeInv_invol]

theorem head?_range_map {α : Type*} {ℓ : ℕ} (h : 1 ≤ ℓ) (f : ℕ → α) {d : α}
    (hd : ((List.range ℓ).map f).head? = some d) : d = f 0 := by
  rw [List.head?_map] at hd
  have : (List.range ℓ).head? = some 0 := by
    cases ℓ with
    | zero => omega
    | succ k => simp [List.range_succ_eq_map]
  rw [this] at hd
  simpa [eq_comm] using hd

theorem getLast?_range_map {α : Type*} {ℓ : ℕ} (h : 1 ≤ ℓ) (f : ℕ → α) {d : α}
    (hd : ((List.range ℓ).map f).getLast? = some d) : d = f (ℓ - 1) := by
  rw [List.getLast?_map] at hd
  have : (List.range ℓ).getLast? = some (ℓ - 1) := by
    cases ℓ with
    | zero => omega
    | succ k => simp [List.range_succ]
  rw [this] at hd
  simpa [eq_comm] using hd

theorem markRep_isFinal (M : Rep n ℓ r) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) : (markRep M).IsFinal := by
  obtain ⟨hyo, hsh, hsrc, hsnk⟩ := markStart_spec M
  have hB := M.2.1
  have hper : minimalPeriod M.1.toCombinatorialMap.faceSucc (markStart M) = ℓ + r := hsh.2.2.1
  have hfwd : ∀ i < ℓ, M.1.tail ((M.1.toCombinatorialMap.faceSucc)^[i] (markStart M)) := hsh.2.2.2.1
  have hbwd : ∀ j < r, ¬ M.1.tail ((M.1.toCombinatorialMap.faceSucc)^[ℓ + j] (markStart M)) :=
    hsh.2.2.2.2
  refine ⟨⟨hB.noMissing, hB.planar, hB.acyclic, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · obtain ⟨s, hs, hsu⟩ := hB.exists_source
    refine ⟨s, hs, hsu, ?_⟩
    intro d hd
    have := head?_range_map hℓ (fun i => (M.1.toCombinatorialMap.faceSucc)^[i] (markStart M)) hd
    rw [this]
    exact hsrc s hs
  · obtain ⟨t, ht, htu⟩ := hB.exists_sink
    refine ⟨t, ht, htu, ?_⟩
    intro d hd
    have := getLast?_range_map hℓ (fun i => (M.1.toCombinatorialMap.faceSucc)^[i] (markStart M))
      (by
        have e : (markRep M).UL ++ (markRep M).UR =
            (List.range ℓ).map (fun i => (M.1.toCombinatorialMap.faceSucc)^[i] (markStart M)) :=
          List.append_nil _
        rwa [e] at hd)
    rw [this]
    exact hsnk t ht
  · intro d hd
    simp only [markRep, List.append_nil, List.mem_append, List.mem_map,
      List.mem_reverse, List.mem_range] at hd
    rcases hd with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hfwd i hi
    · show M.1.tail (M.1.toCombinatorialMap.edgeInv _)
      rw [FaceShape.tail_edgeInv hB.noMissing]
      exact hbwd j hj
  · simp [markRep]; omega
  · simp [markRep]; omega
  · rw [markRep_outerList]
    refine ⟨?_, ?_, ?_⟩
    · simp; omega
    · apply List.Nodup.map_on _ (List.nodup_range)
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp hab
    · intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      show M.1.toCombinatorialMap.faceSucc _ = _
      by_cases h1 : i + 1 < ℓ + r
      · rw [Nat.mod_eq_of_lt h1]
        simp [Function.iterate_succ_apply']
      · have h2 : i + 1 = ℓ + r := by omega
        have h3 : (i + 1) % (ℓ + r) = 0 := by rw [h2]; exact Nat.mod_self _
        simp only [h3]
        show _ = (M.1.toCombinatorialMap.faceSucc)^[0] _
        have h4 : (M.1.toCombinatorialMap.faceSucc)^[i + 1] (markStart M) = markStart M := by
          rw [h2, ← hper]; exact Function.iterate_minimalPeriod
        rw [← Function.iterate_succ_apply' (M.1.toCombinatorialMap.faceSucc) i]
        exact h4
  · rw [markRep_outerList]
    obtain ⟨i, hi, hie⟩ := (sameCycle_iff_exists_lt _ _ _).mp hyo.symm
    show M.1.outer ∈ _
    exact List.mem_map.mpr ⟨i, by rw [List.mem_range]; omega, hie⟩
  · simp [markRep]
  · intro d; simp [markRep]
  · simp [markRep]
  · simp [markRep]

end Thm25

end BipolarBusemann

end
