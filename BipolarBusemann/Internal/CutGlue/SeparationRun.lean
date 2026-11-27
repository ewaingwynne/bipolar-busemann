module

public import Mathlib
public import BipolarBusemann.Frozen.Geodesic.IsSimplePath
public import BipolarBusemann.Frozen.Geodesic.IsDartPathFromTo
public import BipolarBusemann.Frozen.Maps.IsSinkV
public import BipolarBusemann.Internal.CutGlue.SeparationStokes

/-!
# Source-sink paths and the forward outer run (packet CG2, part 2)

* `IsSSPath M P`: `P` is a simple dart path from the source to the sink of a map (the objects of
  Lemma 2.19); `isSSPath_one_edge` witnesses non-vacuity in `SeparationExamples`.
* `sum_path`: telescoping `∑_{p ∈ P} pdiff h p = h t - h s`.
* `exists_outer_run`, `sum_ulDarts`: the forward darts of the external face form one run of the face
  permutation from the source to the sink, hence `∑_{u ∈ ulDarts} pdiff h u = h t - h s`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- `P` is a simple directed dart path from the source to the sink. -/
def IsSSPath (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Prop :=
  ∃ s t, IsSourceV M s ∧ IsSinkV M t ∧ IsDartPathFromTo M s t P ∧ IsSimplePath M P

theorem outer_faceSucc_iff (d : Fin N) :
    M.IsOuter (M.toCombinatorialMap.faceSucc d) ↔ M.IsOuter d :=
  Equiv.Perm.sameCycle_apply_right

theorem IsSimplePath.nodup {P : List (Fin N)} (h : IsSimplePath M P) : P.Nodup := by
  have := (List.nodup_append.mp h.2).1
  exact List.Nodup.of_map _ this

theorem chain_sum {A : Type*} [AddCommGroup A] (h : MapVertex M → A) :
    ∀ (l : List (Fin N)) (a : Fin N),
      (a :: l).IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d') →
      ((a :: l).map (pdiff M h)).sum =
        h (dartHeadVertex M ((a :: l).getLast (by simp))) - h (dartTailVertex M a) := by
  intro l
  induction l with
  | nil => intro a _; simp [pdiff]
  | cons b l ih =>
    intro a hc
    rw [List.isChain_cons_cons] at hc
    have e : dartHeadVertex M a = dartTailVertex M b :=
      (FaceShape.vtx_eq_iff M (M.edgeInv a) b).mpr hc.1
    have := ih b hc.2
    rw [List.map_cons, List.sum_cons, this]
    have e2 : (a :: b :: l).getLast (by simp) = (b :: l).getLast (by simp) := by
      simp [List.getLast_cons]
    rw [e2]
    unfold pdiff
    rw [e]; abel

theorem sum_path {A : Type*} [AddCommGroup A] (h : MapVertex M → A) {s t : MapVertex M}
    {P : List (Fin N)} (hP : IsDartPathFromTo M s t P) :
    (P.map (pdiff M h)).sum = h t - h s := by
  obtain ⟨⟨_, hc⟩, hs, ht, hnil⟩ := hP
  cases P with
  | nil => simp [hnil rfl]
  | cons a l =>
    rw [chain_sum h l a hc]
    have h1 := hs a (by simp)
    have h2 := ht ((a :: l).getLast (by simp)) (by simp [List.getLast?_eq_some_getLast])
    rw [h1, h2]

theorem sum_ite_mem_list {A : Type*} [AddCommMonoid A] {P : List (Fin N)} (hn : P.Nodup)
    (g : Fin N → A) : ∑ z : Fin N, (if z ∈ P then g z else 0) = (P.map g).sum := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun z : Fin N => z ∈ P) = P.toFinset := by
    ext z; simp
  rw [this, List.sum_toFinset _ hn]

theorem sum_path_ite {A : Type*} [AddCommGroup A] (h : MapVertex M → A) {s t : MapVertex M}
    {P : List (Fin N)} (hP : IsDartPathFromTo M s t P) (hn : P.Nodup) :
    ∑ z : Fin N, (if z ∈ P then pdiff M h z else 0) = h t - h s := by
  rw [sum_ite_mem_list hn, sum_path h hP]

/-- The forward darts of the external face form one run of the face permutation from the source to
the sink. -/
theorem exists_outer_run (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) :
    ∃ (y : Fin N) (a : ℕ), 0 < a ∧
      (∀ d, d ∈ M.ulDarts ↔ ∃ i < a, M.toCombinatorialMap.faceSucc^[i] y = d) ∧
      (∀ i < a, ∀ j < a, M.toCombinatorialMap.faceSucc^[i] y =
        M.toCombinatorialMap.faceSucc^[j] y → i = j) ∧
      dartTailVertex M y = s ∧
      dartHeadVertex M (M.toCombinatorialMap.faceSucc^[a - 1] y) = t := by
  obtain ⟨y, a, c, hy, hsh, hys, hyt, -, -⟩ := FaceShape.outer_shape hB hs ht
  set φ := M.toCombinatorialMap.faceSucc with hφ
  obtain ⟨ha, hc, hn, hT, hF⟩ := hsh
  refine ⟨y, a, ha, fun d => ?_, fun i hi j hj hij => ?_, hys, hyt⟩
  · constructor
    · rintro ⟨-, htl, hout⟩
      have hc' : φ.SameCycle y d := (FaceShape.outer_iff_sameCycle hy d).mp hout
      obtain ⟨i, hi, rfl⟩ := (CycleChanges.sameCycle_iff_exists_lt φ y d).mp hc'
      refine ⟨i, ?_, rfl⟩
      by_contra hia
      have := hF (i - a) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact this htl
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hB.noMissing _, hT i hi, ?_⟩
      exact (FaceShape.outer_iff_sameCycle hy _).mpr (FaceShape.sameCycle_iterate φ y i)
  · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp hij

theorem sum_ulDarts {A : Type*} [AddCommGroup A] (hB : IsBipolar M) {s t : MapVertex M}
    (hs : IsSourceV M s) (ht : IsSinkV M t) (h : MapVertex M → A) :
    ∑ z : Fin N, (if z ∈ M.ulDarts then pdiff M h z else 0) = h t - h s := by
  obtain ⟨y, a, ha, hmem, hinj, hys, hyt⟩ := exists_outer_run hB hs ht
  set φ := M.toCombinatorialMap.faceSucc with hφ
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun z : Fin N => z ∈ M.ulDarts) =
      (Finset.range a).image (fun i => φ^[i] y) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hmem d]
  rw [himg, Finset.sum_image (fun i hi j hj hij => hinj i (by simpa using hi) j (by simpa using hj) hij)]
  have key : ∀ i, pdiff M h (φ^[i] y) =
      h (dartTailVertex M (φ^[i + 1] y)) - h (dartTailVertex M (φ^[i] y)) := by
    intro i
    rw [Function.iterate_succ_apply', FaceShape.vtx_phi]; rfl
  simp_rw [key]
  rw [Finset.sum_range_sub (fun i => h (dartTailVertex M (φ^[i] y)))]
  have : φ^[a] y = φ (φ^[a - 1] y) := by
    rw [← Function.iterate_succ_apply' φ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
  simp only [Function.iterate_zero, id_eq]
  rw [this, FaceShape.vtx_phi, hyt, hys]

end CutGlue

end BipolarBusemann

end
