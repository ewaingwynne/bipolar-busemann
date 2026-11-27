module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Faces
public import BipolarBusemann.Internal.KMSW.Cor26Quot

/-!
# Face census, map level (packet K8, deliverable I10, second half)

For a reachable state `s` whose map `kmap s h` has no missing edges, `faceCount (kmap s h) a b` equals the
number of recorded faces of `s` of type `(a, b)`, i.e. the multiplicity of `(a, b)` in `s.faceTypes`
(`Cor26.faceCount_kmap`).  The faces of `kmap s h` are the `phi`-cycles of `s.cycles`; the first is the
outer one, the others are `faceCycle` of the recorded faces; the face type of a `faceCycle rl` is
`(|rl.2|, |rl.1|)` (non-forward darts are the odd ones, the forward darts the even ones).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace Cor26

open KState

theorem card_fin_mem_filter {N : ℕ} (L : List ℕ) (hL : L.Nodup) (hlt : ∀ x ∈ L, x < N) :
    Nat.card {e : Fin N // e.1 ∈ L} = L.length := by
  let f : {e : Fin N // e.1 ∈ L} ≃ {x : ℕ // x ∈ L} :=
    { toFun := fun e => ⟨e.1.1, e.2⟩
      invFun := fun x => ⟨⟨x.1, hlt _ x.2⟩, x.2⟩
      left_inv := fun e => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  rw [show Fintype.card {x : ℕ // x ∈ L} = L.toFinset.card by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))]
  exact List.toFinset_card_of_nodup hL

variable {s : KState}

theorem tail_iff_even (h : Good s) (hM : ∀ d, ¬ (kmap s h).missing d) (e : Fin (2 * s.E.length)) :
    (kmap s h).tail e ↔ e.1 % 2 = 0 := by
  show s.presentFwd e.1 = true ↔ _
  rw [presentFwd_iff e.2]
  have := hM e
  have h2 : (kmap s h).missing e ↔ (s.edge (e.1 / 2)).missing = true := by
    show (s.E[e.1 / 2]?).map ERec.missing = some true ↔ _
    exact missing_iff e.2
  have h3 : (s.edge (e.1 / 2)).missing = false := by
    cases hh : (s.edge (e.1 / 2)).missing
    · rfl
    · exact absurd (h2.mpr hh) this
  simp [h3]

theorem faceCycle_nodup (h : Good s) {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) :
    (faceCycle rl).Nodup := by
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have := (List.nodup_flatten.mp hnd).1 (faceCycle rl)
    (by simp only [cycles, List.mem_cons, List.mem_map]; exact Or.inr ⟨rl, hrl, rfl⟩)
  exact this

theorem faceCycle_mem_cycles {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) :
    faceCycle rl ∈ s.cycles := by
  simp only [cycles, List.mem_cons, List.mem_map]; exact Or.inr ⟨rl, hrl, rfl⟩

theorem faceType_of_mem (h : Good s) (hM : ∀ d, ¬ (kmap s h).missing d) {rl : List ℕ × List ℕ}
    (hrl : rl ∈ s.faces) (d : Fin (2 * s.E.length)) (hd : d.1 ∈ faceCycle rl) :
    faceType (kmap s h) hM d = (rl.2.length, rl.1.length) := by
  have hsc : ∀ e : Fin (2 * s.E.length), (kmapCM s h).faceSucc.SameCycle d e ↔ e.1 ∈ faceCycle rl := by
    intro e
    rw [kmapCM_faceSucc]
    exact ⟨fun hh => CycPart.mem_of_sameCycle h.perm (faceCycle_mem_cycles hrl) hd hh,
      fun he => CycPart.sameCycle_of_mem h.perm (faceCycle_mem_cycles hrl) hd he⟩
  have hnd := faceCycle_nodup h hrl
  have hlt : ∀ x ∈ faceCycle rl, x < 2 * s.E.length := fun x hx =>
    CycPart.lt_of_cyc h.perm (faceCycle_mem_cycles hrl) hx
  have hmem : ∀ x, x ∈ faceCycle rl ↔ (∃ a ∈ rl.1, x = 2 * a) ∨ (∃ a ∈ rl.2, x = 2 * a + 1) :=
    fun x => mem_faceCycle_iff
  unfold faceType
  have e1 : Nat.card {e : Fin (2 * s.E.length) //
      (kmap s h).toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ (kmap s h).tail e} =
      ((faceCycle rl).filter (fun x => x % 2 = 1)).length := by
    rw [← card_fin_mem_filter ((faceCycle rl).filter (fun x => x % 2 = 1)) (hnd.filter _)
      (fun x hx => hlt x (List.mem_filter.mp hx).1)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
    rw [show (kmap s h).toCombinatorialMap = kmapCM s h from rfl, hsc, tail_iff_even h hM]
    simp only [List.mem_filter, decide_eq_true_eq]
    exact and_congr Iff.rfl (by omega)
  have e2 : Nat.card {e : Fin (2 * s.E.length) //
      (kmap s h).toCombinatorialMap.faceSucc.SameCycle d e ∧ (kmap s h).tail e} =
      ((faceCycle rl).filter (fun x => x % 2 = 0)).length := by
    rw [← card_fin_mem_filter ((faceCycle rl).filter (fun x => x % 2 = 0)) (hnd.filter _)
      (fun x hx => hlt x (List.mem_filter.mp hx).1)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
    rw [show (kmap s h).toCombinatorialMap = kmapCM s h from rfl, hsc, tail_iff_even h hM]
    simp only [List.mem_filter, decide_eq_true_eq]
  rw [e1, e2]
  have f1 : ((faceCycle rl).filter (fun x => x % 2 = 1)).length = rl.2.length := by
    unfold faceCycle
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp),
      List.filter_eq_self.mpr (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp)]
    simp
  have f2 : ((faceCycle rl).filter (fun x => x % 2 = 0)).length = rl.1.length := by
    unfold faceCycle
    rw [List.filter_append, List.filter_eq_self.mpr (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp),
      List.filter_eq_nil_iff.mpr (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp)]
    simp
  rw [f1, f2]

theorem faceCount_kmap (h : Good s) (hM : ∀ d, ¬ (kmap s h).missing d) (a b : ℕ) :
    faceCount (kmap s h) hM a b = s.faceTypes.count (a, b) := by
  have hne := h.cycles_ne
  unfold faceCount
  rw [card_quot_filter h.perm hne (kmap s h).toCombinatorialMap.faceSucc
    (by show (kmapCM s h).faceSucc = _; rw [kmapCM_faceSucc]; rfl)
    (fun d => ¬ (kmap s h).IsOuter d ∧ faceType (kmap s h) hM d = (a, b))]
  rw [← card_getElem_eq_count s.faceTypes (a, b)]
  symm
  have hlen : ∀ j : Fin s.faceTypes.length, j.1 < s.faces.length := fun j => by
    simpa [KState.faceTypes] using j.2
  have hcyc : ∀ j : Fin s.faceTypes.length, j.1 + 1 < s.cycles.length := fun j => by
    simpa [cycles] using hlen j
  have hget : ∀ j : Fin s.faceTypes.length, (s.cycles[j.1 + 1]'(hcyc j)) = faceCycle (s.faces[j.1]'(hlen j)) := by
    intro j; simp [cycles]
  have hty : ∀ j : Fin s.faceTypes.length, s.faceTypes[j.1]'j.2 =
      ((s.faces[j.1]'(hlen j)).2.length, (s.faces[j.1]'(hlen j)).1.length) := by
    intro j; exact List.getElem_map _
  have hwit : ∀ j : Fin s.faceTypes.length, ∃ d : Fin (2 * s.E.length),
      d.1 ∈ faceCycle (s.faces[j.1]'(hlen j)) := by
    intro j
    have hl := List.length_pos_iff.mpr (h.cycles_ne _ (faceCycle_mem_cycles (List.getElem_mem (hlen j))))
    exact ⟨⟨(faceCycle (s.faces[j.1]'(hlen j)))[0],
      CycPart.lt_of_cyc h.perm (faceCycle_mem_cycles (List.getElem_mem (hlen j))) (List.getElem_mem hl)⟩,
      List.getElem_mem hl⟩
  refine Nat.card_eq_of_bijective (fun j => ⟨⟨j.1.1 + 1, hcyc j.1⟩, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨d, hd⟩ := hwit j.1
    refine ⟨d, by rw [hget]; exact hd, ?_, ?_⟩
    · rw [kmap_isOuter_iff h]
      exact face_not_outer h (List.mem_map.mpr ⟨_, List.getElem_mem (hlen j.1), rfl⟩) _ hd
    · rw [faceType_of_mem h hM (List.getElem_mem (hlen j.1)) d hd, ← hty]; exact j.2
  · intro j j' hjj'
    have := congrArg (fun x => x.1.1) hjj'
    exact Subtype.ext (Fin.ext (by simpa using this))
  · rintro ⟨⟨i, hi⟩, d, hd, hnot, hty'⟩
    cases i with
    | zero =>
      exfalso
      apply hnot
      rw [kmap_isOuter_iff h]
      simpa [cycles] using hd
    | succ i =>
      have hi' : i < s.faces.length := by simpa [cycles] using hi
      have hdi : d.1 ∈ faceCycle s.faces[i] := by simpa [cycles] using hd
      have hj : i < s.faceTypes.length := by simpa [KState.faceTypes] using hi'
      refine ⟨⟨⟨i, hj⟩, ?_⟩, rfl⟩
      show s.faceTypes[i]'hj = (a, b)
      rw [hty ⟨i, hj⟩, ← hty', faceType_of_mem h hM (List.getElem_mem hi') d hdi]

end Cor26

end BipolarBusemann

end
