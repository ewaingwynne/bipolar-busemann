module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.EmbDef

/-!
# Stage embedding across starts: the right boundary of a new face (packet LL-B1)

`rbd S x i` is the `i`-th edge (from the west, `i ≤ x`) of the right boundary of the face created by
`S.stepFace x y`: the new missing lower-left edges first, then the consumed edges of `UL`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The `i`-th edge of the right boundary of the face created by `S.stepFace x y`. -/
def rbd (S : KState) (x i : ℕ) : ℕ :=
  if i < fm S x then S.E.length + i else (S.UL.drop (fj S x)).getD (i - fm S x) 0

theorem fm_add (k x : ℕ) (hk : 0 < k) : faceM k x + (k - faceJ k x) = x + 1 := by
  unfold faceM faceJ
  omega

theorem faceJ_pos_iff {k x : ℕ} (hk : 0 < k) : 0 < faceJ k x → faceM k x = 0 := by
  unfold faceM faceJ
  intro h
  omega

theorem fm_le_x (k x : ℕ) : faceM k x ≤ x := by
  unfold faceM; omega

/-- Arithmetic of the comparison of two face steps on UL-lengths `k ≤ K = ℓ + k`. -/
theorem face_arith {k ℓ : ℕ} (hk : 0 < k) (x : ℕ) :
    faceM (ℓ + k) x ≤ faceM k x ∧
    faceJ (ℓ + k) x + (faceM k x - faceM (ℓ + k) x) = ℓ + faceJ k x ∧
    faceJ k x < k ∧ faceJ (ℓ + k) x < ℓ + k := by
  unfold faceM faceJ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem drop_UL_lt {S : KState} (hS : Inv S) {j e : ℕ} (he : e ∈ S.UL.drop j) : e < S.E.length :=
  hS.wf.lt e (by simp [List.mem_of_mem_drop he])

theorem rbd_length_eq (S : KState) (hS : Inv S) (x : ℕ) :
    fm S x + (S.UL.length - fj S x) = x + 1 :=
  fm_add _ x (List.length_pos_iff.mpr hS.wf.ne)

/-- The right boundary as a list. -/
theorem rbd_list (S : KState) (hS : Inv S) (x : ℕ) :
    (List.range (fm S x)).map (fun i => S.E.length + i) ++ S.UL.drop (fj S x) =
      (List.range (x + 1)).map (rbd S x) := by
  have hlen := rbd_length_eq S hS x
  apply List.ext_getElem?
  intro i
  by_cases hi : i < fm S x
  · rw [List.getElem?_append_left (by simpa using hi)]
    have hx : i < x + 1 := by have := fm_le_x S.UL.length x; unfold fm at hi; omega
    rw [List.getElem?_map, List.getElem?_range hi, List.getElem?_map, List.getElem?_range hx]
    simp [rbd, hi]
  · rw [List.getElem?_append_right (by simpa using hi)]
    simp only [List.length_map, List.length_range]
    by_cases hi2 : i < x + 1
    · have : i - fm S x < (S.UL.drop (fj S x)).length := by simp; omega
      rw [List.getElem?_eq_getElem this]
      simp [rbd, hi, hi2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    · have : (S.UL.drop (fj S x)).length ≤ i - fm S x := by simp; omega
      rw [List.getElem?_eq_none this]
      simp [hi2]

theorem rbd_lt_new (S : KState) (hS : Inv S) (x : ℕ) {i : ℕ} (hi : i < x + 1) :
    rbd S x i < S.E.length + fm S x := by
  have hlen := rbd_length_eq S hS x
  unfold rbd
  split_ifs with h
  · omega
  · have : i - fm S x < (S.UL.drop (fj S x)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    simp only [Option.getD_some]
    have := drop_UL_lt hS (List.getElem_mem this)
    omega

theorem rbd_old (S : KState) (hS : Inv S) (x : ℕ) {i : ℕ} (hi : i < x + 1) (hm : fm S x ≤ i) :
    rbd S x i < S.E.length ∧ rbd S x i ∈ S.UL.drop (fj S x) := by
  have hlen := rbd_length_eq S hS x
  unfold rbd
  rw [if_neg (by omega)]
  have : i - fm S x < (S.UL.drop (fj S x)).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  simp only [Option.getD_some]
  have hm' := List.getElem_mem this
  exact ⟨drop_UL_lt hS hm', hm'⟩

/-- Consecutive edges of a forward path are consecutive at the vertices. -/
theorem FW.chain_succ {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) (i : ℕ)
    (hi : i + 1 < l.length) : (s.edge l[i]).head = (s.edge l[i + 1]).tail := by
  have := Walk.step h i (by simpa using hi)
  simp only [List.getElem_map, vt_fwd, en_fwd] at this
  exact this.symm

theorem FW.chain_zero {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) (hl : 0 < l.length) :
    (s.edge l[0]).tail = a := by
  cases l with
  | nil => simp at hl
  | cons e l => rw [FW_cons_iff] at h; simpa using h.1

/-- The consecutive-edge property of the right boundary in the stepped state. -/
theorem rbd_chain (S : KState) (hS : Good S) (x y : ℕ) {i : ℕ} (hi : i + 1 < x + 1) :
    ((S.stepFace x y).edge (rbd S x i)).head = ((S.stepFace x y).edge (rbd S x (i + 1))).tail := by
  have hI := hS.inv
  have hlen := rbd_length_eq S hI x
  obtain ⟨hfw, hne⟩ := face_drop_fw hI hS.geo x
  by_cases h1 : i + 1 < fm S x
  · rw [show rbd S x i = S.E.length + i by simp [rbd]; omega,
      show rbd S x (i + 1) = S.E.length + (i + 1) by simp [rbd, h1],
      face_nR S x y (by omega), face_nR S x y h1]
    simp only [h1, if_true]
    omega
  · by_cases h2 : i + 1 = fm S x
    · have hrb : rbd S x (i + 1) = (S.UL.drop (fj S x))[0]'(List.length_pos_iff.mpr hne) := by
        simp [rbd, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.length_pos_iff.mpr hne)]
      rw [show rbd S x i = S.E.length + i by simp [rbd]; omega, hrb, face_nR S x y (by omega)]
      have hold := face_old S x y (f := (S.UL.drop (fj S x))[0]'(List.length_pos_iff.mpr hne))
        (drop_UL_lt hI (List.getElem_mem (List.length_pos_iff.mpr hne)))
      rw [hold]
      have hz := FW.chain_zero hfw (List.length_pos_iff.mpr hne)
      simp only [h2, lt_self_iff_false, ite_false]
      exact hz.symm
    · have hge : fm S x ≤ i := by omega
      have hi' : i - fm S x + 1 < (S.UL.drop (fj S x)).length := by simp; omega
      have hrb1 : rbd S x i = (S.UL.drop (fj S x))[i - fm S x]'(by omega) := by
        simp [rbd, show ¬ i < fm S x by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i - fm S x < (S.UL.drop (fj S x)).length by omega)]
      have hrb2 : rbd S x (i + 1) = (S.UL.drop (fj S x))[i - fm S x + 1]'hi' := by
        simp [rbd, show ¬ i + 1 < fm S x by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi', show i + 1 - fm S x = i - fm S x + 1 by omega]
      have hm1 := drop_UL_lt hI (List.getElem_mem (show i - fm S x < (S.UL.drop (fj S x)).length by omega))
      have hm2 := drop_UL_lt hI (List.getElem_mem hi')
      rw [hrb1, hrb2, face_old S x y hm1, face_old S x y hm2]
      exact FW.chain_succ hfw _ hi'

theorem rbd_tail0 (S : KState) (hS : Good S) (x y : ℕ) :
    ((S.stepFace x y).edge (rbd S x 0)).tail = if 0 < fm S x then S.nv else fu S x := by
  have hI := hS.inv
  obtain ⟨hfw, hne⟩ := face_drop_fw hI hS.geo x
  by_cases h : 0 < fm S x
  · rw [show rbd S x 0 = S.E.length + 0 by simp [rbd, h], face_nR S x y h]
    simp [h]
  · have hz := FW.chain_zero hfw (List.length_pos_iff.mpr hne)
    have hrb : rbd S x 0 = (S.UL.drop (fj S x))[0]'(List.length_pos_iff.mpr hne) := by
      simp [rbd, h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.length_pos_iff.mpr hne)]
    rw [hrb, face_old S x y (drop_UL_lt hI (List.getElem_mem (List.length_pos_iff.mpr hne)))]
    rw [if_neg h]
    exact hz

end KState

end BipolarBusemann

end
