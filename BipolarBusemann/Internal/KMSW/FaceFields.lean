module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Basic

/-!
# KMSW procedure: explicit normal form of `KState.stepFace`
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem getD_blk (c n z i : ℕ) :
    (((List.range n).map (c + ·)) ++ [z]).getD i 0 = if i < n then c + i else if i = n then z else 0 := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · by_cases h2 : i = n
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · have h3 : n + 1 ≤ i := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using by omega)]
      obtain ⟨t, ht⟩ : ∃ t, i - n = t + 1 := ⟨i - n - 1, by omega⟩
      simp [ht, h, h2]

/-- The record list of the new missing lower-left edges. -/
def faceNR (nv m u : ℕ) : List ERec :=
  (List.range m).map fun i => ⟨nv + i, if i + 1 < m then nv + i + 1 else u, true⟩

/-- The record of the new active edge. -/
def faceLam (nv m y u told : ℕ) : ERec :=
  ⟨if 0 < m then nv else u, if 0 < y then nv + m else told, false⟩

/-- The record list of the new missing upper-right edges. -/
def faceMR (nv1 y told : ℕ) : List ERec :=
  (List.range y).map fun i => ⟨nv1 + i, if i + 1 < y then nv1 + i + 1 else told, true⟩

/-- Start index of the consumed part of `UL`. -/
def faceJ (k x : ℕ) : ℕ := k - 1 - min (k - 1) x

/-- Number of new missing lower-left edges. -/
def faceM (k x : ℕ) : ℕ := x - min (k - 1) x

/-- Start index `j` of the consumed part of `UL` in `stepFace s x y`. -/
def fj (s : KState) (x : ℕ) : ℕ := faceJ s.UL.length x

/-- Number `m` of new missing lower-left edges in `stepFace s x y`. -/
def fm (s : KState) (x : ℕ) : ℕ := faceM s.UL.length x

/-- The old initial vertex `uOld` of the consumed part. -/
def fu (s : KState) (x : ℕ) : ℕ := (s.edge ((s.UL.drop (fj s x)).headD 0)).tail

/-- The terminal vertex of the old active edge. -/
def ft (s : KState) : ℕ := (s.edge s.active).head

/-- The vertex chain of `stepFace`. -/
def chainL (nv m u : ℕ) : List ℕ := (List.range m).map (nv + ·) ++ [u]

/-- The vertex list `ls` of `stepFace`. -/
def lsL (nv m y u told : ℕ) : List ℕ :=
  [(chainL nv m u).headD 0] ++ (List.range y).map (nv + m + ·) ++ [told]

theorem stepFace_core (E : List ERec) (nv m y u told : ℕ) :
    E ++ (List.range m).map (fun i => (⟨(chainL nv m u).getD i 0, (chainL nv m u).getD (i + 1) 0, true⟩ : ERec)) ++
      [(⟨(lsL nv m y u told).getD 0 0, (lsL nv m y u told).getD 1 0, false⟩ : ERec)] ++
      (List.range y).map (fun i => (⟨(lsL nv m y u told).getD (i + 1) 0, (lsL nv m y u told).getD (i + 2) 0, true⟩ : ERec)) =
    E ++ faceNR nv m u ++ [faceLam nv m y u told] ++ faceMR (nv + m) y told := by
  have hchain : ∀ i, (chainL nv m u).getD i 0 =
      if i < m then nv + i else if i = m then u else 0 := getD_blk _ _ _
  have hhead : (chainL nv m u).headD 0 = if 0 < m then nv else u := by
    rcases m with _ | m <;> simp [chainL, List.range_succ_eq_map]
  have hls : ∀ i, (lsL nv m y u told).getD i 0 = if i = 0 then (if 0 < m then nv else u) else
        (if i - 1 < y then nv + m + (i - 1) else if i - 1 = y then told else 0) := by
    intro i
    have : lsL nv m y u told
        = (if 0 < m then nv else u) :: (((List.range y).map (nv + m + ·)) ++ [told]) := by
      rw [lsL, hhead]; simp
    rw [this]
    rcases i with _ | i
    · simp
    · rw [List.getD_cons_succ, getD_blk]; simp
  have e1 : (List.range m).map (fun i => (⟨(chainL nv m u).getD i 0, (chainL nv m u).getD (i + 1) 0, true⟩ : ERec))
      = faceNR nv m u := by
    unfold faceNR
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hchain, hchain]
    simp only [ERec.mk.injEq, and_true]
    constructor
    · simp [hi']
    · split_ifs <;> first | rfl | omega
  have e2 : (List.range y).map (fun i => (⟨(lsL nv m y u told).getD (i + 1) 0, (lsL nv m y u told).getD (i + 2) 0, true⟩ : ERec))
      = faceMR (nv + m) y told := by
    unfold faceMR
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hls, hls]
    simp only [ERec.mk.injEq, and_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
      show i + 2 - 1 = i + 1 by omega]
    constructor
    · simp [hi']
    · split_ifs <;> first | rfl | omega
  have e3 : (⟨(lsL nv m y u told).getD 0 0, (lsL nv m y u told).getD 1 0, false⟩ : ERec) = faceLam nv m y u told := by
    unfold faceLam
    rw [hls, hls]
    simp only [ERec.mk.injEq, and_true]
    constructor
    · simp
    · by_cases hy : 0 < y
      · simp [hy]
      · have : y = 0 := by omega
        simp [this]
  rw [e1, e2, e3]

theorem stepFace_E (s : KState) (x y : ℕ) :
    (s.stepFace x y).E = s.E ++ faceNR s.nv (fm s x) (fu s x) ++
      [faceLam s.nv (fm s x) y (fu s x) (ft s)] ++ faceMR (s.nv + fm s x) y (ft s) := by
  simp only [stepFace, fm, fu, fj, ft, faceM, faceJ]
  exact stepFace_core _ _ _ _ _ _

theorem stepFace_UL (s : KState) (x y : ℕ) :
    (s.stepFace x y).UL = s.UL.take (fj s x) ++ [s.E.length + fm s x] := by
  simp only [stepFace, fm, fj, faceM, faceJ]

theorem stepFace_UR (s : KState) (x y : ℕ) :
    (s.stepFace x y).UR = (List.range y).map (fun i => s.E.length + fm s x + 1 + i) ++ s.UR := by
  simp only [stepFace, fm, faceM]

theorem stepFace_LR (s : KState) (x y : ℕ) : (s.stepFace x y).LR = s.LR := by
  simp only [stepFace]

theorem stepFace_LL (s : KState) (x y : ℕ) :
    (s.stepFace x y).LL = (List.range (fm s x)).map (fun i => s.E.length + i) ++ s.LL := by
  simp only [stepFace, fm, faceM]

theorem stepFace_nv (s : KState) (x y : ℕ) : (s.stepFace x y).nv = s.nv + fm s x + y := by
  simp only [stepFace, fm, faceM]

theorem stepFace_faces (s : KState) (x y : ℕ) :
    (s.stepFace x y).faces = s.faces ++ [((List.range (fm s x)).map (fun i => s.E.length + i) ++
      s.UL.drop (fj s x), (s.E.length + fm s x) ::
        (List.range y).map (fun i => s.E.length + fm s x + 1 + i))] := by
  simp only [stepFace, fm, fj, faceM, faceJ]

theorem blk_shift (c n z : ℕ) (h : 0 < n) :
    c :: (List.range n).map (fun i => if i + 1 < n then c + i + 1 else z) =
      (List.range n).map (c + ·) ++ [z] := by
  apply List.ext_getElem?
  intro i
  rcases i with _ | i
  · simp [List.getElem?_append_left, h]
  · by_cases hi : i + 1 < n
    · simp [List.getElem?_append_left, hi, List.getElem?_range, show i < n by omega]
      omega
    · by_cases hi2 : i + 1 = n
      · subst hi2
        simp [List.getElem?_append_right]
      · have : n + 1 ≤ i + 1 := by omega
        simp [List.getElem?_append_right, hi, List.getElem?_range, show ¬ i < n by omega]

theorem faceJ_lt {k : ℕ} (x : ℕ) (hk : 0 < k) : faceJ k x < k := by
  unfold faceJ; omega

theorem faceM_pos {k x : ℕ} (h : 0 < faceM k x) : faceJ k x = 0 := by
  unfold faceM faceJ at *; omega

theorem cnt_ids (c n a : ℕ) :
    (((List.range n).map (fun i => c + i)).map (2 * ·)).count a +
      (((List.range n).map (fun i => c + i)).map (fun z => 2 * z + 1)).count a =
    if 2 * c ≤ a ∧ a < 2 * c + 2 * n then 1 else 0 := by
  have n1 : (((List.range n).map (fun i => c + i)).map (2 * ·)).Nodup := by
    apply List.Nodup.map (fun a b hab => by simpa using hab)
    exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  have n2 : (((List.range n).map (fun i => c + i)).map (fun z => 2 * z + 1)).Nodup := by
    apply List.Nodup.map (fun a b hab => by simpa using hab)
    exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  rw [List.Nodup.count n1, List.Nodup.count n2]
  have e1 : a ∈ ((List.range n).map (fun i => c + i)).map (2 * ·) ↔
      (a % 2 = 0 ∧ 2 * c ≤ a ∧ a < 2 * c + 2 * n) := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨c + (a / 2 - c), ⟨a / 2 - c, by omega, rfl⟩, by omega⟩
  have e2 : a ∈ ((List.range n).map (fun i => c + i)).map (fun z => 2 * z + 1) ↔
      (a % 2 = 1 ∧ 2 * c ≤ a ∧ a < 2 * c + 2 * n) := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨c + (a / 2 - c), ⟨a / 2 - c, by omega, rfl⟩, by omega⟩
  simp only [e1, e2]
  split_ifs <;> omega

theorem cnt_range (c n a : ℕ) :
    ((List.range n).map (fun i => c + i)).count a = if c ≤ a ∧ a < c + n then 1 else 0 := by
  have n1 : ((List.range n).map (fun i => c + i)).Nodup :=
    List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  rw [List.Nodup.count n1]
  have : a ∈ (List.range n).map (fun i => c + i) ↔ (c ≤ a ∧ a < c + n) := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨a - c, by omega, by omega⟩
  simp only [this]

end KState

end BipolarBusemann

end
