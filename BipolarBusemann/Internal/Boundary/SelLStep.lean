module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLCorner
public import BipolarBusemann.Internal.Boundary.SelRKeep
public import BipolarBusemann.Frozen.KMSW.KState_leftIn
public import BipolarBusemann.Frozen.KMSW.KState_isLeftIn
public import BipolarBusemann.Frozen.KMSW.KState_inDarts

/-!
# Lemma 2.13, boundaries: the left selector at the vertices of `UL` (packet IN3, KL, steps)

`LQ s u g`: `g` is a present edge into `u`, `u` is not on `urV` (so no later present edge enters `u`),
and every other present in-dart at `u` is not `isLeftIn`.  It persists under every step.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem mem_inDarts {s : KState} {v d : ℕ} :
    d ∈ s.inDarts v ↔ d < 2 * s.E.length ∧ s.presentBwd d = true ∧ s.vt d = v := by
  unfold inDarts
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hd, hp, hv⟩
    exact ⟨hd, hp, by rw [dartVtx_eq hd] at hv; exact Option.some.inj hv⟩
  · rintro ⟨hd, hp, hv⟩
    exact ⟨hd, hp, by rw [dartVtx_eq hd, hv]⟩

theorem inDarts_nodup (s : KState) (v : ℕ) : (s.inDarts v).Nodup :=
  (List.nodup_range).filter _

theorem nv_step_le {s : KState} (t : Step) : s.nv ≤ (s.step t).nv := by
  cases t with
  | east =>
    show s.nv ≤ s.stepEast.nv
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.2.1]; omega
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.2.1]
  | face x y =>
    show s.nv ≤ (s.stepFace x y).nv
    rw [stepFace_nv]; omega

theorem isLeftIn_false_step {s : KState} (hs : Good s) (t : Step) {d : ℕ}
    (hd : d < 2 * s.E.length) (hp : s.presentBwd d = true) (h : s.isLeftIn d = false) :
    (s.step t).isLeftIn d = false := by
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  unfold isLeftIn at h ⊢
  rw [hp] at h
  simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨hno, hm⟩ := h
  obtain ⟨n, hn, hnlt⟩ := phi_some_of_not_outer hs hd1
  have hrn : s.rightNb d = some n := hn
  rw [hrn] at hm
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false'] at hm
  obtain ⟨hnd, hpn⟩ := hm
  obtain ⟨hno', hphi⟩ := phi_stable hs t hd1 hno
  have hrn' : (s.step t).rightNb d = some n := by
    unfold rightNb; rw [hphi]; exact hn
  rw [presentBwd_step hs t hd hp, hrn']
  simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨hno', ?_⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false']
  exact ⟨hnd, presentBwd_step hs t hnlt hpn⟩

theorem urV_step {s : KState} (hs : Good s) (t : Step) {x : ℕ} (hx : x ∈ urV (s.step t)) :
    x ∈ urV s ∨ s.nv ≤ x := by
  have hw := hs.inv.wf
  cases t with
  | east =>
    cases hUR : s.UR with
    | nil =>
      right
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
      have h1 : (s.stepEast.edge s.stepEast.active).head = s.nv := by
        rw [active_stepEast_nil hUR]; simp [edge_def, hE]
      change x ∈ urV s.stepEast at hx
      simp only [urV, hUR', List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [h1] at hx; omega
    | cons e0 UR' =>
      left
      obtain ⟨hth, -, -, -⟩ := stepEast_cons_edge hw hUR
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e0 UR' hUR
      change x ∈ urV s.stepEast at hx
      simp only [urV, hUR', List.mem_cons, List.mem_map, active_stepEast_cons hUR] at hx
      rcases hx with hx | ⟨f, hf, hx⟩
      · rw [(hth e0).2] at hx
        rw [hx]; exact Inv.head_mem_urV (s := s) (by rw [hUR]; simp)
      · rw [(hth f).2] at hx
        rw [← hx]; exact Inv.head_mem_urV (s := s) (by rw [hUR]; simp [hf])
  | face a b =>
    change x ∈ urV (s.stepFace a b) at hx
    have hft : ft s ∈ urV s := by simp [ft, urV]
    simp only [urV, active_stepFace, stepFace_UR, List.mem_cons, List.mem_map, List.mem_append,
      List.mem_range] at hx
    rcases hx with hx | ⟨f, hf, hx⟩
    · have hlam := face_lam s a b
      rw [hlam] at hx
      simp only [faceLam] at hx
      by_cases hb : 0 < b
      · right; simp only [hb, if_true] at hx; omega
      · left; simp only [hb, if_false] at hx; rw [hx]; exact hft
    · rcases hf with ⟨i, hi, rfl⟩ | hf
      · have hm := face_mR s a b hi
        rw [hm] at hx
        by_cases hib : i + 1 < b
        · right; simp only [hib, if_true] at hx; omega
        · left; simp only [hib, if_false] at hx; rw [← hx]; exact hft
      · left
        have hflt := hw.ur_lt f hf
        rw [face_old s a b hflt] at hx
        rw [← hx]; exact Inv.head_mem_urV hf

end KState

end BipolarBusemann

end
