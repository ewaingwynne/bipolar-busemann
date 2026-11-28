module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.EmbFace

/-!
# Half-plane dictionary: the face step of the stage embedding, with the vertex map exposed (packet BH1)

A copy of the proof of `KState.Emb.stepFace` whose conclusion also records the vertex map `ψ'`: it is
unchanged on old vertices, the `m = fm s x` new lower-left chain vertices go to the tails of the
right-boundary edges `rbd S x i` of the new face of the larger stage, and the `y` new upper-right
vertices go to the new vertices of the larger stage.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem Emb.stepFaceV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Emb s S π ψ)
    (x y : ℕ) :
    ∃ π' ψ', Emb (s.stepFace x y) (S.stepFace x y) π' ψ' ∧ (∀ e < s.E.length, π' e = π e) ∧
      (∀ v < s.nv, ψ' v = ψ v) ∧
      (∀ i < fm s x, ψ' (s.nv + i) = ((S.stepFace x y).edge (rbd S x i)).tail) ∧
      (∀ i, ψ' (s.nv + fm s x + i) = S.nv + fm S x + i) ∧
      (∀ i < fm s x, π' (s.E.length + i) = rbd S x i) ∧
      (∀ i, π' (s.E.length + fm s x + i) = S.E.length + fm S x + i) := by
  have hI := hs.inv
  have hw := hI.wf
  have hW := hS.inv.wf
  obtain ⟨P, hP⟩ := h.ul
  obtain ⟨Q, hQ⟩ := h.ur
  obtain ⟨F, hF⟩ := h.faces
  have hact := h.active_eq hw
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hSlen : S.UL.length = P.length + s.UL.length := by rw [hP]; simp
  obtain ⟨hMm, hJ, hjk, hJK⟩ := face_arith (ℓ := P.length) hk x
  have hMm' : fm S x ≤ fm s x := by unfold fm; rw [hSlen]; exact hMm
  have hJ' : fj S x + (fm s x - fm S x) = P.length + fj s x := by
    unfold fm fj; rw [hSlen]; exact hJ
  have hjk' : fj s x < s.UL.length := hjk
  have hlenS := rbd_length_eq S hS.inv x
  have hlens := rbd_length_eq s hI x
  set n := s.E.length with hn
  set N := S.E.length with hN
  set m := fm s x with hm
  set M := fm S x with hM
  set j := fj s x with hj
  set J := fj S x with hJdef
  -- positional correspondence of the consumed edges
  have hR2 : ∀ i, j + i < s.UL.length → rbd S x (m + i) = π (s.UL.getD (j + i) 0) := by
    intro i hi
    have h1 : ¬ (m + i < M) := by omega
    have h2 : (S.UL.drop J).getD (m + i - M) 0 = S.UL.getD (J + (m + i - M)) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have h3 : J + (m + i - M) = P.length + (j + i) := by omega
    have h4 : S.UL.getD (P.length + (j + i)) 0 = π (s.UL.getD (j + i) 0) := by
      rw [hP, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    unfold rbd
    rw [if_neg h1, h2, h3, h4]
  have hRf_lt : ∀ i, i < x + 1 → rbd S x i < N + M := fun i hi => rbd_lt_new S hS.inv x hi
  have hlt_s : ∀ e ∈ s.UL, e < n := fun e he => hw.lt e (by simp [he])
  have hlt_ur : ∀ e ∈ s.UR, e < n := fun e he => hw.lt e (by simp [he])
  have hfaces_lt : ∀ rl ∈ s.faces, ∀ e ∈ rl.1 ++ rl.2, e < n :=
    fun rl hrl => WfP.face_lt hw hrl
  have hmx : m ≤ x := fm_le_x _ _
  -- the new maps
  let π' : ℕ → ℕ := fun e => if e < n then π e else if e < n + m then rbd S x (e - n)
    else e - (n + m) + (N + M)
  let ψ' : ℕ → ℕ := fun v => if v < s.nv then ψ v else if v < s.nv + m then
    ((S.stepFace x y).edge (rbd S x (v - s.nv))).tail else v - (s.nv + m) + (S.nv + M)
  have hπ_old : ∀ e < n, π' e = π e := fun e he => by simp [π', he]
  have hπ_nR : ∀ i < m, π' (n + i) = rbd S x i := fun i hi => by
    simp [π', show ¬ n + i < n by omega, show n + i < n + m by omega]
  have hπ_new : ∀ i, π' (n + m + i) = N + M + i := fun i => by
    simp [π', show ¬ n + m + i < n by omega, show ¬ n + m + i < n + m by omega]
    try omega
  have hψ_old : ∀ v < s.nv, ψ' v = ψ v := fun v hv => by simp [ψ', hv]
  have hψ_nR : ∀ i < m, ψ' (s.nv + i) = ((S.stepFace x y).edge (rbd S x i)).tail := fun i hi => by
    simp [ψ', show ¬ s.nv + i < s.nv by omega, show s.nv + i < s.nv + m by omega]
  have hψ_new : ∀ i, ψ' (s.nv + m + i) = S.nv + M + i := fun i => by
    simp [ψ', show ¬ s.nv + m + i < s.nv by omega, show ¬ s.nv + m + i < s.nv + m by omega]
    try omega
  have hlen' := face_len s x y
  have hlenS' := face_len S x y
  have hvlt : ∀ e < n, (s.edge e).tail < s.nv ∧ (s.edge e).head < s.nv := fun e he => hw.edge_lt he
  have hu_lt : fu s x < s.nv := by
    rw [fu_eq_getD]; exact (hvlt _ (hlt_s _ (getD_mem_of_lt hjk'))).1
  have hold_s : ∀ e < n, (s.stepFace x y).edge e = s.edge e := fun e he => face_old s x y he
  have hold_S : ∀ e < N, (S.stepFace x y).edge e = S.edge e := fun e he => face_old S x y he
  -- the consumed edge
  have hc_lt : s.UL.getD j 0 < n := hlt_s _ (getD_mem_of_lt hjk')
  have hRm : rbd S x m = π (s.UL.getD j 0) := by simpa using hR2 0 (by omega)
  have hψu : ψ' (fu s x) = ((S.stepFace x y).edge (rbd S x m)).tail := by
    rw [hψ_old _ hu_lt, fu_eq_getD, hRm, hold_S _ (h.lt _ hc_lt), h.tail _ hc_lt]
  have htold : ψ' (ft s) = ft S := by
    have h1 := (hvlt _ (hw.lt s.active (by simp [hw.active_mem]))).2
    unfold ft
    rw [hψ_old _ h1, ← h.head _ (hw.lt s.active (by simp [hw.active_mem])), ← hact]
  -- edge records of the new edges, in terms of `n, m, y`
  have hnR : ∀ i < m, (s.stepFace x y).edge (n + i) =
      ⟨s.nv + i, if i + 1 < m then s.nv + i + 1 else fu s x, true⟩ := fun i hi => face_nR s x y hi
  have hlamS : (s.stepFace x y).edge (n + m) =
      ⟨if 0 < m then s.nv else fu s x, if 0 < y then s.nv + m else ft s, false⟩ := face_lam s x y
  have hmRs : ∀ i < y, (s.stepFace x y).edge (n + m + 1 + i) =
      ⟨s.nv + m + i, if i + 1 < y then s.nv + m + i + 1 else ft s, true⟩ :=
    fun i hi => face_mR s x y hi
  have hlamSS : (S.stepFace x y).edge (N + M) =
      ⟨if 0 < M then S.nv else fu S x, if 0 < y then S.nv + M else ft S, false⟩ := face_lam S x y
  have hmRS : ∀ i < y, (S.stepFace x y).edge (N + M + 1 + i) =
      ⟨S.nv + M + i, if i + 1 < y then S.nv + M + i + 1 else ft S, true⟩ :=
    fun i hi => face_mR S x y hi
  have hchain : ∀ i, i + 1 < x + 1 → ((S.stepFace x y).edge (rbd S x i)).head =
      ((S.stepFace x y).edge (rbd S x (i + 1))).tail := fun i hi => rbd_chain S hS x y hi
  have htail0 := rbd_tail0 S hS x y
  -- the left boundary vertex of the new lam
  have hlam_tail : ψ' (if 0 < m then s.nv else fu s x) = if 0 < M then S.nv else fu S x := by
    rw [← htail0]
    by_cases hm0 : 0 < m
    · rw [if_pos hm0]
      have := hψ_nR 0 hm0
      simpa using this
    · rw [if_neg hm0, hψu]
      have : m = 0 := by omega
      rw [this] at hRm ⊢
  have hπlam : π' (n + m) = N + M := by simpa using hπ_new 0
  have hπ_mR : ∀ i, π' (n + m + 1 + i) = N + M + 1 + i := fun i => by
    rw [show n + m + 1 + i = n + m + (1 + i) by omega, hπ_new]; omega
  have hlen'' : (s.stepFace x y).E.length = n + m + 1 + y := hlen'
  have hlenS'' : (S.stepFace x y).E.length = N + M + 1 + y := hlenS'
  refine ⟨π', ψ', ⟨?ul, ?ur, ?faces, ?lt, ?tail, ?head, ?pres⟩, hπ_old, hψ_old, hψ_nR, hψ_new, hπ_nR, hπ_new⟩
  case ul =>
    rw [stepFace_UL, stepFace_UL, List.map_append]
    have hmap : (s.UL.take j).map π' = (s.UL.take j).map π :=
      map_congr_lt hπ_old (fun e he => hlt_s e (List.mem_of_mem_take he))
    rw [hmap]
    show ∃ P', S.UL.take J ++ [N + M] = P' ++ ((s.UL.take j).map π ++ [π' (n + m)])
    rw [hπlam]
    by_cases hj0 : j = 0
    · refine ⟨S.UL.take J, ?_⟩
      simp [hj0]
    · have hjpos : 0 < faceJ s.UL.length x := Nat.pos_of_ne_zero hj0
      have hm0 : m = 0 := faceJ_pos_iff hk hjpos
      have hM0 : M = 0 := by omega
      have hJe : J = P.length + j := by omega
      refine ⟨P, ?_⟩
      rw [hJe, hP, List.take_append, List.take_of_length_le (by omega)]
      simp [List.map_take, Nat.add_sub_cancel_left]
  case ur =>
    rw [stepFace_UR, stepFace_UR, List.map_append, List.map_map, hQ]
    refine ⟨Q, ?_⟩
    have : (List.range y).map (π' ∘ fun i => n + m + 1 + i) =
        (List.range y).map (fun i => N + M + 1 + i) := by
      apply List.map_congr_left; intro i hi
      simp only [Function.comp]
      rw [show n + m + 1 + i = n + m + (1 + i) by omega, hπ_new]; omega
    rw [this, map_congr_lt hπ_old hlt_ur]
    simp only [List.append_assoc]
    rfl
  case faces =>
    rw [stepFace_faces, stepFace_faces, hF, List.map_append, mapFace_congr hπ_old hfaces_lt]
    refine ⟨F, ?_⟩
    show F ++ List.map (mapFace π) s.faces ++ [((List.range M).map (fun i => N + i) ++ S.UL.drop J,
      (N + M) :: (List.range y).map (fun i => N + M + 1 + i))] =
      F ++ (List.map (mapFace π) s.faces ++ List.map (mapFace π')
        [((List.range m).map (fun i => n + i) ++ s.UL.drop j,
          (n + m) :: (List.range y).map (fun i => n + m + 1 + i))])
    have hright : ((List.range m).map (fun i => n + i) ++ s.UL.drop j).map π' =
        (List.range (x + 1)).map (rbd S x) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      by_cases hi : i < m
      · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_range hi,
          List.getElem?_map, List.getElem?_range (by omega)]
        simp [hπ_nR i hi]
      · rw [List.getElem?_append_right (by simpa using hi)]
        simp only [List.length_map, List.length_range]
        by_cases hi2 : i < x + 1
        · have hi3 : i - m < (s.UL.drop j).length := by simp; omega
          rw [List.getElem?_eq_getElem hi3, List.getElem?_map, List.getElem?_range hi2]
          have hmem := List.getElem_mem hi3
          have hlt := hlt_s _ (List.mem_of_mem_drop hmem)
          simp only [Option.map_some, Option.some.injEq]
          rw [hπ_old _ hlt]
          have := hR2 (i - m) (by omega)
          rw [show m + (i - m) = i by omega] at this
          rw [this]
          congr 1
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem hi3,
            show j + (i - m) < s.UL.length by omega]
        · have hi3 : (s.UL.drop j).length ≤ i - m := by simp; omega
          rw [List.getElem?_eq_none hi3, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
          simp
    have hleft : ((n + m) :: (List.range y).map (fun i => n + m + 1 + i)).map π' =
        (N + M) :: (List.range y).map (fun i => N + M + 1 + i) := by
      simp only [List.map_cons, List.map_map, hπlam]
      congr 1
      apply List.map_congr_left; intro i hi
      simp only [Function.comp]
      rw [show n + m + 1 + i = n + m + (1 + i) by omega, hπ_new]; omega
    simp only [List.map_singleton, mapFace]
    rw [hright, hleft]
    have := rbd_list S hS.inv x
    rw [show (List.range M).map (fun i => N + i) ++ S.UL.drop J = (List.range (x + 1)).map (rbd S x) from this,
      List.append_assoc]
  case lt =>
    intro e he
    show π' e < (S.stepFace x y).E.length
    rw [hlenS'']
    rw [hlen''] at he
    by_cases h1 : e < n
    · rw [hπ_old e h1]; have := h.lt e h1; omega
    · by_cases h2 : e < n + m
      · obtain ⟨i, rfl⟩ : ∃ i, e = n + i := ⟨e - n, by omega⟩
        rw [hπ_nR i (by omega)]
        have := hRf_lt i (by omega); omega
      · obtain ⟨i, rfl⟩ : ∃ i, e = n + m + i := ⟨e - (n + m), by omega⟩
        rw [hπ_new i]; omega
  case tail =>
    intro e he
    rw [hlen''] at he
    by_cases h1 : e < n
    · rw [hπ_old e h1, hold_S _ (h.lt e h1), hold_s e h1, h.tail e h1, hψ_old _ (hvlt e h1).1]
    · by_cases h2 : e < n + m
      · obtain ⟨i, rfl⟩ : ∃ i, e = n + i := ⟨e - n, by omega⟩
        rw [hπ_nR i (by omega), hnR i (by omega)]
        exact (hψ_nR i (by omega)).symm
      · by_cases h3 : e = n + m
        · subst h3
          rw [hπlam, hlamS, hlamSS]
          exact hlam_tail.symm
        · obtain ⟨i, rfl⟩ : ∃ i, e = n + m + 1 + i := ⟨e - (n + m + 1), by omega⟩
          have hi : i < y := by omega
          rw [hπ_mR i, hmRs i hi, hmRS i hi]
          exact (hψ_new i).symm
  case head =>
    intro e he
    rw [hlen''] at he
    by_cases h1 : e < n
    · rw [hπ_old e h1, hold_S _ (h.lt e h1), hold_s e h1, h.head e h1, hψ_old _ (hvlt e h1).2]
    · by_cases h2 : e < n + m
      · obtain ⟨i, rfl⟩ : ∃ i, e = n + i := ⟨e - n, by omega⟩
        rw [hπ_nR i (by omega), hnR i (by omega)]
        show ((S.stepFace x y).edge (rbd S x i)).head =
          ψ' (if i + 1 < m then s.nv + i + 1 else fu s x)
        by_cases h4 : i + 1 < m
        · rw [if_pos h4, hchain i (by omega), show s.nv + i + 1 = s.nv + (i + 1) by omega,
            hψ_nR (i + 1) h4]
        · have h5 : i + 1 = m := by omega
          rw [if_neg h4, hchain i (by omega), h5, hψu]
      · by_cases h3 : e = n + m
        · subst h3
          rw [hπlam, hlamS, hlamSS]
          show (if 0 < y then S.nv + M else ft S) = ψ' (if 0 < y then s.nv + m else ft s)
          by_cases hy : 0 < y
          · rw [if_pos hy, if_pos hy]; simpa using (hψ_new 0).symm
          · rw [if_neg hy, if_neg hy]; exact htold.symm
        · obtain ⟨i, rfl⟩ : ∃ i, e = n + m + 1 + i := ⟨e - (n + m + 1), by omega⟩
          have hi : i < y := by omega
          rw [hπ_mR i, hmRs i hi, hmRS i hi]
          show (if i + 1 < y then S.nv + M + i + 1 else ft S) =
            ψ' (if i + 1 < y then s.nv + m + i + 1 else ft s)
          by_cases h4 : i + 1 < y
          · rw [if_pos h4, if_pos h4]; exact (hψ_new (i + 1)).symm
          · rw [if_neg h4, if_neg h4]; exact htold.symm
  case pres =>
    intro e he hm
    rw [hlen''] at he
    by_cases h1 : e < n
    · rw [hπ_old e h1, hold_S _ (h.lt e h1)]
      rw [hold_s e h1] at hm
      exact h.pres e h1 hm
    · by_cases h2 : e < n + m
      · obtain ⟨i, rfl⟩ : ∃ i, e = n + i := ⟨e - n, by omega⟩
        rw [hnR i (by omega)] at hm
        simp at hm
      · by_cases h3 : e = n + m
        · subst h3
          rw [hπlam, hlamSS]
        · obtain ⟨i, rfl⟩ : ∃ i, e = n + m + 1 + i := ⟨e - (n + m + 1), by omega⟩
          rw [hmRs i (by omega)] at hm
          simp at hm

end KState

end BipolarBusemann

end
