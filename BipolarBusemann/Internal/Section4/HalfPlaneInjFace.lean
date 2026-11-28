module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneInj

/-!
# Half-plane dictionary: the face step preserves `EmbV` (packet BH1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem nodup_getD_inj {l : List ℕ} (f : ℕ → ℕ) (hnd : (l.map f).Nodup) {i i' : ℕ}
    (hi : i < l.length) (hi' : i' < l.length) (h : f (l.getD i 0) = f (l.getD i' 0)) : i = i' := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at h
  have h1 := List.inj_on_of_nodup_map hnd (List.getElem_mem hi) (List.getElem_mem hi') h
  exact (List.Nodup.getElem_inj_iff (List.Nodup.of_map f hnd)).mp h1

theorem EmbV.stepFace {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : EmbV s S π ψ) (x y : ℕ) :
    ∃ π' ψ', EmbV (s.stepFace x y) (S.stepFace x y) π' ψ' ∧ ∀ e < s.E.length, π' e = π e := by
  have hw := hs.inv.wf
  have hW := hS.inv.wf
  obtain ⟨π', ψ', hE', hold, hψold, hψnR, hψnew, hπnR, hπnew⟩ := Emb.stepFaceV hs hS h.emb x y
  obtain ⟨P, hP⟩ := h.emb.ul
  obtain ⟨Q, hQ⟩ := h.emb.ur
  have hP0 := hP
  have hQ0 := hQ
  refine ⟨π', ψ', ?_, hold⟩
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hSlen : S.UL.length = P.length + s.UL.length := by rw [hP]; simp
  obtain ⟨hMm, hJ, hjk, hJK⟩ := face_arith (ℓ := P.length) hk x
  have hMm' : fm S x ≤ fm s x := by unfold fm; rw [hSlen]; exact hMm
  have hJ' : fj S x + (fm s x - fm S x) = P.length + fj s x := by
    unfold fm fj; rw [hSlen]; exact hJ
  have hlt_s : ∀ e ∈ s.UL, e < s.E.length := hw.ul_lt
  have hlt_ur : ∀ e ∈ s.UR, e < s.E.length := hw.ur_lt
  have hnv' : (s.stepFace x y).nv = s.nv + fm s x + y := stepFace_nv s x y
  have hNV' : (S.stepFace x y).nv = S.nv + fm S x + y := stepFace_nv S x y
  have hold_S : ∀ e < S.E.length, (S.stepFace x y).edge e = S.edge e :=
    fun e he => face_old S x y he
  have hact_s : (s.stepFace x y).active = s.E.length + fm s x := by
    rw [KState.active, stepFace_UL]; simp
  have hact_S : (S.stepFace x y).active = S.E.length + fm S x := by
    rw [KState.active, stepFace_UL]; simp
  have hs' : WfP (s.stepFace x y) := (hs.step (Step.face x y)).inv.wf
  have hπlam : π' (s.E.length + fm s x) = S.E.length + fm S x := by
    have := hE'.active_eq hs'
    rw [hact_s, hact_S] at this
    exact this.symm
  have hPUL : ∀ e ∈ P, e ∈ S.UL := fun e he => by rw [hP0]; simp [he]
  have hnd := hS.UL_tails_nodup
  have hndP : (P.map fun e => (S.edge e).tail).Nodup := by
    rw [hP0, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).1
  have htail_lt : ∀ e < S.E.length, (S.edge e).tail < S.nv := fun e he => (hW.edge_lt he).1
  have hhead_lt : ∀ e < S.E.length, (S.edge e).head < S.nv := fun e he => (hW.edge_lt he).2
  -- the new `P`
  have hPP : ∀ P', (S.stepFace x y).UL = P' ++ (s.stepFace x y).UL.map π' →
      P' = P.take (fj S x) := by
    intro P' hP'
    rw [stepFace_UL, stepFace_UL, List.map_append, List.map_singleton, hπlam,
      map_congr_lt hold (fun e he => hlt_s e (List.mem_of_mem_take he))] at hP'
    have h1 : S.UL.take (fj S x) = P' ++ (s.UL.take (fj s x)).map π := by
      rw [← List.append_assoc] at hP'
      exact List.append_cancel_right hP'
    by_cases hj0 : fj s x = 0
    · have h2 : P' = S.UL.take (fj S x) := by rw [h1, hj0]; simp
      rw [h2, hP0]
      exact List.take_append_of_le_length (by omega)
    · have hm0 : fm s x = 0 := faceJ_pos_iff hk (Nat.pos_of_ne_zero hj0)
      have hM0 : fm S x = 0 := by omega
      have hJe : fj S x = P.length + fj s x := by omega
      have h2 : S.UL.take (fj S x) = P ++ (s.UL.take (fj s x)).map π := by
        rw [hP0, hJe, List.take_append, List.take_of_length_le (by omega), List.map_take]
        congr 2
        omega
      rw [h2] at h1
      have h3 : P' = P := (List.append_cancel_right h1).symm
      rw [h3, hJe, List.take_of_length_le (by omega)]
  -- the new `Q`
  have hQQ : ∀ Q', (S.stepFace x y).UR = (s.stepFace x y).UR.map π' ++ Q' → Q' = Q := by
    intro Q' hQ'
    rw [stepFace_UR, stepFace_UR, List.map_append, map_congr_lt hold hlt_ur] at hQ'
    rw [hQ0] at hQ'
    have h1 : ((List.range y).map (fun i => S.E.length + fm S x + 1 + i)) ++
        (s.UR.map π ++ Q) =
        (((List.range y).map (fun i => s.E.length + fm s x + 1 + i)).map π' ++ s.UR.map π) ++ Q' := hQ'
    rw [List.append_assoc] at h1
    have := (List.append_inj h1 (by simp)).2
    exact (List.append_cancel_left this).symm
  -- the values of the new vertices
  have hdrop : 0 < fm s x → fj s x = 0 ∧ S.UL.drop (fj S x) = P.drop (fj S x) ++ s.UL.map π ∧
      (P.drop (fj S x)).length = fm s x - fm S x := by
    intro hm
    have hj0 : fj s x = 0 := by
      by_contra hne
      have := faceJ_pos_iff hk (Nat.pos_of_ne_zero hne)
      change fm s x = 0 at this
      omega
    have hJle : fj S x ≤ P.length := by omega
    refine ⟨hj0, ?_, ?_⟩
    · rw [hP0, List.drop_append_of_le_length hJle]
    · rw [List.length_drop]; omega
  have hchain : ∀ i < fm s x,
      (i < fm S x ∧ ψ' (s.nv + i) = S.nv + i ∧ π' (s.E.length + i) = S.E.length + i) ∨
      (fm S x ≤ i ∧ i - fm S x < (P.drop (fj S x)).length ∧
        ψ' (s.nv + i) = (S.edge ((P.drop (fj S x)).getD (i - fm S x) 0)).tail ∧
        π' (s.E.length + i) = (P.drop (fj S x)).getD (i - fm S x) 0) := by
    intro i hi
    have hψi := hψnR i hi
    have hπi := hπnR i hi
    by_cases hiM : i < fm S x
    · left
      refine ⟨hiM, ?_, ?_⟩
      · rw [hψi, rbd]; simp only [hiM, ite_true]; rw [face_nR S x y hiM]
      · rw [hπi, rbd]; simp only [hiM, ite_true]
    · right
      obtain ⟨hj0, hdr, hlen⟩ := hdrop (by omega)
      have hlt : i - fm S x < (P.drop (fj S x)).length := by omega
      have e1 : rbd S x i = (P.drop (fj S x)).getD (i - fm S x) 0 := by
        rw [rbd]; simp only [hiM, ite_false]; rw [hdr, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      refine ⟨by omega, hlt, ?_, by rw [hπi, e1]⟩
      rw [hψi, e1]
      have hmem : (P.drop (fj S x)).getD (i - fm S x) 0 ∈ P.drop (fj S x) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact List.getElem_mem hlt
      have hmemP : (P.drop (fj S x)).getD (i - fm S x) 0 ∈ P := List.mem_of_mem_drop hmem
      have hltN : (P.drop (fj S x)).getD (i - fm S x) 0 < S.E.length :=
        hW.ul_lt _ (hPUL _ hmemP)
      rw [hold_S _ hltN]
  have hBmem : ∀ k < (P.drop (fj S x)).length,
      (P.drop (fj S x)).getD k 0 ∈ P.drop (fj S x) := by
    intro k hk'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    exact List.getElem_mem hk'
  have hBP : ∀ k < (P.drop (fj S x)).length, (P.drop (fj S x)).getD k 0 ∈ P :=
    fun k hk' => List.mem_of_mem_drop (hBmem k hk')
  have hBN : ∀ k < (P.drop (fj S x)).length, (P.drop (fj S x)).getD k 0 < S.E.length :=
    fun k hk' => hW.ul_lt _ (hPUL _ (hBP k hk'))
  have hcls : ∀ v < s.nv + fm s x + y, v < s.nv ∨ (∃ i < fm s x, v = s.nv + i) ∨
      ∃ i < y, v = s.nv + fm s x + i := by
    intro v hv
    by_cases h1 : v < s.nv
    · exact Or.inl h1
    · by_cases h2 : v < s.nv + fm s x
      · exact Or.inr (Or.inl ⟨v - s.nv, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨v - (s.nv + fm s x), by omega, by omega⟩)
  have hoc : ∀ v < s.nv, ∀ i < fm s x, ψ' v ≠ ψ' (s.nv + i) := by
    intro v hv i hi
    rw [hψold v hv]
    rcases hchain i hi with ⟨hiM, he, -⟩ | ⟨hiM, hlt, he, -⟩
    · rw [he]; have := h.ltv v hv; omega
    · rw [he]
      exact h.p P hP0 _ (hBP _ hlt) v hv
  have hoy : ∀ v < s.nv, ∀ i < y, ψ' v ≠ ψ' (s.nv + fm s x + i) := by
    intro v hv i hi
    rw [hψold v hv, hψnew i]
    have := h.ltv v hv; omega
  have hcc : ∀ i i', i < fm s x → i' < fm s x → i ≠ i' →
      ψ' (s.nv + i) ≠ ψ' (s.nv + i') := by
    intro i i' hi hi' hne
    rcases hchain i hi with ⟨hiM, he, -⟩ | ⟨hiM, hlt, he, -⟩ <;>
      rcases hchain i' hi' with ⟨hiM', he', -⟩ | ⟨hiM', hlt', he', -⟩
    · rw [he, he']; omega
    · rw [he, he']
      have := htail_lt _ (hBN _ hlt'); omega
    · rw [he, he']
      have := htail_lt _ (hBN _ hlt); omega
    · rw [he, he']
      intro heq
      have := nodup_getD_inj (fun e => (S.edge e).tail)
        (List.Nodup.sublist ((List.drop_sublist _ _).map _) hndP) hlt hlt' heq
      omega
  have hcy : ∀ i < fm s x, ∀ i' < y, ψ' (s.nv + i) ≠ ψ' (s.nv + fm s x + i') := by
    intro i hi i' hi'
    rw [hψnew i']
    rcases hchain i hi with ⟨hiM, he, -⟩ | ⟨hiM, hlt, he, -⟩
    · rw [he]; omega
    · rw [he]
      have := htail_lt _ (hBN _ hlt); omega
  refine ⟨hE', ?_, ?_, ?_, ?_, ?_⟩
  · -- inj
    intro u v hu hv huv
    rw [hnv'] at hu hv
    rcases hcls u hu with hu1 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hcls v hv with hv1 | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
    · rw [hψold u hu1, hψold v hv1] at huv
      exact h.inj u v hu1 hv1 huv
    · exact (hoc u hu1 i' hi' huv).elim
    · exact (hoy u hu1 i' hi' huv).elim
    · exact (hoc v hv1 i hi huv.symm).elim
    · by_contra hne
      exact hcc i i' hi hi' (fun h' => hne (by omega)) huv
    · exact (hcy i hi i' hi' huv).elim
    · exact (hoy v hv1 i hi huv.symm).elim
    · exact (hcy i' hi' i hi huv.symm).elim
    · have : i = i' := by rw [hψnew i, hψnew i'] at huv; omega
      omega
  · -- ltv
    intro v hv
    rw [hnv'] at hv
    rw [hNV']
    rcases hcls v hv with hv1 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [hψold v hv1]; have := h.ltv v hv1; omega
    · rcases hchain i hi with ⟨hiM, he, -⟩ | ⟨hiM, hlt, he, -⟩
      · rw [he]; omega
      · rw [he]; have := htail_lt _ (hBN _ hlt); omega
    · rw [hψnew i]; omega
  · -- q
    intro Q' hQ' e he v hv
    have hQeq := hQQ Q' hQ'
    subst hQeq
    rw [hnv'] at hv
    have heUR : e ∈ S.UR := by rw [hQ0]; simp [he]
    have heN : e < S.E.length := hW.ur_lt e heUR
    rw [hold_S e heN]
    have hh := hhead_lt e heN
    rcases hcls v hv with hv1 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [hψold v hv1]; exact h.q Q' hQ0 e he v hv1
    · rcases hchain i hi with ⟨hiM, he', -⟩ | ⟨hiM, hlt, he', -⟩
      · rw [he']; omega
      · rw [he']
        intro heq
        have hbU := hPUL _ (hBP _ hlt)
        exact hS.tail_notMem_urV (hBN _ hlt) (by simpa using hW.ul _ hbU)
          (heq ▸ urV_mem_head heUR)
    · rw [hψnew i]; omega
  · -- p
    intro P' hP' e he v hv
    have hPe := hPP P' hP'
    subst hPe
    rw [hnv'] at hv
    have heP : e ∈ P := List.mem_of_mem_take he
    have heN : e < S.E.length := hW.ul_lt e (hPUL e heP)
    rw [hold_S e heN]
    have hh := htail_lt e heN
    rcases hcls v hv with hv1 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [hψold v hv1]; exact h.p P hP0 e heP v hv1
    · rcases hchain i hi with ⟨hiM, he', -⟩ | ⟨hiM, hlt, he', -⟩
      · rw [he']; omega
      · rw [he']
        intro heq
        have hnd2 := hndP
        rw [← List.take_append_drop (fj S x) P, List.map_append, List.nodup_append] at hnd2
        exact hnd2.2.2 _ (List.mem_map.mpr ⟨e, he, rfl⟩) _
          (List.mem_map.mpr ⟨_, hBmem _ hlt, rfl⟩) heq.symm
    · rw [hψnew i]; omega
  · -- einj
    have hlenS' : (s.stepFace x y).E.length = s.E.length + fm s x + 1 + y := face_len s x y
    have hold_lt : ∀ e < s.E.length, π' e < S.E.length := fun e he => by
      rw [hold e he]; exact h.emb.lt e he
    have hold_ne : ∀ e < s.E.length, ∀ b ∈ P, π' e ≠ b := by
      intro e he b hb heq
      rw [hold e he] at heq
      have := h.emb.tail e he
      rw [heq] at this
      exact h.p P hP0 b hb _ (hw.edge_lt he).1 this.symm
    have hne : ∀ e e', e < e' → e' < s.E.length + fm s x + 1 + y → π' e ≠ π' e' := by
      intro e e' hee he'
      by_cases h1 : e < s.E.length
      · by_cases h2 : e' < s.E.length
        · rw [hold e h1, hold e' h2]
          exact fun h' => by have := h.einj e e' h1 h2 h'; omega
        · by_cases h3 : e' < s.E.length + fm s x
          · obtain ⟨i, hi, rfl⟩ : ∃ i < fm s x, e' = s.E.length + i :=
              ⟨e' - s.E.length, by omega, by omega⟩
            rcases hchain i hi with ⟨hiM, -, hπ⟩ | ⟨hiM, hlt, -, hπ⟩
            · rw [hπ]; have := hold_lt e h1; omega
            · rw [hπ]; exact hold_ne e h1 _ (hBP _ hlt)
          · obtain ⟨i, rfl⟩ : ∃ i, e' = s.E.length + fm s x + i := ⟨e' - (s.E.length + fm s x), by omega⟩
            rw [hπnew i]; have := hold_lt e h1; omega
      · by_cases h3 : e < s.E.length + fm s x
        · obtain ⟨i, hi, rfl⟩ : ∃ i < fm s x, e = s.E.length + i :=
            ⟨e - s.E.length, by omega, by omega⟩
          by_cases h4 : e' < s.E.length + fm s x
          · obtain ⟨i', hi', rfl⟩ : ∃ i' < fm s x, e' = s.E.length + i' :=
              ⟨e' - s.E.length, by omega, by omega⟩
            rcases hchain i hi with ⟨hiM, -, hπ⟩ | ⟨hiM, hlt, -, hπ⟩ <;>
              rcases hchain i' hi' with ⟨hiM', -, hπ'⟩ | ⟨hiM', hlt', -, hπ'⟩
            · rw [hπ, hπ']; omega
            · rw [hπ, hπ']; have := hBN _ hlt'; omega
            · rw [hπ, hπ']; have := hBN _ hlt; omega
            · rw [hπ, hπ']
              intro heq
              have := nodup_getD_inj (fun e => (S.edge e).tail)
                (List.Nodup.sublist ((List.drop_sublist _ _).map _) hndP) hlt hlt'
                (by rw [heq])
              omega
          · obtain ⟨i', rfl⟩ : ∃ i', e' = s.E.length + fm s x + i' := ⟨e' - (s.E.length + fm s x), by omega⟩
            rw [hπnew i']
            rcases hchain i hi with ⟨hiM, -, hπ⟩ | ⟨hiM, hlt, -, hπ⟩
            · rw [hπ]; omega
            · rw [hπ]; have := hBN _ hlt; omega
        · obtain ⟨i, rfl⟩ : ∃ i, e = s.E.length + fm s x + i := ⟨e - (s.E.length + fm s x), by omega⟩
          obtain ⟨i', rfl⟩ : ∃ i', e' = s.E.length + fm s x + i' := ⟨e' - (s.E.length + fm s x), by omega⟩
          rw [hπnew i, hπnew i']; omega
    intro e e' he he' hee
    rw [hlenS'] at he he'
    rcases lt_trichotomy e e' with hlt | rfl | hgt
    · exact absurd hee (hne e e' hlt he')
    · rfl
    · exact absurd hee.symm (hne e' e hgt he)

end KState

end BipolarBusemann

end
