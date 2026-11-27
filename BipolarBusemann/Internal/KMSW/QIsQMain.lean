module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QIsQ

/-!
# Invariant I9, main theorem (packet K4a)

`isQ_kmapQ`: for a good state with `QExtra`, `kmapQ s` satisfies `QMap.IsQ`; `isQ_kmapQ_runSteps` is the
invariant along runs of the procedure.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

theorem outerCycle_nodup' (h : Good s) : s.outerCycle.Nodup := by
  have h1 : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  simp only [cycles, List.flatten_cons] at h1
  exact (List.nodup_append.mp h1).1

theorem outerList_val (h : Good s) : (kmapQ s h).outerList.map Fin.val = s.outerCycle := by
  have hw := h.inv.wf
  have hα : ∀ e, e < s.E.length →
      ((kmapQ s h).B.toCombinatorialMap.edgeInv (dartOf h (2 * e))).1 = 2 * e + 1 := by
    intro e he
    rw [kmapQ_edgeInv, dartOf_val h (by omega), xor1_even]
  have hf : ∀ l : List ℕ, (∀ e ∈ l, e < s.E.length) →
      (fwdList h l).map Fin.val = l.map (2 * ·) := by
    intro l hl
    unfold fwdList
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply]
    rw [dartOf_val h (by have := hl e he; omega)]
  have hb : ∀ l : List ℕ, (∀ e ∈ l, e < s.E.length) →
      ((fwdList h l).reverse.map (kmapQ s h).B.toCombinatorialMap.edgeInv).map Fin.val =
        l.reverse.map (2 * · + 1) := by
    intro l hl
    unfold fwdList
    rw [← List.map_reverse, List.map_map, List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply]
    rw [hα e (hl e (List.mem_reverse.mp he))]
  unfold QMap.outerList KState.outerCycle
  simp only [List.map_append, kmapQ_UL, kmapQ_UR, kmapQ_LR, kmapQ_LL]
  rw [hf _ hw.ul_lt, hf _ hw.ur_lt, hb _ hw.lr_lt, hb _ hw.ll_lt]

theorem isCycleList_outer (h : Good s) :
    QMap.IsCycleList (kmapQ s h).B.toCombinatorialMap.faceSucc (kmapQ s h).outerList := by
  have hval := outerList_val h
  have hnd := outerCycle_nodup' h
  have hcn : (kmapQ s h).outerList.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hval]; exact hnd
  refine ⟨?_, hcn, ?_⟩
  · intro hnil
    have : s.outerCycle = [] := by rw [← hval, hnil]; rfl
    have := active_dart_mem h
    simp_all
  · intro i hi
    set l' := (kmapQ s h).outerList with hl'
    have hlen : l'.length = s.outerCycle.length := by rw [← hval]; simp
    have hmem : ∀ j (hj : j < l'.length), (l'[j]).1 ∈ s.outerCycle := by
      intro j hj
      have e := getElem_of_map_eq hval j hj
      rw [e]
      exact List.getElem_mem _
    apply Fin.ext
    have e1 : ((kmapQ s h).B.toCombinatorialMap.faceSucc l'[i]).1 =
        CycPart.nxt s.outerCycle (l'[i]).1 := by
      rw [kmapQ_toCM, kmapCM_faceSucc]
      exact CycPart.phiPerm_val h.perm (outerCycle_mem_cycles s) _ (hmem i hi)
    rw [e1]
    have e2 := getElem_of_map_eq hval i hi
    have e3 := getElem_of_map_eq hval ((i + 1) % l'.length) (Nat.mod_lt _ (by omega))
    rw [e3]
    simp only [hlen]
    have := CycPart.nxt_getElem hnd (i := i) (by omega)
    rw [show (l'[i]).1 = s.outerCycle[i] from e2, this]

theorem LL_nodup' (h : Good s) : s.LL.Nodup := by
  have h2 := outerCycle_nodup' h
  simp only [outerCycle, List.nodup_append] at h2
  obtain ⟨_, h4, _⟩ := h2
  have := List.Nodup.of_map _ h4
  exact List.nodup_reverse.mp this

theorem nodup_fwdList (h : Good s) {l : List ℕ} (hl : ∀ e ∈ l, e < s.E.length) (hn : l.Nodup) :
    (fwdList h l).Nodup := by
  apply List.Nodup.map_on _ hn
  intro x hx y hy hxy
  have := congrArg Fin.val hxy
  rw [dartOf_val h (by have := hl x hx; omega), dartOf_val h (by have := hl y hy; omega)] at this
  omega

theorem headD_UL_lt (h : Good s) : s.UL.headD 0 < s.E.length := by
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil h.inv.wf.ne
  have := h.inv.wf.ul_lt c (by simp [hl])
  simpa [hl] using this

theorem isQ_kmapQ (h : Good s) (hq : QExtra s) : (kmapQ s h).IsQ := by
  have hi := h.inv
  have hw := hi.wf
  have hdis := hi.ur_ss
  have hURnd : (s.UR.map (fun e => (s.edge e).tail)).Nodup := by
    rw [hi.ur_chain]; exact hi.ur_nodup.sublist (List.dropLast_sublist _)
  have hLLnd : (s.LL.map (fun e => (s.edge e).head)).Nodup := by
    have := hq.ssnd
    rw [ssV_eq, List.nodup_cons] at this
    exact this.2
  refine
    { noMissing := fun d hd => hd
      planar := kmap_isPlanar h
      acyclic := kmapB_isAcyclic h hq
      source := ?_
      sink := ?_
      fwd := ?_
      ul_ne := ?_
      lr_ne := ?_
      outer_cycle := isCycleList_outer h
      outer_mem := ?_
      disj := ?_
      miss_iff := ?_
      p3_ur := ?_
      p3_ll := ?_ }
  · -- the source
    have hcl := headD_UL_lt h
    have hv : s.vt (dartOf h (2 * s.UL.headD 0)).1 = a0 s := by
      rw [dartOf_val h (by omega), vt_fwd]; rfl
    refine ⟨dartTailVertex (kmapB s h) (dartOf h (2 * s.UL.headD 0)), ?_, ?_, ?_⟩
    · show FaceShape.IsSrc (kmapB s h) _
      rw [isSrc_iff]
      intro e he heq
      rw [hv] at heq
      exact head_ne_a0 h hq he heq
    · intro w hw0
      induction w using Quotient.inductionOn with
      | _ z =>
        have hz := (isSrc_iff h z).mp hw0
        have : s.vt z.1 = a0 s := by
          by_contra hne
          obtain ⟨e, he, he'⟩ := hq.inc _ (h.vt_lt z) hne
          exact hz e he he'
        exact (mk_eq_iff h).mpr (by rw [this, hv])
    · intro d hd
      simp only [kmapQ_UL, fwdList, List.head?_map, Option.map_eq_some_iff] at hd
      obtain ⟨e', he', rfl⟩ := hd
      have : s.UL.headD 0 = e' := by simp [List.headD_eq_head?_getD, he']
      rw [this]
      rfl
  · -- the sink
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (s.UL ++ s.UR).getLast? = some ℓ :=
      ⟨_, List.getLast?_eq_getLast_of_ne_nil (List.append_ne_nil_of_left_ne_nil hw.ne _)⟩
    obtain ⟨a0', t1, t2, b, h1, h2, h3, h4⟩ := h.geo.ex
    have hne : s.UL ++ s.UR ≠ [] := List.append_ne_nil_of_left_ne_nil hw.ne _
    have hfw : s.FW a0' (s.UL ++ s.UR) t2 := FW_append_iff.mpr ⟨t1, h1, h2⟩
    have hℓt : (s.edge ℓ).head = tz s := by
      have := FW.head_last hfw hne
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at hℓ
      have hℓ' : (s.UL ++ s.UR).getLast hne = ℓ := Option.some.inj hℓ
      rw [hℓ'] at this
      rw [this]
      exact (tz_eq_t2 hi ⟨a0', h1⟩ h2).symm
    have hℓl : ℓ < s.E.length := by
      have := List.mem_of_getLast? hℓ
      rcases List.mem_append.mp this with h5 | h5
      · exact hw.ul_lt ℓ h5
      · exact hw.ur_lt ℓ h5
    have hv : s.vt ((kmapB s h).toCombinatorialMap.edgeInv (dartOf h (2 * ℓ))).1 = tz s := by
      rw [vt_alpha_even h (by rw [dartOf_val h (by omega)]; omega), dartOf_val h (by omega)]
      simp only [Nat.mul_div_cancel_left ℓ (by omega : 0 < 2)]
      exact hℓt
    refine ⟨dartHeadVertex (kmapB s h) (dartOf h (2 * ℓ)), ?_, ?_, ?_⟩
    · show FaceShape.IsSnk (kmapB s h) (dartTailVertex (kmapB s h)
        ((kmapB s h).toCombinatorialMap.edgeInv (dartOf h (2 * ℓ))))
      rw [isSnk_iff]
      intro e he heq
      rw [hv] at heq
      exact tail_ne_tz h he heq
    · intro w hw0
      induction w using Quotient.inductionOn with
      | _ z =>
        have hz := (isSnk_iff h z).mp hw0
        have : s.vt z.1 = tz s := by
          by_contra hne'
          obtain ⟨e, he, he'⟩ := hq.out _ (h.vt_lt z) hne'
          exact hz e he he'
        exact (mk_eq_iff h).mpr (by rw [this, hv])
    · intro d hd
      have hd' : (fwdList h (s.UL ++ s.UR)).getLast? = some d := by
        simpa [fwdList, List.map_append] using hd
      simp only [fwdList, List.getLast?_map, Option.map_eq_some_iff] at hd'
      obtain ⟨e', he', rfl⟩ := hd'
      rw [hℓ] at he'
      rw [Option.some.inj he']
      rfl
  · -- orientation
    intro d hd
    show d.1 % 2 = 0
    simp only [List.mem_append, kmapQ_UL, kmapQ_UR, kmapQ_LR, kmapQ_LL] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · exact ((mem_fwdList h hw.ul_lt d).mp hd).1
    · exact ((mem_fwdList h hw.ur_lt d).mp hd).1
    · exact ((mem_fwdList h hw.lr_lt d).mp hd).1
    · exact ((mem_fwdList h hw.ll_lt d).mp hd).1
  · simp [fwdList, hw.ne]
  · simp [fwdList, hi.lrne]
  · -- the marked dart lies on the outer face
    have hm := active_dart_mem h
    rw [← outerList_val h] at hm
    obtain ⟨d, hd, hd2⟩ := List.mem_map.mp hm
    have : d = (kmapQ s h).B.outer := Fin.ext hd2
    rw [← this]; exact hd
  · -- disjointness
    constructor
    · rw [kmapQ_UR, kmapQ_LL, List.nodup_append]
      refine ⟨nodup_fwdList h hw.ur_lt hw.ur_nodup, nodup_fwdList h hw.ll_lt (LL_nodup' h), ?_⟩
      intro d hd1 d' hd2 hdd
      subst hdd
      have h1 := ((mem_fwdList h hw.ur_lt d).mp hd1).2
      have h2 := ((mem_fwdList h hw.ll_lt d).mp hd2).2
      exact hi.disj _ h1 h2
    · intro d hd
      simp only [List.mem_append, kmapQ_UR, kmapQ_LL, kmapQ_UL, kmapQ_LR] at hd ⊢
      have hmiss : (s.edge (d.1 / 2)).missing = true := by
        rcases hd with hd | hd
        · exact hw.ur _ ((mem_fwdList h hw.ur_lt d).mp hd).2
        · exact hw.ll _ ((mem_fwdList h hw.ll_lt d).mp hd).2
      constructor
      · intro hu
        have := hw.ul _ ((mem_fwdList h hw.ul_lt d).mp hu).2
        rw [hmiss] at this; exact absurd this (by simp)
      · intro hu
        have := hw.lr _ ((mem_fwdList h hw.lr_lt d).mp hu).2
        rw [hmiss] at this; exact absurd this (by simp)
  · -- the missing set
    intro d
    rw [kmapQ_miss, kmap_missing_iff h]
    rw [kmapQ_UR, kmapQ_LL, mem_fwdList_edgeInv h hw.ur_lt, mem_fwdList_edgeInv h hw.ll_lt,
      mem_fwdList h hw.ur_lt, mem_fwdList h hw.ll_lt]
    rcases Nat.mod_two_eq_zero_or_one d.1 with h0 | h1
    · simp [h0]
    · simp [h1]
  · -- (P3), upper right
    intro d hd e het hmk
    have hd' := (mem_fwdList h hw.ur_lt d).mp hd
    have het' : e.1 % 2 = 0 := het
    have hv := (mk_eq_iff h).mp hmk
    rw [vt_fwd_dart h het', vt_fwd_dart h hd'.1] at hv
    have hel : e.1 / 2 < s.E.length := by have := e.2; omega
    have hcd : d.1 / 2 < s.E.length := hw.ur_lt _ hd'.2
    have : e.1 / 2 = d.1 / 2 := by
      rcases edge_cls h hel with hm | hu | hl
      · exact absurd (hv ▸ hi.tail_mem_urV hd'.2) (hi.snk_pres _ hel hm)
      · exact List.inj_on_of_nodup_map hURnd hu hd'.2 hv
      · exact absurd (hi.src_ll _ hl).1 (by rw [hv]; exact hdis _ (hi.tail_mem_urV hd'.2))
    exact Fin.ext (by omega)
  · -- (P3), lower left
    intro d hd e het hmk
    have hd' := (mem_fwdList h hw.ll_lt d).mp hd
    have het' : e.1 % 2 = 0 := het
    have hv := (mk_eq_iff h).mp hmk
    replace hv : (s.edge (e.1 / 2)).head = (s.edge (d.1 / 2)).head :=
      (vt_alpha_even h het').symm.trans (hv.trans (vt_alpha_even h hd'.1))
    have hel : e.1 / 2 < s.E.length := by have := e.2; omega
    have hss := hi.src_ll _ hd'.2
    have : e.1 / 2 = d.1 / 2 := by
      rcases edge_cls h hel with hm | hu | hl
      · exact absurd (hv ▸ hss.2) (hi.src_pres _ hel hm)
      · exact absurd (hv ▸ hss.2) (hdis _ (Inv.head_mem_urV hu))
      · exact List.inj_on_of_nodup_map hLLnd hl hd'.2 hv
    exact Fin.ext (by omega)

end KState

end BipolarBusemann

end
