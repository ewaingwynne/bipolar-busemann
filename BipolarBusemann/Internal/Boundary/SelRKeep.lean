module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelRStep
public import BipolarBusemann.Internal.Transport.RuleFace

/-!
# Lemma 2.13, boundaries: the right selector (KR), preservation and creation of `RQ`
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem lam_not_outer {s : KState} (hs : Inv s) (x y : ℕ) :
    2 * (s.E.length + fm s x) + 1 ∉ (s.stepFace x y).outerCycle := by
  rw [mem_outerCycle_iff]
  rintro (⟨a, _, h⟩ | ⟨a, _, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩)
  · omega
  · omega
  · rw [stepFace_LR] at ha
    have := hs.wf.lr_lt a ha
    omega
  · rw [stepFace_LL, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨i, hi, hia⟩ | ha
    · have := List.mem_range.mp hi
      omega
    · have := hs.wf.ll_lt a ha
      omega

theorem RQ.step {s : KState} {v e : ℕ} (hs : Good s) (h : RQ s v e) (t : Step) :
    RQ (s.step t) v e := by
  have hloc := Loc.step hs t
  have hlt : e < (s.step t).E.length := hloc.lt e h.lt
  have hpres := hloc.pres e h.lt h.pres
  have htl : ((s.step t).edge e).tail = v := by
    have := hloc.tail e h.lt
    simpa [h.tl] using this
  have hd1 : 2 * e + 1 < 2 * s.E.length := by have := h.lt; omega
  obtain ⟨hno', hphi⟩ := phi_stable hs t hd1 h.nout
  have hv : v ∉ urV s := by rw [← h.tl]; exact hs.inv.snk_pres e h.lt h.pres
  refine ⟨hlt, hpres, htl, hno', ?_, ?_⟩
  · obtain ⟨z, hz⟩ := h.corner
    exact ⟨z, by rw [hphi]; exact hz⟩
  intro d hd hp hvd hne
  by_cases hold : d < 2 * s.E.length
  · have hvt : s.vt d = v := by rw [← vt_step hs t hold]; exact hvd
    by_cases hps : s.presentFwd d = true
    · exact isRightOut_false_step hs t hold hps (h.others d hold hps hvt hne)
    · exfalso
      obtain ⟨hev, hdd⟩ := (presentFwd_iff hd).mp hp
      have hf : d / 2 < s.E.length := by omega
      have hmiss : (s.edge (d / 2)).missing ≠ false := by
        intro hm; apply hps; rw [presentFwd_iff hold]; exact ⟨hev, hm⟩
      have hne' : ((s.step t).edge (d / 2)).missing ≠ (s.edge (d / 2)).missing := by
        rw [hdd]; intro hh; exact hmiss hh.symm
      obtain ⟨-, hhead⟩ := step_missing_old hs.inv t hf hne'
      have hmem : d / 2 ∈ s.UR := List.mem_of_mem_head? hhead
      have h1 : s.vt d = (s.edge (d / 2)).tail := by simp [vt, hev]
      exact hv (by rw [← hvt, h1]; exact Inv.tail_mem_urV hs.inv hmem)
  · have hge : s.E.length ≤ d / 2 := by omega
    have hlt' : d / 2 < (s.step t).E.length := by omega
    obtain ⟨hev, hdd⟩ := (presentFwd_iff hd).mp hp
    have hact := step_new_present_active hs.inv t hge hlt' hdd
    have hvt' : (s.step t).vt d = ((s.step t).edge (d / 2)).tail := by simp [vt, hev]
    cases t with
    | east =>
      cases hUR : s.UR with
      | nil =>
        exfalso
        have ha : (s.step Step.east).active = s.E.length := active_stepEast_nil hUR
        have hE := (stepEast_nil_fields s hUR).1
        have hfe : d / 2 = s.E.length := by rw [hact, ha]
        have : ((s.step Step.east).edge (d / 2)).tail = (s.edge s.active).head := by
          rw [hfe]
          show (s.stepEast.edge s.E.length).tail = _
          simp [edge_def, hE]
        apply hv
        rw [← hvd, hvt', this]
        simp [urV]
      | cons e0 UR' =>
        exfalso
        have ha : (s.step Step.east).active = e0 := active_stepEast_cons hUR
        have : e0 < s.E.length := hs.inv.wf.lt e0 (by simp [hUR])
        omega
    | face x y =>
      have ha : (s.step (Step.face x y)).active = s.E.length + fm s x := active_stepFace s x y
      have hfe : d / 2 = s.E.length + fm s x := by rw [hact, ha]
      have hlam := face_lam s x y
      by_cases hm : 0 < fm s x
      · exfalso
        have : ((s.step (Step.face x y)).edge (d / 2)).tail = s.nv := by
          rw [hfe]
          show ((s.stepFace x y).edge _).tail = _
          rw [hlam]; simp [faceLam, hm]
        have h2 : s.nv = v := by rw [← hvd, hvt', this]
        have := (hs.inv.wf.edge_lt h.lt).1
        rw [h.tl] at this
        omega
      · have hm0 : fm s x = 0 := by omega
        have hdeq : d = 2 * (s.E.length + fm s x) := by omega
        have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.inv.wf.ne
        have hj : fj s x < s.UL.length := faceJ_lt x hk
        have hu : s.UL[fj s x]? = some s.UL[fj s x] := List.getElem?_eq_getElem hj
        have hphi1 := rl_stepFace_phi?_lam1 hs.inv x y hm0 hu
        have hulE : s.UL[fj s x] < s.E.length := hs.inv.wf.ul_lt _ (List.getElem_mem _)
        have hulP : (s.edge s.UL[fj s x]).missing = false := hs.inv.wf.ul _ (List.getElem_mem _)
        have hpu : (s.step (Step.face x y)).presentFwd (2 * s.UL[fj s x]) = true := by
          have h0 : s.presentFwd (2 * s.UL[fj s x]) = true := by
            rw [presentFwd_iff (by omega)]
            refine ⟨by omega, ?_⟩
            have : 2 * s.UL[fj s x] / 2 = s.UL[fj s x] := by omega
            rw [this]; exact hulP
          exact presentFwd_step hs _ (by omega) h0
        show (s.stepFace x y).isRightOut d = false
        unfold KState.isRightOut
        have hp' : (s.stepFace x y).presentFwd d = true := hp
        rw [hp', hdeq, xor1_even]
        have hrn : (s.stepFace x y).rightNb (2 * (s.E.length + fm s x)) = some (2 * s.UL[fj s x]) := by
          unfold rightNb; rw [xor1_even]; exact hphi1
        rw [hrn]
        have hpu' : (s.stepFace x y).presentFwd (2 * s.UL[fj s x]) = true := hpu
        have hnn := lam_not_outer hs.inv x y
        have hneq : ((2 * s.UL[fj s x] : ℕ) == 2 * (s.E.length + fm s x)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp [hnn, hneq, hpu']

end KState

end BipolarBusemann

end
