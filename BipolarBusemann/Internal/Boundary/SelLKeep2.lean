module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLKeep

/-!
# Lemma 2.13, boundaries: the left selector (KL), the invariant `LQ` and its persistence (packet IN3)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

structure LQ (s : KState) (u g : ℕ) : Prop where
  lt : g < s.E.length
  pres : (s.edge g).missing = false
  hd : (s.edge g).head = u
  nu : u ∉ urV s
  lnv : u < s.nv
  lg : (g ∈ s.UL ∧ g ≠ s.active) ∨
    (2 * g ∉ s.outerCycle ∧ ∃ n, n % 2 = 0 ∧ s.phi? (2 * g) = some n)
  others : ∀ d, d < 2 * s.E.length → s.presentBwd d = true → s.vt d = u → d ≠ 2 * g + 1 →
    s.isLeftIn d = false

theorem LQ.isLeftIn {s : KState} {u g : ℕ} (h : LQ s u g) : s.isLeftIn (2 * g + 1) = true := by
  have hlt : 2 * g + 1 < 2 * s.E.length := by have := h.lt; omega
  have hp : s.presentBwd (2 * g + 1) = true := by
    rw [presentBwd_iff hlt]
    refine ⟨by omega, ?_⟩
    have : (2 * g + 1) / 2 = g := by omega
    rw [this]; exact h.pres
  unfold KState.isLeftIn
  rw [hp, xor1_odd]
  rcases h.lg with ⟨hg, -⟩ | ⟨-, n, hn, hphi⟩
  · have : 2 * g ∈ s.outerCycle := mem_outerCycle_iff.mpr (Or.inl ⟨g, hg, rfl⟩)
    simp [this]
  · have hrn : s.rightNb (2 * g + 1) = some n := by
      unfold rightNb; rw [xor1_odd]; exact hphi
    rw [hrn]
    have h2 : s.presentBwd n = false := by unfold presentBwd; simp [hn]
    simp [h2]

theorem LQ.leftIn {s : KState} {u g : ℕ} (h : LQ s u g) : s.leftIn u = some g := by
  have hlt : 2 * g + 1 < 2 * s.E.length := by have := h.lt; omega
  have hp : s.presentBwd (2 * g + 1) = true := by
    rw [presentBwd_iff hlt]
    refine ⟨by omega, ?_⟩
    have : (2 * g + 1) / 2 = g := by omega
    rw [this]; exact h.pres
  have hmem : 2 * g + 1 ∈ (s.inDarts u).filter s.isLeftIn := by
    rw [List.mem_filter]
    refine ⟨mem_inDarts.mpr ⟨hlt, hp, ?_⟩, h.isLeftIn⟩
    rw [vt_bwd]; exact h.hd
  have hall : ∀ b ∈ (s.inDarts u).filter s.isLeftIn, b = 2 * g + 1 := by
    intro b hb
    rw [List.mem_filter] at hb
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨hl, hpb, hvb⟩ := mem_inDarts.mp hb1
    by_contra hne
    have := h.others b hl hpb hvb hne
    rw [this] at hb2; exact absurd hb2 (by simp)
  have hnd : ((s.inDarts u).filter s.isLeftIn).Nodup := (inDarts_nodup s u).filter _
  have : (s.inDarts u).filter s.isLeftIn = [2 * g + 1] := by
    generalize (s.inDarts u).filter s.isLeftIn = l at hmem hall hnd
    rcases l with _ | ⟨x, t⟩
    · simp at hmem
    · have hx := hall x (by simp)
      rcases t with _ | ⟨y, t'⟩
      · simp [hx]
      · have hy := hall y (by simp)
        exact absurd (by simp [hx, hy]) (List.nodup_cons.mp hnd).1
  unfold KState.leftIn
  rw [this]
  have : (2 * g + 1) / 2 = g := by omega
  simp [this]

theorem LQ.step {s : KState} {u g : ℕ} (hs : Good s) (h : LQ s u g) (t : Step) :
    LQ (s.step t) u g := by
  have hloc := Loc.step hs t
  have hw := hs.inv.wf
  have hlt : g < (s.step t).E.length := hloc.lt g h.lt
  have hpres := hloc.pres g h.lt h.pres
  have hhd : ((s.step t).edge g).head = u := by
    have := hloc.head g h.lt
    simpa [h.hd] using this
  have hnu : u ∉ urV (s.step t) := by
    intro hx
    rcases urV_step hs t hx with h1 | h1
    · exact h.nu h1
    · have := h.lnv; omega
  have hlnv : u < (s.step t).nv := lt_of_lt_of_le h.lnv (nv_step_le t)
  have hg2 : 2 * g < 2 * s.E.length := by have := h.lt; omega
  refine ⟨hlt, hpres, hhd, hnu, hlnv, ?_, ?_⟩
  · -- lg
    rcases h.lg with ⟨hgU, hga⟩ | ⟨hno, n, hn, hphi⟩
    · cases t with
      | east =>
        cases hUR : s.UR with
        | nil =>
          obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
          left
          have ha : (s.step Step.east).active = s.E.length := active_stepEast_nil hUR
          refine ⟨?_, ?_⟩
          · show g ∈ s.stepEast.UL
            rw [hUL]; exact List.mem_append_left _ hgU
          · rw [ha]; have := h.lt; omega
        | cons e0 UR' =>
          obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e0 UR' hUR
          left
          have ha : (s.step Step.east).active = e0 := active_stepEast_cons hUR
          refine ⟨?_, ?_⟩
          · show g ∈ s.stepEast.UL
            rw [hUL]; exact List.mem_append_left _ hgU
          · rw [ha]
            intro hge
            have h1 := hw.ur e0 (by rw [hUR]; simp)
            rw [← hge, h.pres] at h1
            exact absurd h1 (by simp)
      | face x y =>
        have ha : (s.step (Step.face x y)).active = s.E.length + fm s x := active_stepFace s x y
        have hUL' : (s.stepFace x y).UL = s.UL.take (fj s x) ++ [s.E.length + fm s x] :=
          stepFace_UL s x y
        have hsplit : g ∈ s.UL.take (fj s x) ∨ g ∈ s.UL.drop (fj s x) := by
          rw [← List.mem_append, List.take_append_drop]; exact hgU
        rcases hsplit with hT | hD
        · left
          refine ⟨?_, ?_⟩
          · show g ∈ (s.stepFace x y).UL
            rw [hUL']; exact List.mem_append_left _ hT
          · rw [ha]; have := h.lt; omega
        · right
          obtain ⟨g2, h1, h2⟩ := face_next_even hs x y hD hga
          exact ⟨h2, 2 * g2, by omega, h1⟩
    · right
      obtain ⟨h1, h2⟩ := phi_stable hs t hg2 hno
      exact ⟨h1, n, hn, by rw [h2]; exact hphi⟩
  · -- others
    intro d hd hp hvd hne
    by_cases hold : d < 2 * s.E.length
    · have hvt : s.vt d = u := by rw [← vt_step hs t hold]; exact hvd
      by_cases hps : s.presentBwd d = true
      · exact isLeftIn_false_step hs t hold hps (h.others d hold hps hvt hne)
      · exfalso
        obtain ⟨hodd, hdd⟩ := (presentBwd_iff hd).mp hp
        have hf : d / 2 < s.E.length := by omega
        have hmiss : (s.edge (d / 2)).missing ≠ false := by
          intro hm; apply hps; rw [presentBwd_iff hold]; exact ⟨hodd, hm⟩
        have hne' : ((s.step t).edge (d / 2)).missing ≠ (s.edge (d / 2)).missing := by
          rw [hdd]; intro hh; exact hmiss hh.symm
        obtain ⟨-, hhead⟩ := step_missing_old hs.inv t hf hne'
        have hmem : d / 2 ∈ s.UR := List.mem_of_mem_head? hhead
        have h1 : s.vt d = (s.edge (d / 2)).head := by simp [vt, hodd]
        exact h.nu (by rw [← hvt, h1]; exact Inv.head_mem_urV hmem)
    · exfalso
      have hge : s.E.length ≤ d / 2 := by omega
      have hlt' : d / 2 < (s.step t).E.length := by omega
      obtain ⟨hodd, hdd⟩ := (presentBwd_iff hd).mp hp
      have hact := step_new_present_active hs.inv t hge hlt' hdd
      have hvt' : (s.step t).vt d = ((s.step t).edge (d / 2)).head := by simp [vt, hodd]
      apply hnu
      rw [← hvd, hvt', hact]
      simp [urV]

end KState

end BipolarBusemann

end
