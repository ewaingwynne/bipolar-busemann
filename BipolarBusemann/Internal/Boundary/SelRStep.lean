module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleStage
public import BipolarBusemann.Internal.Infinite.StageSel
public import BipolarBusemann.Frozen.KMSW.KState_presentBwd

/-!
# Lemma 2.13, boundaries: the right selector at the vertices of `UR` (packet IN3, KR, one step)

`RQ s v e` is the invariant "`e` is a present edge with tail `v` whose reverse dart is followed on its
face by a reverse dart (so the face on the right of `e` is not an outgoing dart and `2 e` is
`isRightOut`), and every other present outgoing dart at `v` is not `isRightOut`".  It is created when
the edge `e = UR.head` is popped by an east step (`RQ.activate`) and preserved by every later step
(`RQ.step`).  It implies `s.rightOut v = some e`.

Only three facts about the states are used: `phi` is stable on darts that are not on the outer cycle
(`Loc.phi_transport`), a present edge has its tail outside `urV` (`snk_pres`), and the face created by
a face step with `fm = 0` has `phi (2 lam + 1) = 2 u` for a present `UL` edge `u`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem phi_stable {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length)
    (hno : d ∉ s.outerCycle) :
    d ∉ (s.step t).outerCycle ∧ (s.step t).phi? d = s.phi? d := by
  obtain ⟨_, h2, h3, _⟩ := Loc.phi_transport hs (hs.step t) (Loc.step hs t) hd hno
  rw [pD_id] at h2 h3
  exact ⟨h2, by rw [h3]; cases s.phi? d <;> simp [pD_id]⟩

theorem phi_some_of_not_outer {s : KState} (hs : Good s) {d : ℕ} (hd : d < 2 * s.E.length) :
    ∃ n, s.phi? d = some n ∧ n < 2 * s.E.length :=
  ⟨_, phi?_eq hs ⟨d, hd⟩, (phiOf hs ⟨d, hd⟩).2⟩

theorem presentFwd_step {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length)
    (h : s.presentFwd d = true) : (s.step t).presentFwd d = true := by
  have := presentFwd_pD (Loc.step hs t) hd ((presentFwd_iff hd).mp h).2
  rw [pD_id] at this
  rw [this]; exact h

theorem presentBwd_iff {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) :
    s.presentBwd d = true ↔ d % 2 = 1 ∧ (s.edge (d / 2)).missing = false := by
  simp only [presentBwd, E_getElem?_missing hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]

theorem presentBwd_step {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length)
    (h : s.presentBwd d = true) : (s.step t).presentBwd d = true := by
  obtain ⟨h1, h2⟩ := (presentBwd_iff hd).mp h
  have hl : d < 2 * (s.step t).E.length := by
    have := (Loc.step hs t).lt (d / 2) (by omega)
    simp only [id] at this; omega
  rw [presentBwd_iff hl]
  exact ⟨h1, (Loc.step hs t).pres (d / 2) (by omega) h2⟩

/-- `isRightOut = false` on a present outgoing dart persists. -/
theorem isRightOut_false_step {s : KState} (hs : Good s) (t : Step) {d : ℕ}
    (hd : d < 2 * s.E.length) (hp : s.presentFwd d = true) (h : s.isRightOut d = false) :
    (s.step t).isRightOut d = false := by
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  unfold isRightOut at h ⊢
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
  rw [presentFwd_step hs t hd hp, hrn']
  simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨hno', ?_⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false']
  exact ⟨hnd, presentFwd_step hs t hnlt hpn⟩

/-- The right-selector invariant. -/
structure RQ (s : KState) (v e : ℕ) : Prop where
  lt : e < s.E.length
  pres : (s.edge e).missing = false
  tl : (s.edge e).tail = v
  nout : 2 * e + 1 ∉ s.outerCycle
  corner : ∃ z, s.phi? (2 * e + 1) = some (2 * z + 1)
  others : ∀ d, d < 2 * s.E.length → s.presentFwd d = true → s.vt d = v → d ≠ 2 * e →
    s.isRightOut d = false

theorem RQ.isRightOut {s : KState} {v e : ℕ} (h : RQ s v e) : s.isRightOut (2 * e) = true := by
  obtain ⟨z, hz⟩ := h.corner
  have hlt : 2 * e < 2 * s.E.length := by have := h.lt; omega
  have hp : s.presentFwd (2 * e) = true := by
    rw [presentFwd_iff hlt]; refine ⟨by omega, ?_⟩
    have : 2 * e / 2 = e := by omega
    rw [this]; exact h.pres
  unfold KState.isRightOut
  rw [hp]
  have hrn : s.rightNb (2 * e) = some (2 * z + 1) := by
    unfold rightNb; rw [xor1_even]; exact hz
  rw [hrn]
  have h1 : ((2 * z + 1 : ℕ) == 2 * e) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  have h2 : s.presentFwd (2 * z + 1) = false := by
    unfold presentFwd; simp
  simp [h1, h2]

theorem RQ.rightOut {s : KState} {v e : ℕ} (h : RQ s v e) : s.rightOut v = some e := by
  have hlt : 2 * e < 2 * s.E.length := by have := h.lt; omega
  have hp : s.presentFwd (2 * e) = true := by
    rw [presentFwd_iff hlt]; refine ⟨by omega, ?_⟩
    have : 2 * e / 2 = e := by omega
    rw [this]; exact h.pres
  have hmem : 2 * e ∈ (s.outDarts v).filter s.isRightOut := by
    rw [List.mem_filter]
    refine ⟨mem_outDarts.mpr ⟨hlt, hp, ?_⟩, h.isRightOut⟩
    rw [vt_fwd]; exact h.tl
  have hall : ∀ b ∈ (s.outDarts v).filter s.isRightOut, b = 2 * e := by
    intro b hb
    rw [List.mem_filter] at hb
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨hl, hpb, hvb⟩ := mem_outDarts.mp hb1
    by_contra hne
    have := h.others b hl hpb hvb hne
    rw [this] at hb2; exact absurd hb2 (by simp)
  have hnd : ((s.outDarts v).filter s.isRightOut).Nodup := (outDarts_nodup s v).filter _
  have : (s.outDarts v).filter s.isRightOut = [2 * e] := by
    generalize (s.outDarts v).filter s.isRightOut = l at hmem hall hnd
    rcases l with _ | ⟨x, t⟩
    · simp at hmem
    · have hx := hall x (by simp)
      rcases t with _ | ⟨y, t'⟩
      · simp [hx]
      · have hy := hall y (by simp)
        exact absurd (by simp [hx, hy]) (List.nodup_cons.mp hnd).1
  unfold KState.rightOut
  rw [this]
  have : 2 * e / 2 = e := by omega
  simp [this]

end KState

end BipolarBusemann

end
