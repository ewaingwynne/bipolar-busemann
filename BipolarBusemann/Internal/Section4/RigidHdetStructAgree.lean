module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasSameFirst

/-!
# One-step rotation agreement (packet G-ST, part 1)

For a reachable state `s`, one step `s.step t` leaves the rotation `leftNb` of every old dart unchanged,
except at the *corner darts* `outStep s t`: for the east step in case (b) the single dart `qHead s`; for a
face step the two darts `cHead s x` (first consumed `UL` dart) and `qHead s` (first dart after the active dart on
the outer cycle); for the east step in case (a) there is none.  This is the `H1` clause that
`firstRet_stepEast/Face` use internally, exported with the explicit exceptional set.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- first consumed `UL` dart of the face step `x` (a forward dart, at the tail of the first consumed edge) -/
def cHead (s : KState) (x : ℕ) : ℕ := ((s.UL.drop (fj s x)).map (2 * ·)).headD 0

/-- the first dart of the outer cycle after `UL` (a forward `UR` dart, or the reverse of the last `LR` edge) -/
def qHead (s : KState) : ℕ :=
  (s.UR.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1))).headD 0

/-- the corner darts at which one step can change the rotation of the old darts -/
def outStep (s : KState) : Step → Set ℕ
  | .east => if s.UR = [] then {qHead s} else ∅
  | .face x _ => {cHead s x, qHead s}

/-- the permutation core of the agreement clause: this is the `H1` part of `firstRet_of_cycles` -/
theorem leftNb_eq_of_cycles {s S : KState} (hs : Good s) (hS : Good S) (h : SameStart s S)
    (Out : Set ℕ)
    (Hc : ∀ l ∈ s.cycles, ∀ p ∈ l, CycPart.nxt l p ∉ Out →
      ∃ l' ∈ S.cycles, p ∈ l' ∧ CycPart.nxt l' p = CycPart.nxt l p)
    {d : ℕ} (hd : d < 2 * s.E.length) (hdO : d ∉ Out) : S.leftNb d = s.leftNb d := by
  have hndS : S.cycles.flatten.Nodup := hS.perm.nodup_iff.mpr List.nodup_range
  have hdS : d < 2 * S.E.length := by have := h.lt; omega
  obtain ⟨p, hpdef⟩ : ∃ p, p = (phiOf hs)⁻¹ ⟨d, hd⟩ := ⟨_, rfl⟩
  obtain ⟨l, hl, hpl⟩ := CycPart.exists_cyc hs.perm p.2
  have h1 : d = CycPart.nxt l p.1 := by
    have : phiOf hs p = ⟨d, hd⟩ := by rw [hpdef]; simp
    have h2 : (phiOf hs p).1 = d := congrArg Fin.val this
    rw [← h2, phiOf, CycPart.phiPerm_val hs.perm hl p hpl]
  obtain ⟨l', hl', hpl', hn⟩ := Hc l hl p.1 hpl (by rw [← h1]; exact hdO)
  have hpS : p.1 < 2 * S.E.length := by have := p.2; have := h.lt; omega
  have e2 : S.phi? p.1 = some d := by
    unfold phi?
    show CycPart.succIn S.cycles p.1 = _
    rw [CycPart.succIn_of_mem hndS hl' hpl', hn, ← h1]
  have e3 := phi?_eq hS ⟨p.1, hpS⟩
  have e4 : phiOf hS ⟨p.1, hpS⟩ = ⟨d, hdS⟩ := Fin.ext (Option.some.inj (e3.symm.trans e2))
  have e5 : (phiOf hS)⁻¹ ⟨d, hdS⟩ = ⟨p.1, hpS⟩ := by rw [← e4]; simp
  unfold leftNb
  rw [phiInv?_eq hS ⟨d, hdS⟩, phiInv?_eq hs ⟨d, hd⟩, e5, ← hpdef]

/-- east step, case (b): the rotation of the old darts is unchanged except at `qHead` -/
theorem leftNb_stepEast_nil_agree {s : KState} (hs : Good s) (hUR : s.UR = []) {d : ℕ}
    (hd : d < 2 * s.E.length) (hdq : d ≠ qHead s) : s.stepEast.leftNb d = s.leftNb d := by
  have hnd : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  have hoc : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ (outerCycle_mem_cycles s)
  have hw := hs.inv.wf
  obtain ⟨B, hB⟩ : ∃ B : List ℕ, B = s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1) :=
    ⟨_, rfl⟩
  have hc : s.outerCycle = s.UL.map (2 * ·) ++ B := by rw [outerCycle_stepEast_nil s hUR, hB]
  have hSc : s.stepEast.cycles = (s.UL.map (2 * ·) ++ ([2 * s.E.length, 2 * s.E.length + 1] ++ B)) ::
      s.faces.map faceCycle := by
    rw [cycles_stepEast_nil s hUR, hB]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hBne : B ≠ [] := by
    have := hs.inv.lrne
    rw [hB]
    intro h0
    have h1 := List.append_eq_nil_iff.mp h0
    simp [List.map_eq_nil_iff, List.reverse_eq_nil_iff] at h1
    exact this h1.1
  have hA : s.UL.map (2 * ·) ≠ [] := by simpa using hw.ne
  have hqB : qHead s = B.headD 0 := by simp [qHead, hUR, hB]
  refine leftNb_eq_of_cycles hs (hs.step Step.east) (SameStart.stepEast hs) {B.headD 0} ?_ hd
    (by rw [Set.mem_singleton_iff, ← hqB]; exact hdq)
  intro l hl p hp hpO
  show ∃ l' ∈ s.stepEast.cycles, _
  rw [hSc]
  simp only [cycles, List.mem_cons] at hl
  rcases hl with rfl | hl
  · rw [hc] at hp hpO hoc
    have := CycPart.east_surg (X := [2 * s.E.length, 2 * s.E.length + 1]) (K := 2 * s.E.length) hoc hA hBne
      (fun q hq => by
        have := CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles s) (by rw [hc]; exact hq)
        exact this)
      (by intro q hq; simp at hq; omega) hp (by simpa using hpO)
    refine ⟨_, List.mem_cons_self .., this.1, ?_⟩
    rw [hc]; exact this.2
  · exact ⟨l, List.mem_cons_of_mem _ hl, hp, rfl⟩

/-- face step: the rotation of the old darts is unchanged except at `cHead` and `qHead` -/
theorem leftNb_stepFace_agree {s : KState} (hs : Good s) (x y : ℕ) {d : ℕ}
    (hd : d < 2 * s.E.length) (hdc : d ≠ cHead s x) (hdq : d ≠ qHead s) :
    (s.stepFace x y).leftNb d = s.leftNb d := by
  have hS : Good (s.stepFace x y) := hs.step (Step.face x y)
  have hw := hs.inv.wf
  have hnd : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  have hoc : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ (outerCycle_mem_cycles s)
  have hk : 0 < s.UL.length := List.length_pos_of_ne_nil hw.ne
  have hj : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨P, hP⟩ : ∃ P : List ℕ, P = (s.UL.take (fj s x)).map (2 * ·) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : List ℕ, C = (s.UL.drop (fj s x)).map (2 * ·) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List ℕ, Q = s.UR.map (2 * ·) ++
      (s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : List ℕ, A = 2 * (s.E.length + fm s x) ::
      ((List.range y).map (fun i => s.E.length + fm s x + 1 + i)).map (2 * ·) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : List ℕ, T =
      ((List.range (fm s x)).map (fun i => s.E.length + i)).reverse.map (2 * · + 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : List ℕ, U =
      ((List.range (fm s x)).map (fun i => s.E.length + i)).map (2 * ·) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : List ℕ, W = ((s.E.length + fm s x) ::
      (List.range y).map (fun i => s.E.length + fm s x + 1 + i)).reverse.map (2 * · + 1) := ⟨_, rfl⟩
  have hc : s.outerCycle = P ++ (C ++ Q) := by
    rw [outerCycle_split s (fj s x), hP, hC, hQ]; simp only [List.append_assoc]
  have hSc : (s.stepFace x y).cycles =
      (P ++ (A ++ (Q ++ T))) :: (s.faces.map faceCycle ++ [U ++ (C ++ W)]) := by
    rw [cycles_stepFace, hP, hC, hQ, hA, hT, hU, hW]
    simp [faceCycle, List.map_append, List.reverse_append, List.append_assoc]
  have hCne : C ≠ [] := by
    rw [hC]; simp only [ne_eq, List.map_eq_nil_iff, List.drop_eq_nil_iff]; omega
  have hQne : Q ≠ [] := by
    have := hs.inv.lrne
    rw [hQ]
    intro h0
    have h1 := List.append_eq_nil_iff.mp h0
    have h2 := List.append_eq_nil_iff.mp h1.2
    simp [List.map_eq_nil_iff, List.reverse_eq_nil_iff] at h2
    exact this h2.1
  have hPT : T = [] ∨ P = [] := by
    by_cases hm : fm s x = 0
    · left; rw [hT, hm]; simp
    · right
      have : fj s x = 0 := faceM_pos (Nat.pos_of_ne_zero hm)
      rw [hP, this]; simp
  have hcH : cHead s x = C.headD 0 := by simp [cHead, hC]
  have hqH : qHead s = Q.headD 0 := by simp [qHead, hQ]
  refine leftNb_eq_of_cycles hs hS (SameStart.stepFace hs x y) {C.headD 0, Q.headD 0} ?_ hd
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; rw [← hcH, ← hqH]; exact ⟨hdc, hdq⟩)
  intro l hl p hp hpO
  show ∃ l' ∈ (s.stepFace x y).cycles, _
  rw [hSc]
  simp only [cycles, List.mem_cons] at hl
  rcases hl with rfl | hl
  · rw [hc] at hp hpO hoc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hpO
    have := CycPart.face_surg (A := A) (T := T) (U := U) (W := W) (B := 2 * s.E.length) hoc hCne hQne
      (fun q hq => CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles s) (by rw [hc]; exact hq))
      (fun q hq => by rw [hA] at hq; simp at hq; omega)
      (fun q hq => by rw [hU] at hq; simp at hq; omega) hPT hp hpO.1 hpO.2
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, List.mem_cons_self .., h1, by rw [hc]; exact h2⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), h1,
        by rw [hc]; exact h2⟩
  · exact ⟨l, List.mem_cons_of_mem _ (List.mem_append_left _ hl), hp, rfl⟩

/-- **One-step agreement.**  An old dart outside `outStep s t` keeps its rotation successor. -/
theorem leftNb_step_agree {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length)
    (hdo : d ∉ outStep s t) : (s.step t).leftNb d = s.leftNb d := by
  cases t with
  | east =>
    show s.stepEast.leftNb d = _
    cases hUR : s.UR with
    | cons e UR' => exact leftNb_stepEast_cons s hUR d
    | nil =>
      refine leftNb_stepEast_nil_agree hs hUR hd ?_
      intro h
      apply hdo
      simp [outStep, hUR, h]
  | face x y =>
    refine leftNb_stepFace_agree hs x y hd ?_ ?_
    · intro h; apply hdo; simp [outStep, h]
    · intro h; apply hdo; simp [outStep, h]

end KState

end BipolarBusemann

end
