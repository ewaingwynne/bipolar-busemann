module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleNxt
public import BipolarBusemann.Internal.KMSW.KMapStep
public import BipolarBusemann.Internal.KMSW.Reach
public import BipolarBusemann.Internal.KMSW.InvFace

/-!
# Which values of `phi` change in one KMSW step (packet LL-T1)

Master lemmas: in an east step of case (b) only the value of `phi` at the forward dart of the active edge
and at the last dart of the outer cycle may change; in a face step only the values at the forward darts of
the last edge kept in `UL`, of the active edge, and at the last dart of the outer cycle.  East steps of
case (a) leave `phi` unchanged.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rl_nodup {s : KState} (hs : Inv s) : s.cycles.flatten.Nodup :=
  hs.wf.perm.nodup_iff.mpr List.nodup_range

theorem rl_drop_last {s : KState} (hs : Inv s) {j : ℕ} (hj : j < s.UL.length) :
    (s.UL.drop j).getLast? = some s.active := by
  have hne : s.UL ≠ [] := hs.wf.ne
  have : (s.UL.drop j) ≠ [] := by
    intro h; have := List.drop_eq_nil_iff.mp h; omega
  rw [List.getLast?_drop]
  simp only [show ¬ (s.UL.length ≤ j) by omega, ite_false]
  unfold active
  cases h : s.UL.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some a => rfl

theorem rl_take_last {l : List ℕ} {j g : ℕ} (hj : j ≤ l.length) (h0 : 0 < j)
    (h : (l.take j).getLast? = some g) : l[j - 1]? = some g := by
  rw [List.getLast?_eq_getElem?] at h
  have hl : (l.take j).length = j := by simp; omega
  rw [hl, List.getElem?_take] at h
  simpa [show j - 1 < j by omega] using h

/-- Face step: only the values at the last kept dart, the active dart and the last outer dart change. -/
theorem rl_phi?_stepFace_old {s : KState} (hs : Inv s) (x y : ℕ) {d : ℕ}
    (hP : ∀ g, 0 < fj s x → s.UL[fj s x - 1]? = some g → d ≠ 2 * g)
    (hC : d ≠ 2 * s.active) (hR : s.outerCycle.getLast? ≠ some d) (hd : d < 2 * s.E.length) :
    (s.stepFace x y).phi? d = s.phi? d := by
  have hnd0 := rl_nodup hs
  have hnd1 := rl_nodup (hs.stepFace x y)
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  have hj : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨c, hc, hdc⟩ := CycPart.exists_cyc hs.wf.perm hd
  have hcyc := cycles_stepFace s x y
  rw [cycles, List.mem_cons] at hc
  rcases hc with rfl | hc
  · have hsplit := outerCycle_split s (fj s x)
    obtain ⟨Pd, hPd⟩ : ∃ Pd, Pd = (s.UL.take (fj s x)).map (2 * ·) := ⟨_, rfl⟩
    obtain ⟨Cd, hCd⟩ : ∃ Cd, Cd = (s.UL.drop (fj s x)).map (2 * ·) := ⟨_, rfl⟩
    obtain ⟨R, hR'⟩ : ∃ R, R = s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1) := ⟨_, rfl⟩
    have hO : s.outerCycle = Pd ++ Cd ++ R := by
      rw [hsplit, hPd, hCd, hR']; simp only [List.append_assoc]
    obtain ⟨N, Q, hO'⟩ : ∃ N Q : List ℕ, (s.stepFace x y).outerCycle = Pd ++ N ++ R ++ Q := by
      refine ⟨[2 * (s.E.length + fm s x)] ++ ((List.range y).map
        (fun i => s.E.length + fm s x + 1 + i)).map (2 * ·),
        ((List.range (fm s x)).map (fun i => s.E.length + i)).reverse.map (2 * · + 1), ?_⟩
      simp only [outerCycle, stepFace_UL, stepFace_UR, stepFace_LR, stepFace_LL, hPd, hR',
        List.map_append, List.reverse_append, List.map_reverse, List.append_assoc, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
    obtain ⟨nE, rev, hF'⟩ : ∃ nE rev : List ℕ, faceCycle ((List.range (fm s x)).map
        (fun i => s.E.length + i) ++ s.UL.drop (fj s x), (s.E.length + fm s x) ::
          (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) = nE ++ Cd ++ rev := by
      refine ⟨((List.range (fm s x)).map (fun i => s.E.length + i)).map (2 * ·),
        ((s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)).reverse.map
          (2 * · + 1), ?_⟩
      simp [faceCycle, hCd]
    have hRne : R ≠ [] := by
      rw [hR']; have := hs.lrne; simp [this]
    have hdO : d ∈ Pd ++ Cd ++ R := hO ▸ hdc
    have hO'c : (s.stepFace x y).outerCycle ∈ (s.stepFace x y).cycles := by simp [cycles]
    have hF'c : nE ++ Cd ++ rev ∈ (s.stepFace x y).cycles := by
      rw [← hF', cycles, stepFace_faces]
      exact List.mem_cons_of_mem _ (by simp [List.mem_map])
    have hnodO : (Pd ++ Cd ++ R).Nodup := by
      have := (List.nodup_flatten.mp hnd0).1 _ (by simp [cycles] : s.outerCycle ∈ s.cycles)
      rwa [hO] at this
    have hnodO' : (Pd ++ N ++ R ++ Q).Nodup := by
      have := (List.nodup_flatten.mp hnd1).1 _ hO'c
      rwa [hO'] at this
    have hnodF : (nE ++ Cd ++ rev).Nodup := (List.nodup_flatten.mp hnd1).1 _ hF'c
    have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
    rw [rl_phi?_of_mem hnd0 hOc hdc]
    rcases List.mem_append.mp hdO with hd1 | hdR
    · rcases List.mem_append.mp hd1 with hdP | hdC
      · -- d in the kept part
        have hl : Pd.getLast? ≠ some d := by
          intro hl
          rw [hPd, List.getLast?_map] at hl
          obtain ⟨g, hg, hgd⟩ := Option.map_eq_some_iff.mp hl
          by_cases hj0 : fj s x = 0
          · rw [hj0] at hg; simp at hg
          · exact hP g (by omega) (rl_take_last hj.le (by omega) hg) hgd.symm
        have hdO' : d ∈ Pd ++ N ++ R ++ Q := by simp [hdP]
        rw [rl_phi?_of_mem hnd1 hO'c (hO' ▸ hdO')]
        congr 1
        rw [hO, hO']
        have e1 : Pd ++ Cd ++ R = Pd ++ (Cd ++ R) := by simp
        have e2 : Pd ++ N ++ R ++ Q = Pd ++ (N ++ R ++ Q) := by simp
        have h1 : (Pd ++ (Cd ++ R)).Nodup := e1 ▸ hnodO
        have h2 : (Pd ++ (N ++ R ++ Q)).Nodup := e2 ▸ hnodO'
        rw [e1, e2, CycPart.rl_nxt_left h1 hdP hl, CycPart.rl_nxt_left h2 hdP hl]
      · -- d in the consumed block
        have hl : Cd.getLast? ≠ some d := by
          intro hl
          rw [hCd, List.getLast?_map, rl_drop_last hs hj] at hl
          exact hC (by simpa using hl.symm)
        have hdF : d ∈ nE ++ Cd ++ rev := by simp [hdC]
        rw [rl_phi?_of_mem hnd1 hF'c hdF]
        congr 1
        rw [hO, CycPart.rl_nxt_mid hnodO hdC hl, CycPart.rl_nxt_mid hnodF hdC hl]
    · -- d in the rest of the outer cycle
      have hl : R.getLast? ≠ some d := by
        intro hl
        apply hR
        rw [hO, List.getLast?_append_of_ne_nil _ hRne]
        exact hl
      have hdO' : d ∈ Pd ++ N ++ R ++ Q := by simp [hdR]
      rw [rl_phi?_of_mem hnd1 hO'c (hO' ▸ hdO')]
      congr 1
      rw [hO, hO', CycPart.rl_nxt_right hnodO hdR hl, CycPart.rl_nxt_mid hnodO' hdR hl]
  · have hc' : c ∈ (s.stepFace x y).cycles := by
      rw [hcyc]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      simpa using hc
    rw [rl_phi?_of_mem hnd1 hc' hdc,
      rl_phi?_of_mem hnd0 (by simp only [cycles, List.mem_cons]; exact Or.inr hc) hdc]

/-- East step of case (b): only the values at the active dart and at the last outer dart change. -/
theorem rl_phi?_stepEast_nil_old {s : KState} (hs : Inv s) (hUR : s.UR = []) {d : ℕ}
    (hC : d ≠ 2 * s.active) (hR : s.outerCycle.getLast? ≠ some d) (hd : d < 2 * s.E.length) :
    s.stepEast.phi? d = s.phi? d := by
  have hnd0 := rl_nodup hs
  have hnd1 := rl_nodup (hs.stepEast_nil hUR)
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  obtain ⟨c, hc, hdc⟩ := CycPart.exists_cyc hs.wf.perm hd
  have hcyc := cycles_stepEast_nil s hUR
  rw [cycles, List.mem_cons] at hc
  rcases hc with rfl | hc
  · obtain ⟨U, hU⟩ : ∃ U, U = s.UL.map (2 * ·) := ⟨_, rfl⟩
    obtain ⟨R, hR'⟩ : ∃ R, R = s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1) :=
      ⟨_, rfl⟩
    have hO : s.outerCycle = U ++ R := by rw [outerCycle_stepEast_nil s hUR, hU, hR']
    have hO' : s.stepEast.outerCycle = U ++ [2 * s.E.length, 2 * s.E.length + 1] ++ R := by
      have : s.stepEast.cycles = (U ++ [2 * s.E.length, 2 * s.E.length + 1] ++ R) ::
          s.faces.map faceCycle := by
        rw [hcyc, hU, hR']; simp only [List.append_assoc]
      simp only [cycles] at this
      exact (List.cons.inj this).1
    have hRne : R ≠ [] := by
      rw [hR']; have := hs.lrne; simp [this]
    have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
    have hO'c : s.stepEast.outerCycle ∈ s.stepEast.cycles := by simp [cycles]
    have hnodO : (U ++ R).Nodup := by
      have := (List.nodup_flatten.mp hnd0).1 _ hOc
      rwa [hO] at this
    have hnodO' : (U ++ [2 * s.E.length, 2 * s.E.length + 1] ++ R).Nodup := by
      have := (List.nodup_flatten.mp hnd1).1 _ hO'c
      rwa [hO'] at this
    rw [rl_phi?_of_mem hnd0 hOc hdc]
    have hdO : d ∈ U ++ R := hO ▸ hdc
    rcases List.mem_append.mp hdO with hdU | hdR
    · have hl : U.getLast? ≠ some d := by
        intro hl
        rw [hU, List.getLast?_map] at hl
        obtain ⟨g, hg, hgd⟩ := Option.map_eq_some_iff.mp hl
        have : s.UL.getLast? = some s.active := by
          have := rl_drop_last hs (j := 0) hk
          simpa using this
        rw [this] at hg
        exact hC (by rw [← hgd]; simp at hg; rw [hg])
      have hdO' : d ∈ s.stepEast.outerCycle := by rw [hO']; simp [hdU]
      rw [rl_phi?_of_mem hnd1 hO'c hdO']
      congr 1
      rw [hO, hO']
      have e2 : U ++ [2 * s.E.length, 2 * s.E.length + 1] ++ R =
          U ++ ([2 * s.E.length, 2 * s.E.length + 1] ++ R) := by simp
      have h2 : (U ++ ([2 * s.E.length, 2 * s.E.length + 1] ++ R)).Nodup := e2 ▸ hnodO'
      rw [e2, CycPart.rl_nxt_left hnodO hdU hl, CycPart.rl_nxt_left h2 hdU hl]
    · have hl : R.getLast? ≠ some d := by
        intro hl
        apply hR
        rw [hO, List.getLast?_append_of_ne_nil _ hRne]
        exact hl
      have hdO' : d ∈ s.stepEast.outerCycle := by rw [hO']; simp [hdR]
      rw [rl_phi?_of_mem hnd1 hO'c hdO']
      congr 1
      rw [hO, hO', CycPart.rl_nxt_right hnodO hdR hl, CycPart.rl_nxt_right hnodO' hdR hl]
  · have hc' : c ∈ s.stepEast.cycles := by
      rw [hcyc]
      exact List.mem_cons_of_mem _ hc
    rw [rl_phi?_of_mem hnd1 hc' hdc,
      rl_phi?_of_mem hnd0 (by simp only [cycles, List.mem_cons]; exact Or.inr hc) hdc]

end KState

end BipolarBusemann

end
