module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasSameDef
public import BipolarBusemann.Internal.Section4.PlaneRotMain
public import BipolarBusemann.Internal.Section4.GeoMeasSameList
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab
public import BipolarBusemann.Internal.Quadrant.BeadRestrictFR

/-!
# First return of the rotation along a same-start extension (packet HREG-S1, part 2)

`SameStart.FirstRet s S`: for every dart `d` of `s`, the first return of the rotation of `S` to the darts of `s`
is `s.leftNb d`.  `firstRet_of_agree` is the permutation core: if the rotations of `s` and `S` agree on the old
darts outside a set `Out` of at most two darts, and `S` and `s` have the same vertex ids on the old darts, then
the first return clause holds.  `FirstRet` is transitive (`firstRet_trans`).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- first return of the rotation of `S` to the old darts of `s` is the rotation of `s` -/
def SameStart.FirstRet (s S : KState) : Prop :=
  ∀ d, d < 2 * s.E.length → ∃ m, 0 < m ∧ S.rotIter? m d = s.leftNb d ∧
    ∀ j, 0 < j → j < m → ∀ z, S.rotIter? j d = some z → ¬ z < 2 * s.E.length

/-- The permutation core of the first return clause. -/
theorem firstRet_of_agree {s S : KState} (hs : Good s) (hS : Good S) (hlt : s.E.length ≤ S.E.length)
    (hvt : ∀ d, d < 2 * s.E.length → S.vt d = s.vt d) (Out : Set ℕ)
    (hOut : ∀ a ∈ Out, ∀ b ∈ Out, ∀ c ∈ Out, a = b ∨ a = c ∨ b = c)
    (H1 : ∀ d, d < 2 * s.E.length → d ∉ Out → S.leftNb d = s.leftNb d) :
    SameStart.FirstRet s S := by
  classical
  intro d hd
  let ι : Fin (2 * s.E.length) → Fin (2 * S.E.length) := fun x => ⟨x.1, by have := x.2; omega⟩
  have hι : Function.Injective ι := fun x y hxy => by have := congrArg Fin.val hxy; exact Fin.ext this
  have hH1 : ∀ x, x ∉ {b : Fin (2 * s.E.length) | b.1 ∈ Out} →
      (kmapCM S hS).rot (ι x) = ι ((kmapCM s hs).rot x) := by
    intro x hx
    have h1 := H1 x.1 x.2 hx
    have e1 := leftNb_eq_rot hs x
    have e2 := leftNb_eq_rot hS (ι x)
    rw [e1] at h1
    change S.leftNb x.1 = _ at e2
    rw [e2] at h1
    simp only [Option.some.injEq] at h1
    exact Fin.ext h1
  have hH2 : ∀ x y, (kmapCM S hS).rot.SameCycle (ι x) (ι y) ↔ (kmapCM s hs).rot.SameCycle x y := by
    intro x y
    rw [← Good.vt_eq_iff hS, ← Good.vt_eq_iff hs]
    change S.vt x.1 = S.vt y.1 ↔ _
    rw [hvt x.1 x.2, hvt y.1 y.2]
  have hH3 : ∀ b₁ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ Out},
      ∀ b₂ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ Out},
      ∀ b₃ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ Out},
      (kmapCM s hs).rot.SameCycle b₁ b₂ → (kmapCM s hs).rot.SameCycle b₁ b₃ →
      b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by
    intro b₁ h₁ b₂ h₂ b₃ h₃ _ _
    rcases hOut _ h₁ _ h₂ _ h₃ with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  obtain ⟨m, hm0, hmeq, hmin⟩ := Internal.Section4.arrange_firstRet (kmapCM S hS).rot
    (kmapCM s hs).rot ι hι _ hH1 hH2 hH3 ⟨d, hd⟩
  refine ⟨m, hm0, ?_, ?_⟩
  · have e1 := rotIter_eq_pow_bh3 hS m (ι ⟨d, hd⟩)
    have e2 := leftNb_eq_rot hs ⟨d, hd⟩
    change S.rotIter? m d = _
    change S.rotIter? m (ι ⟨d, hd⟩).1 = _ at e1
    rw [e1, hmeq, e2]
  · intro j hj hjm z hz hzl
    have e1 := rotIter_eq_pow_bh3 hS j (ι ⟨d, hd⟩)
    change S.rotIter? j d = some z at hz
    change S.rotIter? j (ι ⟨d, hd⟩).1 = _ at e1
    rw [hz] at e1
    have hz' := Option.some.inj e1
    exact hmin j hj hjm ⟨⟨z, hzl⟩, Fin.ext (by rw [← hz'])⟩

theorem firstRet_of_cycles {s S : KState} (hs : Good s) (hS : Good S) (h : SameStart s S)
    (Out : Set ℕ) (hOut : ∀ a ∈ Out, ∀ b ∈ Out, ∀ c ∈ Out, a = b ∨ a = c ∨ b = c)
    (Hc : ∀ l ∈ s.cycles, ∀ p ∈ l, CycPart.nxt l p ∉ Out →
      ∃ l' ∈ S.cycles, p ∈ l' ∧ CycPart.nxt l' p = CycPart.nxt l p) :
    SameStart.FirstRet s S := by
  refine firstRet_of_agree hs hS h.lt (fun d hd => ?_) Out hOut (fun d hd hdO => ?_)
  · by_cases hpar : d % 2 = 0
    · simp only [vt, hpar, ite_true]; exact h.tail (d / 2) (by omega)
    · simp only [vt, hpar, ite_false]; exact h.head (d / 2) (by omega)
  · have hndS : S.cycles.flatten.Nodup := hS.perm.nodup_iff.mpr List.nodup_range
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


theorem firstRet_stepEast {s : KState} (hs : Good s) : SameStart.FirstRet s s.stepEast := by
  have hS : Good s.stepEast := hs.step Step.east
  have hw := hs.inv.wf
  cases hUR : s.UR with
  | cons e UR' =>
    refine firstRet_of_cycles hs hS (SameStart.stepEast hs) ∅ (by simp) ?_
    intro l hl p hp _
    exact ⟨l, by rw [cycles_stepEast_cons s hUR]; exact hl, hp, rfl⟩
  | nil =>
    have hnd : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
    have hoc : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ (outerCycle_mem_cycles s)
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
    refine firstRet_of_cycles hs hS (SameStart.stepEast hs) {B.headD 0}
      (fun a ha b hb c hc => Or.inl (ha.trans hb.symm)) ?_
    intro l hl p hp hpO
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


theorem firstRet_stepFace {s : KState} (hs : Good s) (x y : ℕ) :
    SameStart.FirstRet s (s.stepFace x y) := by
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
  have hout : ∀ a ∈ ({C.headD 0, Q.headD 0} : Set ℕ), ∀ b ∈ ({C.headD 0, Q.headD 0} : Set ℕ),
      ∀ c ∈ ({C.headD 0, Q.headD 0} : Set ℕ), a = b ∨ a = c ∨ b = c := by
    intro a ha b hb c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  refine firstRet_of_cycles hs hS (SameStart.stepFace hs x y) {C.headD 0, Q.headD 0} hout ?_
  intro l hl p hp hpO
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

theorem SameStart.FirstRet.refl (s : KState) : SameStart.FirstRet s s := fun d _ =>
  ⟨1, Nat.one_pos, by simp [rotIter?], fun j hj hj1 => by omega⟩

theorem SameStart.firstRet_step {s : KState} (hs : Good s) (t : Step) :
    SameStart.FirstRet s (s.step t) := by
  cases t with
  | east => exact firstRet_stepEast hs
  | face x y => exact firstRet_stepFace hs x y

/-- Transitivity of the first-return clause (`S` must be a reachable state). -/
theorem SameStart.firstRet_trans {s S T : KState} (hS : Good S) (h : SameStart.FirstRet s S)
    (h' : SameStart.FirstRet S T) (hs : s.E.length ≤ S.E.length) : SameStart.FirstRet s T := by
  intro d hd
  have hdS : d < 2 * S.E.length := by omega
  obtain ⟨m, hm, hmeq, hmin⟩ := h d hd
  have hex : ∃ y, S.rotIter? m d = some y := by
    have key : ∀ i, ∃ y, S.rotIter? i d = some y := by
      intro i
      induction i with
      | zero => exact ⟨d, rfl⟩
      | succ i ih =>
        obtain ⟨y, hy⟩ := ih
        have hyl := (Internal.Quadrant.rotIter_vt hS i d hdS y hy).1
        have := leftNb_eq_rot hS ⟨y, hyl⟩
        exact ⟨_, by simp only [rotIter?, hy, Option.bind_some]; exact this⟩
    exact key m
  obtain ⟨y, hy⟩ := hex
  have hFR : KState.FirstRet S (2 * s.E.length) d y := ⟨m, hm, hy, hmin⟩
  have hstep : ∀ x, x < 2 * S.E.length → ∀ z, S.leftNb x = some z →
      z < 2 * S.E.length ∧ KState.FirstRet T (2 * S.E.length) x z := by
    intro x hx z hz
    refine ⟨?_, ?_⟩
    · exact (Internal.Quadrant.rotIter_vt hS 1 x hx z (by simp [rotIter?, hz])).1
    · obtain ⟨m', hm', hmeq', hmin'⟩ := h' x hx
      exact ⟨m', hm', by rw [hmeq', hz], hmin'⟩
  obtain ⟨M, hM, hMy, hMmin⟩ := KState.FirstRet.trans (by omega) hstep (by omega : d < 2 * S.E.length) hFR
  refine ⟨M, hM, ?_, hMmin⟩
  rw [hMy, ← hmeq, hy]

theorem firstRet_stageN (ζ : ℕ → Step) (K j : ℕ) :
    SameStart.FirstRet (stageN ζ K) (stageN ζ (K + j)) := by
  induction j with
  | zero => exact SameStart.FirstRet.refl _
  | succ j ih =>
    have hg : Good (stageN ζ (K + j)) := by
      rw [stageN_eq_runSteps]; exact good_runSteps _
    exact SameStart.firstRet_trans hg ih (SameStart.firstRet_step hg (ζ (K + j)))
      (sameStart_stageN ζ K j).lt

theorem firstRet_stage (η : ℤ → Step) (a : ℤ) {k k' : ℕ} (h : k ≤ k') :
    SameStart.FirstRet (stage η a k) (stage η a k') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact firstRet_stageN _ k j

end KState

end BipolarBusemann

end
