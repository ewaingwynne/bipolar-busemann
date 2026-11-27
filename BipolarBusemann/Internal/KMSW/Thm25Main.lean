module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Internal.KMSW.Thm25Cone
public import BipolarBusemann.Internal.KMSW.PeelGlue
public import BipolarBusemann.Internal.KMSW.PeelR23
public import BipolarBusemann.Frozen.KMSW.ConeWalk

/-!
# Assembly of Theorem 2.5 (packet K67, deliverables 3, 5, 6)

* `exists_kreps_cone`: forward half, every cone walk represents a class;
* `peel_induction` / `eq_of_qiso_admRun`: two admissible words of the same length with isomorphic marked maps
  are equal (peel the last step with `peel_kmapQ_step` and `peel_iso`);
* `inj_cone`: injectivity of `w ↦ class`;
* `exists_cone_of_class`: backward existence via `surj_Q1`;
* `thm25_main`: the two clauses of Theorem 2.5.
-/

@[expose] public section

namespace BipolarBusemann

namespace Thm25

variable {n ℓ r : ℕ}

/-- Forward half: every cone walk represents a class. -/
theorem exists_kreps_cone (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (w : ConeWalk n ℓ r) :
    ∃ c : Mnlr n ℓ r, KReps (runSteps w.1) c := by
  obtain ⟨hfin, hUL, hLR, hE⟩ := KState.isFinal_kmapQ_cone w
  obtain ⟨M, ⟨I⟩⟩ := exists_rep_of_final _ hfin (by rw [hE]) hUL hLR hℓ hr
  exact ⟨Quotient.mk _ M, M, rfl, ⟨kisoOfQiso (KState.good_runSteps w.1) hfin hℓ hr I⟩⟩

theorem qiso_congr {s1 s1' s2 s2' : KState} (e1 : s1 = s1') (e2 : s2 = s2') (h1 : KState.Good s1)
    (h1' : KState.Good s1') (h2 : KState.Good s2) (h2' : KState.Good s2') :
    Nonempty (QMap.QIso (KState.kmapQ s1 h1) (KState.kmapQ s2 h2)) →
      Nonempty (QMap.QIso (KState.kmapQ s1' h1') (KState.kmapQ s2' h2')) := by
  subst e1 e2; exact id

theorem admRun_snoc_inv {w : List Step} {t : Step} (h : AdmRun (w ++ [t])) :
    AdmRun w ∧ (KState.kmapQ (runSteps w) (KState.good_runSteps w)).Adm t := by
  generalize hx : w ++ [t] = x at h
  cases h with
  | nil => simp at hx
  | snoc h1 h2 =>
    rename_i w' t'
    obtain ⟨rfl, h3⟩ := List.append_inj' hx (by simp)
    simp only [List.cons.injEq, and_true] at h3
    subst h3
    exact ⟨h1, h2⟩

/-- Two admissible words of the same length with isomorphic marked maps are equal. -/
theorem eq_of_qiso_admRun : ∀ (k : ℕ) (w w' : List Step), AdmRun w → AdmRun w' → w.length = k →
    w'.length = k →
    Nonempty (QMap.QIso (KState.kmapQ (runSteps w) (KState.good_runSteps w))
      (KState.kmapQ (runSteps w') (KState.good_runSteps w'))) → w = w' := by
  intro k
  induction k with
  | zero =>
    intro w w' _ _ h1 h2 _
    rw [List.length_eq_zero_iff] at h1 h2
    rw [h1, h2]
  | succ k ih =>
    intro w w' hw hw' h1 h2 hI
    obtain ⟨w0, t, rfl⟩ : ∃ w0 t, w = w0 ++ [t] := by
      rcases List.eq_nil_or_concat w with h | ⟨L, b, h⟩
      · simp [h] at h1
      · exact ⟨L, b, by simpa using h⟩
    obtain ⟨w0', t', rfl⟩ : ∃ w0 t, w' = w0 ++ [t] := by
      rcases List.eq_nil_or_concat w' with h | ⟨L, b, h⟩
      · simp [h] at h2
      · exact ⟨L, b, by simpa using h⟩
    obtain ⟨hw0, ht⟩ := admRun_snoc_inv hw
    obtain ⟨hw0', ht'⟩ := admRun_snoc_inv hw'
    have hI' := qiso_congr (runSteps_append_singleton w0 t) (runSteps_append_singleton w0' t')
      _ ((KState.good_runSteps w0).step t) _ ((KState.good_runSteps w0').step t') hI
    obtain ⟨I⟩ := hI'
    obtain ⟨hs, ⟨K⟩⟩ := QMap.peel_iso I (KState.kmapQ_noMissing _) (KState.kmapQ_noMissing _)
    obtain ⟨hp, ⟨J⟩⟩ := KState.peel_kmapQ_step w0 t ht
    obtain ⟨hp', ⟨J'⟩⟩ := KState.peel_kmapQ_step w0' t' ht'
    have htt : t = t' := hp.symm.trans (hs.trans hp')
    have hIw : Nonempty (QMap.QIso (KState.kmapQ (runSteps w0) (KState.good_runSteps w0))
        (KState.kmapQ (runSteps w0') (KState.good_runSteps w0'))) :=
      ⟨J.symm.trans (K.trans J')⟩
    have := ih w0 w0' hw0 hw0' (by simpa using h1) (by simpa using h2) hIw
    rw [this, htt]

/-- **Injectivity**: two cone walks representing the same class are equal. -/
theorem inj_cone (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {w w' : ConeWalk n ℓ r} {c : Mnlr n ℓ r}
    (h : KReps (runSteps w.1) c) (h' : KReps (runSteps w'.1) c) : w = w' := by
  obtain ⟨M, rfl, ⟨K⟩⟩ := h
  obtain ⟨M', hMM, ⟨K'⟩⟩ := h'
  obtain ⟨D⟩ : Nonempty (DIso M.1 M'.1) := Quotient.exact hMM.symm
  obtain ⟨hfin, -, -, hE⟩ := KState.isFinal_kmapQ_cone w
  obtain ⟨hfin', -, -, hE'⟩ := KState.isFinal_kmapQ_cone w'
  obtain ⟨I1⟩ := qiso_of_kiso hℓ hr (KState.good_runSteps w.1) hfin K
  obtain ⟨I2⟩ := qiso_of_kiso hℓ hr (KState.good_runSteps w'.1) hfin' K'
  obtain ⟨I3⟩ := qiso_markRep hℓ hr D
  have hlen : w.1.length = w'.1.length := by
    have := w.2.1
    have := w'.2.1
    omega
  apply Subtype.ext
  exact eq_of_qiso_admRun _ w.1 w'.1 (admRun_of_cone w) (admRun_of_cone w') rfl hlen.symm
    ⟨I1.trans (I3.trans I2.symm)⟩

/-- **Backward existence**: every class is represented by a cone walk. -/
theorem exists_cone_of_class (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (c : Mnlr n ℓ r) :
    ∃ w : ConeWalk n ℓ r, KReps (runSteps w.1) c := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep c
  have hf := markRep_isFinal M hℓ hr
  obtain ⟨w, -, ⟨I⟩, -⟩ := surj_Q1 (markRep M) ⟨hf.1, hf.2.2⟩
  have hUR : (runSteps w).UR = [] := by
    have h1 := I.UR_eq
    have h2 : (markRep M).UR = [] := rfl
    rw [h2] at h1
    have h3 : (KState.kmapQ (runSteps w) (KState.good_runSteps w)).UR = [] := by
      simpa using h1
    simpa [KState.kmapQ, KState.fwdList] using h3
  have hLL : (runSteps w).LL = [] := by
    have h1 := I.LL_eq
    have h2 : (markRep M).LL = [] := rfl
    rw [h2] at h1
    have h3 : (KState.kmapQ (runSteps w) (KState.good_runSteps w)).LL = [] := by
      simpa using h1
    simpa [KState.kmapQ, KState.fwdList] using h3
  have hUL : (runSteps w).UL.length = ℓ := by
    have h1 := congrArg List.length I.UL_eq
    simpa [markRep, KState.kmapQ, KState.fwdList] using h1.symm
  have hLR : (runSteps w).LR.length = r := by
    have h1 := congrArg List.length I.LR_eq
    simpa [markRep, KState.kmapQ, KState.fwdList] using h1.symm
  have hE : (runSteps w).E.length = n := by
    have := Fintype.card_congr I.e
    simp at this
    omega
  have hcount := KState.count_runSteps w
  rw [hUR, hLL] at hcount
  have hn : w.length + 1 = n := by simp at hcount; omega
  have hcone : IsConeWalk n ℓ r w :=
    isConeWalk_of_lengths w hn (by rw [hLL]; rfl) (by rw [hUR]; rfl) hUL hLR
  have hfin : (KState.kmapQ (runSteps w) (KState.good_runSteps w)).IsFinal :=
    ⟨KState.isQ_kmapQ_runSteps w, by simp [KState.kmapQ, KState.fwdList, hUR],
      by simp [KState.kmapQ, KState.fwdList, hLL]⟩
  exact ⟨⟨w, hcone⟩, M, rfl, ⟨kisoOfQiso (KState.good_runSteps w) hfin hℓ hr I⟩⟩

/-- **Theorem 2.5** (the KMSW bijection), both clauses. -/
theorem thm25_main (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) := by
  refine ⟨fun w => ?_, fun c => ?_⟩
  · obtain ⟨c, hc⟩ := exists_kreps_cone hℓ hr w
    exact ⟨c, hc, fun c' hc' => kreps_unique (KState.good_runSteps w.1) hc' hc⟩
  · obtain ⟨w, hw⟩ := exists_cone_of_class hℓ hr c
    exact ⟨w, hw, fun w' hw' => inj_cone hℓ hr hw' hw⟩

end Thm25

end BipolarBusemann

end
