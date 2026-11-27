module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelDef
public import BipolarBusemann.Internal.KMSW.GlueCong

/-!
# `peel` commutes with `QIso` (packet K5a, deliverable 3)

`peel_iso`: if `I : QIso M N` (and `M`, `N` have no missing edge in `B`, which `QIso` does not transport), then
`peel M` and `peel N` undo the same step and the previous maps are isomorphic.  The proof transports the plan
(`Plan.Rel`): every ingredient of `plan` is built from `φ`, `α`, `tail`, `miss` and the four lists.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D E : Type u} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

namespace Plan

/-- `Q` is the image of `P` under the dart bijection `e`. -/
structure Rel (e : D ≃ E) (P : Plan D) (Q : Plan E) : Prop where
  step : Q.step = P.step
  remE : Q.remE = P.remE.map e
  miss : ∀ d, Q.miss' (e d) ↔ P.miss' d
  UL : Q.UL' = P.UL'.map e
  UR : Q.UR' = P.UR'.map e
  LR : Q.LR' = P.LR'.map e
  LL : Q.LL' = P.LL'.map e

variable {M : QMap D} {N : QMap E} {P : Plan D} {Q : Plan E}

section rel

variable (I : QIso M N) (hR : Rel I.e P Q)
include hR

theorem Rel.rem_iff (d : D) : Q.rem N (I.e d) ↔ P.rem M d := by
  unfold rem
  rw [hR.remE, ← I.edgeInv_comm, List.mem_map, List.mem_map]
  simp [I.e.injective.eq_iff]

theorem Rel.newOuter_eq : Q.newOuter N = (P.newOuter M).map I.e := by
  unfold newOuter
  have hc : (N.B.toCombinatorialMap.edgeInv ∘ I.e) = (I.e ∘ M.B.toCombinatorialMap.edgeInv) :=
    funext fun d => (I.edgeInv_comm d).symm
  simp only [hR.UL, hR.UR, hR.LR, hR.LL, List.map_append, List.map_map, List.map_reverse, hc]

theorem Rel.psi_eq (d : D) : Q.psi N (I.e d) = I.e (P.psi M d) := by
  unfold psi
  rw [hR.newOuter_eq I]
  by_cases hd : d ∈ P.newOuter M
  · rw [if_pos ((List.mem_map_of_injective I.e.injective).mpr hd), if_pos hd]
    exact formPerm_map_apply I.e _ d
  · rw [if_neg (by rwa [List.mem_map_of_injective I.e.injective]), if_neg hd]
    exact (I.phi_comm d).symm

theorem Rel.ok_iff (hM : ∀ d, ¬ M.B.missing d) (hN : ∀ d, ¬ N.B.missing d) :
    Q.OK N ↔ P.OK M := by
  have hr := hR.rem_iff I
  unfold OK
  refine and_congr ⟨fun _ => hM, fun _ => hN⟩ (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · rintro ⟨d, hd⟩
      exact ⟨I.e.symm d, fun h => hd (by simpa using (hr (I.e.symm d)).mpr h)⟩
    · rintro ⟨d, hd⟩
      exact ⟨I.e d, fun h => hd ((hr d).mp h)⟩
  · constructor
    · intro H d hd h
      refine H (I.e d) (fun h' => hd ((hr d).mp h')) ?_
      rw [hR.psi_eq I]; exact (hr _).mpr h
    · intro H d hd h
      obtain ⟨d', rfl⟩ := I.e.surjective d
      refine H d' (fun h' => hd ((hr d').mpr h')) ?_
      rw [← hr, ← hR.psi_eq I]; exact h
  · constructor
    · intro H a ha b hb hab
      apply I.e.injective
      refine H ?_ ?_ ?_
      · exact fun h => ha ((hr a).mp h)
      · exact fun h => hb ((hr b).mp h)
      · simp only [hR.psi_eq I, hab]
    · intro H a ha b hb hab
      obtain ⟨a', rfl⟩ := I.e.surjective a
      obtain ⟨b', rfl⟩ := I.e.surjective b
      rw [hR.psi_eq I, hR.psi_eq I] at hab
      rw [H (fun h => ha ((hr a').mpr h)) (fun h => hb ((hr b').mpr h)) (I.e.injective hab)]

/-- The restriction of `I.e` to surviving darts. -/
def Rel.keptEquiv : P.Kept M ≃ Q.Kept N :=
  Equiv.subtypeEquiv I.e fun d => (hR.rem_iff I d).not.symm

omit hR in
theorem map_val_liftKept_map (hR : Rel I.e P Q) (l : List D) :
    liftKept N Q (l.map I.e) = (liftKept M P l).map (hR.keptEquiv I) := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [map_val_liftKept, List.map_map]
  have : (Subtype.val ∘ hR.keptEquiv I) = I.e ∘ Subtype.val := by
    funext d; rfl
  rw [this, ← List.map_map, map_val_liftKept, List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  simp [hR.rem_iff I d]

end rel

end Plan

variable {M : QMap D} {N : QMap E} (I : QIso M N)

theorem QIso.pow_phi (k : ℕ) (d : D) :
    (N.B.toCombinatorialMap.faceSucc ^ k) (I.e d) = I.e ((M.B.toCombinatorialMap.faceSucc ^ k) d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, I.phi_comm]

theorem faceTail_map (x : D) :
    faceTail N.B.toCombinatorialMap.faceSucc (I.e x) =
      (faceTail M.B.toCombinatorialMap.faceSucc x).map I.e := by
  unfold faceTail
  rw [← Fintype.card_congr I.e]
  simp only [QIso.pow_phi I]
  rw [show (List.range (Fintype.card D)).map
      (fun i => I.e ((M.B.toCombinatorialMap.faceSucc ^ (i + 1)) x)) =
      ((List.range (Fintype.card D)).map
        (fun i => (M.B.toCombinatorialMap.faceSucc ^ (i + 1)) x)).map I.e by rw [List.map_map]; rfl,
    List.takeWhile_map]
  congr 2
  funext d
  simp [I.e.injective.eq_iff]

open scoped Classical in
theorem faceRuns_map (l : D) :
    faceRuns N (I.e l) = ((faceRuns M l).1.map I.e, (faceRuns M l).2.map I.e) := by
  have hp : ((fun d => decide (N.B.tail d)) ∘ I.e) = fun d => decide (M.B.tail d) :=
    funext fun d => by simp [I.tail_iff]
  unfold faceRuns
  simp only [← I.edgeInv_comm, faceTail_map I, List.takeWhile_map, List.dropWhile_map, hp]

open scoped Classical in
theorem peelCaseAt_map (l : D) : peelCaseAt N (I.e l) = peelCaseAt M l := by
  unfold peelCaseAt
  rw [← I.edgeInv_comm, ← I.phi_comm, ← I.phi_comm, I.tail_iff]
  simp [I.e.injective.eq_iff]

theorem planAt_rel (l : D) : Plan.Rel I.e (planAt M l) (planAt N (I.e l)) := by
  have hf := faceRuns_map I l
  unfold planAt
  rw [peelCaseAt_map I l, hf]
  have hd : ∀ l' : List D, (l'.map I.e).dropLast = l'.dropLast.map I.e := fun _ => by simp
  cases peelCaseAt M l with
  | pendant =>
    exact ⟨rfl, by simp, fun d => I.miss_iff d, by simp [I.UL_eq], by simp [I.UR_eq],
      by simp [I.LR_eq], by simp [I.LL_eq]⟩
  | missingize =>
    refine ⟨rfl, by simp, fun d => ?_, by simp [I.UL_eq], by simp [I.UR_eq], by simp [I.LR_eq],
      by simp [I.LL_eq]⟩
    simp only [I.miss_iff d, ← I.edgeInv_comm, I.e.injective.eq_iff]
  | face =>
    refine ⟨by simp, by simp [I.UR_eq], fun d => I.miss_iff d, ?_, ?_, by simp [I.LR_eq], by simp [I.LL_eq]⟩
    · simp [I.UL_eq]
    · simp [I.UR_eq]

theorem plan_rel : Plan.Rel I.e (plan M) (plan N) := by
  unfold plan
  rw [I.UL_eq, List.getLast?_map]
  cases hl : M.UL.getLast? with
  | none =>
    exact ⟨rfl, by simp, fun d => I.miss_iff d, by simp [I.UL_eq], by simp [I.UR_eq],
      by simp [I.LR_eq], by simp [I.LL_eq]⟩
  | some l => exact planAt_rel I l

/-- **`peel` commutes with `QIso`** (deliverable 3).  `QIso` carries no data about `B.missing`, so both maps
are assumed to have no missing edge in `B` (as every marked map of the project, `IsStd`). -/
theorem peel_iso (I : QIso M N) (hM : ∀ d, ¬ M.B.missing d) (hN : ∀ d, ¬ N.B.missing d) :
    (peel M).step = (peel N).step ∧ Nonempty (QIso (peel M).map (peel N).map) := by
  have hR := plan_rel I
  by_cases hOK : (plan M).OK M
  · have hOK' : (plan N).OK N := (hR.ok_iff I hM hN).mpr hOK
    rw [peel_of_ok hOK, peel_of_ok hOK']
    refine ⟨hR.step.symm, ⟨?_⟩⟩
    refine Plan.mkMapIso hOK _ (hR.keptEquiv I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro d
      exact Subtype.ext (I.edgeInv_comm d.1)
    · intro d
      refine Subtype.ext ?_
      have h1 := congrArg (fun f => (f (hR.keptEquiv I d) : E)) (Plan.keptCM_faceSucc hOK')
      refine Eq.trans ?_ h1.symm
      exact (hR.psi_eq I d.1).symm
    · intro d
      exact I.tail_iff d.1
    · intro d
      exact hR.miss d.1
    · show Plan.liftKept N (plan N) (plan N).UL' = _
      rw [hR.UL]; exact Plan.map_val_liftKept_map I hR _
    · show Plan.liftKept N (plan N) (plan N).UR' = _
      rw [hR.UR]; exact Plan.map_val_liftKept_map I hR _
    · show Plan.liftKept N (plan N) (plan N).LR' = _
      rw [hR.LR]; exact Plan.map_val_liftKept_map I hR _
    · show Plan.liftKept N (plan N) (plan N).LL' = _
      rw [hR.LL]; exact Plan.map_val_liftKept_map I hR _
  · have hOK' : ¬ (plan N).OK N := fun h => hOK ((hR.ok_iff I hM hN).mp h)
    rw [peel_of_not_ok hOK, peel_of_not_ok hOK']
    exact ⟨rfl, ⟨I⟩⟩

end QMap

end BipolarBusemann

end
