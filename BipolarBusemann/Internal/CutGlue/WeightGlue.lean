/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.WeightCycle
public import BipolarBusemann.Internal.CutGlue.SeamGlue

/-!
# Face counts of the glue (packet CG10, part 2)

For a seam configuration `C` of `A` and `B` and a relabelling `e` of the glue darts,
`faceCount_relabelG_glue`: the number of inner faces of type `(p, q)` of the glued map is the sum of
those of `A` and `B` (equation (2.20) of the paper).  The inner faces of the glue are the inner
faces of `A` and of `B`, with the same types.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem outer_A_iterate {a : Fin NA} (h : A.IsOuter a) : ∃ m < C.ℓ + C.h, a = C.fA^[m] C.yA := by
  have hc : C.fA.SameCycle C.yA a := (C.oA : C.fA.SameCycle A.outer C.yA).symm.trans h
  obtain ⟨m, hm, hma⟩ := shape_mem C.shA hc
  exact ⟨m, hm, hma.symm⟩

theorem outer_B_iterate {b : Fin NB} (h : B.IsOuter b) : ∃ m < C.h + C.r, b = C.fB^[m] C.yB := by
  have hc : C.fB.SameCycle C.yB b := (C.oB : C.fB.SameCycle B.outer C.yB).symm.trans h
  obtain ⟨m, hm, hma⟩ := shape_mem C.shB hc
  exact ⟨m, hm, hma.symm⟩

theorem inner_cases {d : C.Dart} (hd : ¬ C.glueMap.IsOuter d) :
    (∃ a, ¬ A.IsOuter a ∧ d = C.iA a) ∨ (∃ b, ¬ B.IsOuter b ∧ d = C.iB b) := by
  obtain ⟨x, hx⟩ := d
  rcases x with a | b
  · left
    have ha := C.not_hasA_of_valid hx
    refine ⟨a, fun hout => hd ?_, (C.iA_of_not ha).symm⟩
    obtain ⟨m, hm, rfl⟩ := C.outer_A_iterate hout
    have hml : m < C.ℓ := by
      by_contra hge
      exact ha ⟨m - C.ℓ, by omega, by simp only [aL]; rw [show C.ℓ + (m - C.ℓ) = m by omega]⟩
    rw [C.isOuter_iff]
    refine ⟨m, by omega, ?_⟩
    rw [C.ocyc_of_lt hml]
    exact (C.iA_of_not ha).symm
  · right
    have hb := C.not_hasB_of_valid hx
    refine ⟨b, fun hout => hd ?_, (C.iB_of_not hb).symm⟩
    obtain ⟨m, hm, rfl⟩ := C.outer_B_iterate hout
    have hml : C.h ≤ m := by
      by_contra hlt
      exact hb ⟨m, by omega, rfl⟩
    rw [C.isOuter_iff]
    refine ⟨C.ℓ + (m - C.h), by omega, ?_⟩
    have hbl : C.bL (m - C.h) = C.fB^[m] C.yB := by
      simp only [bL]
      rw [show C.h + (m - C.h) = m by omega]
    rw [C.ocyc_of_ge (by omega), show C.ℓ + (m - C.h) - C.ℓ = m - C.h by omega, hbl]
    exact (C.iB_of_not hb).symm

theorem inner_iA {a : Fin NA} (ha : ¬ A.IsOuter a) : ¬ C.glueMap.IsOuter (C.iA a) := by
  intro hout
  have hc : C.phiP.SameCycle (C.iA a) (C.ocyc 0) := by
    have : C.glueMap.toCombinatorialMap.faceSucc.SameCycle C.outerD (C.iA a) := hout
    rw [C.glueMap_faceSucc, C.outerD_eq] at this
    exact this.symm
  set IA : Set (Fin NA) := {a | ¬ A.IsOuter a}
  have hTinv : ∀ y ∈ C.iA '' IA, C.phiP y ∈ C.iA '' IA := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, fun h => hx (C.isOuter_fA.mp h), (C.phiP_iA_inner hx).symm⟩
  obtain ⟨a', ha', h'⟩ := mem_of_sameCycle_inv C.phiP _ hTinv ⟨a, ha, rfl⟩ hc
  exact C.iA_outer_ne_inner ha' h'

theorem inner_iB {b : Fin NB} (hb : ¬ B.IsOuter b) : ¬ C.glueMap.IsOuter (C.iB b) := by
  intro hout
  have hc : C.phiP.SameCycle (C.iB b) (C.ocyc 0) := by
    have : C.glueMap.toCombinatorialMap.faceSucc.SameCycle C.outerD (C.iB b) := hout
    rw [C.glueMap_faceSucc, C.outerD_eq] at this
    exact this.symm
  set IB : Set (Fin NB) := {b | ¬ B.IsOuter b}
  have hTinv : ∀ y ∈ C.iB '' IB, C.phiP y ∈ C.iB '' IB := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, fun h => hx (C.isOuter_fB.mp h), (C.phiP_iB_inner hx).symm⟩
  obtain ⟨b', hb', h'⟩ := mem_of_sameCycle_inv C.phiP _ hTinv ⟨b, hb, rfl⟩ hc
  exact C.iB_outer_ne_inner hb' h'

theorem tail_iA {a : Fin NA} (ha : ¬ A.IsOuter a) : C.glueMap.tail (C.iA a) ↔ A.tail a := by
  rw [C.iA_of_not (fun h => ha (C.outer_of_hasA h))]
  exact Iff.rfl

theorem tail_iB {b : Fin NB} (hb : ¬ B.IsOuter b) : C.glueMap.tail (C.iB b) ↔ B.tail b := by
  rw [C.iB_of_not (fun h => hb (C.outer_of_hasB h))]
  exact Iff.rfl

variable {N : ℕ} (e : C.Dart ≃ Fin N)

theorem faceType_relabelG_iA {a : Fin NA} (ha : ¬ A.IsOuter a)
    (hM : ∀ d, ¬ (relabelG e C.glueMap).missing d) :
    faceType (relabelG e C.glueMap) hM (e (C.iA a)) = faceType A C.nmA a := by
  set M' := relabelG e C.glueMap
  have hinv : ∀ x ∈ {a : Fin NA | ¬ A.IsOuter a}, C.fA x ∈ {a : Fin NA | ¬ A.IsOuter a} :=
    fun x hx h => hx (C.isOuter_fA.mp h)
  have hmap : ∀ x ∈ {a : Fin NA | ¬ A.IsOuter a},
      (fun x => e (C.iA x)) (C.fA x) = M'.toCombinatorialMap.faceSucc ((fun x => e (C.iA x)) x) := by
    intro x hx
    simp only
    rw [relabelG_faceSucc, C.glueMap_faceSucc, C.phiP_iA_inner hx]
  have hinj : Function.Injective (fun x => e (C.iA x)) := e.injective.comp C.iA_injective
  have hP : ∀ x ∈ {a : Fin NA | ¬ A.IsOuter a}, ∀ (s : Prop → Prop),
      (s (M'.tail (e (C.iA x))) ↔ s (A.tail x)) := by
    intro x hx s
    have : M'.tail (e (C.iA x)) ↔ A.tail x := by
      have h1 : M'.tail (e (C.iA x)) ↔ C.glueMap.tail (C.iA x) := by
        change C.glueMap.tail (e.symm (e (C.iA x))) ↔ _
        rw [Equiv.symm_apply_apply]
      exact h1.trans (C.tail_iA hx)
    rw [propext this]
  unfold faceType
  refine Prod.ext ?_ ?_
  · exact (cycle_card_map C.fA M'.toCombinatorialMap.faceSucc (fun x => e (C.iA x)) hinj
      {a : Fin NA | ¬ A.IsOuter a} hinv hmap ha (fun x => ¬ A.tail x) (fun y => ¬ M'.tail y)
      (fun x hx => hP x hx Not)).symm
  · exact (cycle_card_map C.fA M'.toCombinatorialMap.faceSucc (fun x => e (C.iA x)) hinj
      {a : Fin NA | ¬ A.IsOuter a} hinv hmap ha (fun x => A.tail x) (fun y => M'.tail y)
      (fun x hx => hP x hx id)).symm

theorem faceType_relabelG_iB {b : Fin NB} (hb : ¬ B.IsOuter b)
    (hM : ∀ d, ¬ (relabelG e C.glueMap).missing d) :
    faceType (relabelG e C.glueMap) hM (e (C.iB b)) = faceType B C.nmB b := by
  set M' := relabelG e C.glueMap
  have hinv : ∀ x ∈ {b : Fin NB | ¬ B.IsOuter b}, C.fB x ∈ {b : Fin NB | ¬ B.IsOuter b} :=
    fun x hx h => hx (C.isOuter_fB.mp h)
  have hmap : ∀ x ∈ {b : Fin NB | ¬ B.IsOuter b},
      (fun x => e (C.iB x)) (C.fB x) = M'.toCombinatorialMap.faceSucc ((fun x => e (C.iB x)) x) := by
    intro x hx
    simp only
    rw [relabelG_faceSucc, C.glueMap_faceSucc, C.phiP_iB_inner hx]
  have hinj : Function.Injective (fun x => e (C.iB x)) := e.injective.comp C.iB_injective
  have hP : ∀ x ∈ {b : Fin NB | ¬ B.IsOuter b}, ∀ (s : Prop → Prop),
      (s (M'.tail (e (C.iB x))) ↔ s (B.tail x)) := by
    intro x hx s
    have : M'.tail (e (C.iB x)) ↔ B.tail x := by
      have h1 : M'.tail (e (C.iB x)) ↔ C.glueMap.tail (C.iB x) := by
        change C.glueMap.tail (e.symm (e (C.iB x))) ↔ _
        rw [Equiv.symm_apply_apply]
      exact h1.trans (C.tail_iB hx)
    rw [propext this]
  unfold faceType
  refine Prod.ext ?_ ?_
  · exact (cycle_card_map C.fB M'.toCombinatorialMap.faceSucc (fun x => e (C.iB x)) hinj
      {b : Fin NB | ¬ B.IsOuter b} hinv hmap hb (fun x => ¬ B.tail x) (fun y => ¬ M'.tail y)
      (fun x hx => hP x hx Not)).symm
  · exact (cycle_card_map C.fB M'.toCombinatorialMap.faceSucc (fun x => e (C.iB x)) hinj
      {b : Fin NB | ¬ B.IsOuter b} hinv hmap hb (fun x => B.tail x) (fun y => M'.tail y)
      (fun x hx => hP x hx id)).symm

/-- **(2.20).** The inner faces of type `(p, q)` of the glue are those of `A` and of `B`. -/
theorem faceCount_relabelG_glue (hM : ∀ d, ¬ (relabelG e C.glueMap).missing d) (p q : ℕ) :
    faceCount (relabelG e C.glueMap) hM p q = faceCount A C.nmA p q + faceCount B C.nmB p q := by
  set M' := relabelG e C.glueMap with hM'
  rw [faceCount_eq_ncard, faceCount_eq_ncard, faceCount_eq_ncard]
  set TA : Set (Fin NA) := {d | ¬ A.IsOuter d ∧ faceType A C.nmA d = (p, q)} with hTA
  set TB : Set (Fin NB) := {d | ¬ B.IsOuter d ∧ faceType B C.nmB d = (p, q)} with hTB
  set TG : Set (Fin N) := {d | ¬ M'.IsOuter d ∧ faceType M' hM d = (p, q)} with hTG
  have hinjA : Function.Injective (fun x => e (C.iA x)) := e.injective.comp C.iA_injective
  have hinjB : Function.Injective (fun x => e (C.iB x)) := e.injective.comp C.iB_injective
  have hinvA : ∀ x ∈ TA, C.fA x ∈ TA := fun x hx =>
    ⟨fun h => hx.1 (C.isOuter_fA.mp h), by rw [← hx.2]; exact faceType_faceSucc A C.nmA x⟩
  have hinvB : ∀ x ∈ TB, C.fB x ∈ TB := fun x hx =>
    ⟨fun h => hx.1 (C.isOuter_fB.mp h), by rw [← hx.2]; exact faceType_faceSucc B C.nmB x⟩
  have hmapA : ∀ x ∈ TA, (fun x => e (C.iA x)) (C.fA x) =
      M'.toCombinatorialMap.faceSucc ((fun x => e (C.iA x)) x) := by
    intro x hx
    simp only
    rw [relabelG_faceSucc, C.glueMap_faceSucc, C.phiP_iA_inner hx.1]
  have hmapB : ∀ x ∈ TB, (fun x => e (C.iB x)) (C.fB x) =
      M'.toCombinatorialMap.faceSucc ((fun x => e (C.iB x)) x) := by
    intro x hx
    simp only
    rw [relabelG_faceSucc, C.glueMap_faceSucc, C.phiP_iB_inner hx.1]
  have eA := ncard_cycMeet_eq C.fA M'.toCombinatorialMap.faceSucc (fun x => e (C.iA x)) hinjA TA
    _ hinvA hmapA rfl
  have eB := ncard_cycMeet_eq C.fB M'.toCombinatorialMap.faceSucc (fun x => e (C.iB x)) hinjB TB
    _ hinvB hmapB rfl
  have hSA : ∀ y ∈ (fun x => e (C.iA x)) '' TA, M'.toCombinatorialMap.faceSucc y ∈
      (fun x => e (C.iA x)) '' TA := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hinvA x hx, hmapA x hx⟩
  have hSB : ∀ y ∈ (fun x => e (C.iB x)) '' TB, M'.toCombinatorialMap.faceSucc y ∈
      (fun x => e (C.iB x)) '' TB := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hinvB x hx, hmapB x hx⟩
  have hdis : Disjoint ((fun x => e (C.iA x)) '' TA) ((fun x => e (C.iB x)) '' TB) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact C.iA_ne_iB_inner ha.1 hb.1 (e.injective hab).symm
  have hTGeq : TG = (fun x => e (C.iA x)) '' TA ∪ (fun x => e (C.iB x)) '' TB := by
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      obtain ⟨d, rfl⟩ := e.surjective y
      have hd : ¬ C.glueMap.IsOuter d := fun h => hy1 ((relabelG_isOuter e C.glueMap d).mpr h)
      rcases C.inner_cases hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · left
        exact ⟨a, ⟨ha, by rw [← C.faceType_relabelG_iA e ha hM]; exact hy2⟩, rfl⟩
      · right
        exact ⟨b, ⟨hb, by rw [← C.faceType_relabelG_iB e hb hM]; exact hy2⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨fun h => C.inner_iA ha.1 ((relabelG_isOuter e C.glueMap _).mp h),
          by rw [C.faceType_relabelG_iA e ha.1 hM]; exact ha.2⟩
      · exact ⟨fun h => C.inner_iB hb.1 ((relabelG_isOuter e C.glueMap _).mp h),
          by rw [C.faceType_relabelG_iB e hb.1 hM]; exact hb.2⟩
  rw [hTGeq, ncard_cycMeet_union M'.toCombinatorialMap.faceSucc hSA hdis, eA, eB]

end SeamCfg

end CutGlue

end BipolarBusemann

end
