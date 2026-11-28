module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLocal
public import BipolarBusemann.Internal.Quadrant.InfGeodStable

/-!
# The rightmost directed path of a bead follows the rightmost out-edge of the stage (packet G4c, part 10)

`rightOut_of_rightmost`: for a map `M` that is `KIso` to the stage `m` at a cut time, every dart `r` of a
rightmost directed path is the rightmost outgoing dart of the stage `m` at its tail
(`isRightOut_kiso` translates the stage rule `isRightOut` into the rule of `rightmost_local`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem isRightOut_kiso (K : KIso (stageN ζ m) M) (q : Fin N) :
    (stageN ζ m).isRightOut (K.e q).1 = true ↔ M.tail q ∧
      (M.IsOuter (M.edgeInv q) ∨ M.toCombinatorialMap.rot⁻¹ q = q ∨
        ¬ M.tail (M.toCombinatorialMap.rot⁻¹ q)) := by
  have hp : (stageN ζ m).presentFwd (K.e q).1 = true ↔ M.tail q := (K.tail q).symm
  have hα : (K.e q).1 ^^^ 1 ∈ (stageN ζ m).outerCycle ↔ M.IsOuter (M.edgeInv q) := by
    rw [← K.edgeInv q]; exact (outer_iff_mem K _).symm
  have hn : (stageN ζ m).rightNb (K.e q).1 = some (K.e (M.toCombinatorialMap.rot⁻¹ q)).1 := by
    unfold KState.rightNb
    rw [← K.edgeInv q, K.phi (M.edgeInv q), CutSetup.rotinv_apply]
  have e1 : (K.e (M.toCombinatorialMap.rot⁻¹ q)).1 = (K.e q).1 ↔
      M.toCombinatorialMap.rot⁻¹ q = q :=
    ⟨fun h => K.e.injective (Subtype.ext h), fun h => by rw [h]⟩
  have e2 : (stageN ζ m).presentFwd (K.e (M.toCombinatorialMap.rot⁻¹ q)).1 = true ↔
      M.tail (M.toCombinatorialMap.rot⁻¹ q) := (K.tail _).symm
  unfold KState.isRightOut
  rw [hn]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
  rw [hp, hα, e1]
  have e3 : (stageN ζ m).presentFwd (K.e (M.toCombinatorialMap.rot⁻¹ q)).1 = false ↔
      ¬ M.tail (M.toCombinatorialMap.rot⁻¹ q) := by
    rw [← e2]; simp
  rw [e3]

section

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hb : IsBipolar M)
  (K : KIso (stageN ζ m) M)

include hb

/-- Every dart of the rightmost directed path is the rightmost out-dart of the stage at its tail. -/
theorem rightOut_of_rightmost {s x t : MapVertex M} {Lx R : List (Fin N)}
    (hs : IsSourceV M s) (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx)
    (hR : IsRightmostDirected M x t Lx R) {r : Fin N} (hr : r ∈ R) :
    (stageN ζ m).rightOut (vid (KState.good_stageN ζ m) K (dartTailVertex M r)) =
      some (eid K r) := by
  obtain ⟨hl1, hl2⟩ := rightmost_local hb hs ht hLx hR hr
  have hrt : M.tail r := (hR.1.1.1 r hr).2
  have hmem : ∀ y, y ∈ ((stageN ζ m).outDarts
      (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter (stageN ζ m).isRightOut ↔
      y = (K.e r).1 := by
    intro y
    simp only [List.mem_filter, KState.mem_outDarts]
    constructor
    · rintro ⟨⟨hlt, hpf, hvt⟩, hro⟩
      set q := K.e.symm (⟨y, hlt⟩ : (stageN ζ m).Dart) with hq
      have hqy : (K.e q).1 = y := congrArg (fun z : (stageN ζ m).Dart => z.1)
        (K.e.apply_symm_apply (⟨y, hlt⟩ : (stageN ζ m).Dart))
      rw [← hqy] at hro hvt
      obtain ⟨hqt, hloc⟩ := (isRightOut_kiso K q).mp hro
      have hv : dartTailVertex M q = dartTailVertex M r :=
        vid_inj (KState.good_stageN ζ m) K (by rw [vid_tail]; exact hvt)
      by_cases hqr : q = r
      · rw [← hqy, hqr]
      · exact absurd hloc (hl2 q hqt hv hqr)
    · rintro rfl
      refine ⟨⟨(K.e r).2, ?_, ?_⟩, ?_⟩
      · exact (K.tail r).mp hrt
      · rw [← vid_tail (KState.good_stageN ζ m) K r]
      · exact (isRightOut_kiso K r).mpr ⟨hrt, hl1⟩
  have hnd := (KState.outDarts_nodup (stageN ζ m)
    (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter (stageN ζ m).isRightOut
  unfold KState.rightOut
  generalize ((stageN ζ m).outDarts (vid (KState.good_stageN ζ m) K (dartTailVertex M r))).filter
    (stageN ζ m).isRightOut = L at hmem hnd
  have hL1 : L = [(K.e r).1] := by
    rcases L with _ | ⟨a, t⟩
    · exact absurd ((hmem _).mpr rfl) (by simp)
    · have ha : a = (K.e r).1 := (hmem a).mp (by simp)
      subst ha
      have : t = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have := (hmem y).mp (by simp [hy])
        subst this
        exact (List.nodup_cons.mp hnd).1 hy
      rw [this]
  rw [hL1]
  rfl

end

end BipolarBusemann.Internal.Quadrant

end
