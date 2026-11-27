module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR12

/-!
# The face case of `peel_isQ1`: the plan and junction-regularity (packet K5c, part 13)

`facePlan`, the hypotheses `FaceHyp` (the data of `IsQ.face_data`), the external lists, and
junction-regularity (`FaceHyp.junc`), from the list-level splice lemma `junc_of_splice3`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

/-- Junction-regularity from a double splice: `O = A ++ X ++ B` and `C = F ++ Y` are `φ`-cycles and the new
list is `A ++ F ++ B`.  Besides `ψ e = φ e` there are two junctions: at `e` with `ψ e = F.head` (`φ e = α yl`),
and at `e = F.last` (`ψ e = φ xl`, `φ e = α xl`). -/
theorem junc_of_splice3 {φ ψ : Equiv.Perm D} {α : D → D} {A F B X Y : List D}
    (hO : IsCycleList φ (A ++ X ++ B)) (hC : IsCycleList φ (F ++ Y)) (hN : IsCycleList ψ (A ++ F ++ B))
    (hF : F ≠ []) (hB : B ≠ []) {xl xh yl yh fh fl : D} (hxl : X.getLast? = some xl)
    (hxh : X.head? = some xh) (hyl : Y.getLast? = some yl) (hyh : Y.head? = some yh)
    (hfh : F.head? = some fh) (hfl : F.getLast? = some fl)
    (hα1 : α yl = xh) (hα2 : α xl = yh) :
    ∀ e ∈ A ++ F ++ B, ψ e = φ e ∨ (ψ e = fh ∧ ψ e = φ yl ∧ φ e = α yl) ∨
      (e = fl ∧ ψ e = φ xl ∧ φ e = α xl) := by
  intro e he
  obtain ⟨b0, hb0⟩ : ∃ b0, B.head? = some b0 := ⟨B.head hB, List.head?_eq_head hB⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, B.getLast? = some b1 := ⟨B.getLast hB, List.getLast?_eq_getLast_of_ne_nil hB⟩
  have hCw : φ yl = fh :=
    hC.apply_of_wrap ⟨by simp [List.getLast?_append, hyl], by simp [List.head?_append, hfh]⟩
  rcases hN.lin_or_wrap he with hl | hw
  · rcases lin_append hl with h1 | h1 | ⟨h1, h2⟩
    · rcases lin_append h1 with h3 | h3 | ⟨h3, h4⟩
      · left
        rw [hN.apply_of_lin (lin_append_left B (lin_append_left F h3)),
          hO.apply_of_lin (lin_append_left B (lin_append_left X h3))]
      · left
        rw [hN.apply_of_lin (lin_append_left B (lin_append_right A h3)),
          hC.apply_of_lin (lin_append_left Y h3)]
      · right; left
        have hN1 := hN.apply_of_lin (lin_append_left B (lin_append_cross h3 h4))
        have hψ : ψ e = fh := by
          rw [hN1]; rw [hfh] at h4; exact (Option.some.inj h4).symm
        refine ⟨hψ, by rw [hψ, hCw], ?_⟩
        rw [hO.apply_of_lin (lin_append_left B (lin_append_cross h3 hxh)), hα1]
    · left
      rw [hN.apply_of_lin (lin_append_right (A ++ F) h1),
        hO.apply_of_lin (lin_append_right (A ++ X) h1)]
    · right; right
      have hef : e = fl := by
        have : (A ++ F).getLast? = some fl := by simp [List.getLast?_append, hfl]
        rw [this] at h1; exact (Option.some.inj h1).symm
      have hN1 := hN.apply_of_lin (lin_append_cross h1 h2)
      refine ⟨hef, ?_, ?_⟩
      · rw [hN1, hO.apply_of_lin (lin_append_cross (A := A ++ X) (by simp [List.getLast?_append, hxl]) h2)]
      · rw [hα2, hef]
        exact hC.apply_of_lin (lin_append_cross hfl hyh)
  · by_cases hA : A = []
    · subst hA
      right; left
      have h1 : B.getLast? = some e := by simpa [List.getLast?_append, hb1] using hw.1
      have h2 := hw.2
      simp only [List.nil_append, List.head?_append, hfh, Option.some_or] at h2
      have hψ : ψ e = fh := (Option.some.inj h2).symm
      refine ⟨hψ, by rw [hψ, hCw], ?_⟩
      rw [hO.apply_of_wrap (b := xh) ⟨by simp [List.getLast?_append, h1], by simp [List.head?_append, hxh]⟩, hα1]
    · left
      obtain ⟨a0, ha0⟩ : ∃ a0, A.head? = some a0 := ⟨A.head hA, List.head?_eq_head hA⟩
      have h1 : B.getLast? = some e := by simpa [List.getLast?_append, hb1] using hw.1
      have h2 : A.head? = some (ψ e) := by simpa [List.head?_append, ha0] using hw.2
      rw [hN.apply_of_wrap hw]
      refine (hO.apply_of_wrap ⟨?_, ?_⟩).symm
      · simp [List.getLast?_append, h1]
      · simp [List.head?_append, h2]

/-- The explicit plan of the face case, `y = |bwd|`. -/
def facePlan (M : QMap D) (l : D) (U fwd : List D) (y : ℕ) : Plan D :=
  ⟨.face (fwd.length - 1) y, l :: M.UR.take y, M.miss, U ++ fwd, M.UR.drop y, M.LR, []⟩

/-- The hypotheses of the face case (the data of `IsQ.face_data`). -/
structure FaceHyp (M : QMap D) (l : D) (U fwd bwd : List D) : Prop where
  isQ : M.IsQ
  LL : M.LL = []
  UL : M.UL = U ++ [l]
  hc : peelCaseAt M l = .face
  hr : faceRuns M l = (fwd, bwd)
  fwd_ne : fwd ≠ []
  fwd_tail : ∀ d ∈ fwd, M.B.tail d
  bwd_tail : ∀ d ∈ bwd, ¬ M.B.tail d
  cyc : IsCycleList M.B.toCombinatorialMap.faceSucc
    (fwd ++ bwd ++ [M.B.toCombinatorialMap.edgeInv l])
  len : bwd.length ≤ M.UR.length
  rev : bwd.reverse = (M.UR.take bwd.length).map M.B.toCombinatorialMap.edgeInv

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem hl : M.UL.getLast? = some l := by rw [hh.UL]; simp

theorem plan_eq : planAt M l = facePlan M l U fwd bwd.length := by
  rw [planAt_face hh.hc, hh.hr, hh.UL]
  simp [facePlan, hh.LL]

theorem outer_eq : M.outerList = U ++ (l :: M.UR.take bwd.length) ++
    (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv) := by
  have h1 := List.take_append_drop bwd.length M.UR
  simp only [outerList, hh.UL, hh.LL, List.reverse_nil, List.map_nil, List.append_nil]
  simp only [List.append_assoc, List.cons_append, List.singleton_append]
  rw [← List.append_assoc (List.take _ _), h1]
  simp

theorem newOuter_eq : (facePlan M l U fwd bwd.length).newOuter M = U ++ fwd ++
    (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv) := by
  simp [Plan.newOuter, facePlan]

theorem remE_eq : (facePlan M l U fwd bwd.length).remE = l :: M.UR.take bwd.length := rfl

theorem T_length : (M.UR.take bwd.length).length = bwd.length := by
  simp only [List.length_take]; exact min_eq_left hh.len

end FaceHyp

end QMap

end BipolarBusemann

end
