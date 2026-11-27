module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicPath
public import BipolarBusemann.Internal.CutGlue.PiecesSide

/-!
# Vertices of simple dart paths (packet CG6, part 2)

For a simple dart path `P` the tail vertices of its darts are pairwise distinct (`tail_inj`) and so
are their head vertices (`head_inj`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The vertex list of a dart list: the tails followed by the head of the last dart. -/
def vsList (M : DirectedMapWithMissing (Fin N)) (L : List (Fin N)) : List (MapVertex M) :=
  L.map (dartTailVertex M) ++ (L.getLast?.map (dartHeadVertex M)).toList

theorem head_mem_vsList_tail {L : List (Fin N)}
    (hc : L.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d')) :
    ∀ q ∈ L, dartHeadVertex M q ∈ (vsList M L).tail := by
  induction L with
  | nil => intro q hq; simp at hq
  | cons a L' ih =>
    intro q hq
    cases L' with
    | nil =>
      simp only [List.mem_singleton] at hq
      subst hq
      simp [vsList]
    | cons b L'' =>
      rw [List.isChain_cons_cons] at hc
      have e : dartHeadVertex M a = dartTailVertex M b := (head_eq_tail_iff M a b).mp hc.1
      have hv : vsList M (a :: b :: L'') = dartTailVertex M a :: vsList M (b :: L'') := by
        simp [vsList, List.getLast?_cons_cons]
      rw [hv, List.tail_cons]
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [e]; simp [vsList]
      · exact List.mem_of_mem_tail (ih hc.2 q hq')

theorem head_inj_aux {L : List (Fin N)}
    (hc : L.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d'))
    (hn : (vsList M L).Nodup) {p q : Fin N} (hp : p ∈ L) (hq : q ∈ L)
    (h : dartHeadVertex M p = dartHeadVertex M q) : p = q := by
  induction L with
  | nil => simp at hp
  | cons a L' ih =>
    cases L' with
    | nil =>
      simp only [List.mem_singleton] at hp hq
      rw [hp, hq]
    | cons b L'' =>
      rw [List.isChain_cons_cons] at hc
      have e : dartHeadVertex M a = dartTailVertex M b := (head_eq_tail_iff M a b).mp hc.1
      have hv : vsList M (a :: b :: L'') = dartTailVertex M a :: vsList M (b :: L'') := by
        simp [vsList, List.getLast?_cons_cons]
      rw [hv] at hn
      have hn' := (List.nodup_cons.mp hn).2
      have hfirst : dartTailVertex M b ∉ (vsList M (b :: L'')).tail := by
        have : vsList M (b :: L'') = dartTailVertex M b :: (vsList M (b :: L'')).tail := by
          simp [vsList]
        rw [this] at hn'
        exact (List.nodup_cons.mp hn').1
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exfalso
        apply hfirst
        rw [← e, h]
        exact head_mem_vsList_tail hc.2 q hq'
      · exfalso
        apply hfirst
        rw [← e, ← h]
        exact head_mem_vsList_tail hc.2 p hp'
      · exact ih hc.2 hn' hp' hq'

namespace CutSetup

variable {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
  (h : CutSetup M P side s t)

include h

theorem tail_inj {p q : Fin N} (hp : p ∈ P) (hq : q ∈ P)
    (hv : dartTailVertex M p = dartTailVertex M q) : p = q := by
  have hn : (P.map (dartTailVertex M)).Nodup := (List.nodup_append.mp h.simple.2).1
  exact List.inj_on_of_nodup_map hn hp hq hv

theorem head_inj {p q : Fin N} (hp : p ∈ P) (hq : q ∈ P)
    (hv : dartHeadVertex M p = dartHeadVertex M q) : p = q :=
  head_inj_aux h.simple.1.2 h.simple.2 hp hq hv

theorem head_ne_src {q : Fin N} (hq : q ∈ P) : dartHeadVertex M q ≠ s := by
  intro e
  apply h.src
  refine ⟨dartTailVertex M q, ?_⟩
  rw [← e]
  exact FaceShape.step_of_tail h.noMissing (h.tail_of_mem hq)

theorem tail_ne_snk {q : Fin N} (hq : q ∈ P) : dartTailVertex M q ≠ t := by
  intro e
  apply h.snk
  refine ⟨dartHeadVertex M q, ?_⟩
  rw [← e]
  exact FaceShape.step_of_tail h.noMissing (h.tail_of_mem hq)

end CutSetup

end CutGlue

end BipolarBusemann

end
