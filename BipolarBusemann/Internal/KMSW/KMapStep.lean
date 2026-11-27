module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMapPlanar

/-!
# KMSW procedure: the local description of one step on the map (packet K1, gluing)

How `kmap (s.step t)` is obtained from `kmap s`: the darts of `s` are the first `2|E|` darts of `s.step t`,
the edge involution is `d xor 1` throughout, the vertex ids / orientations / missing flags of the old edges are
unchanged (except that, in case (a) of the east step, the edge `UR[0]` becomes present), and the `phi`-cycles
of `s.step t` are obtained from those of `s` by the following explicit list surgery, where
`lam = |E| + m` is the new active edge:

* east, case (a): the cycles are unchanged (the edge moves from `UR` to `UL`);
* east, case (b): the two new darts `2|E|`, `2|E| + 1` are inserted into the outer cycle after the forward
  dart of the old active edge;
* face: the forward darts of the consumed block `UL[j:]` leave the outer cycle for the new face cycle, the outer
  cycle receives `2 lam` and the forward darts of the `y` new `UR` edges, and the backward darts of the `m` new
  `LL` edges are appended after those of `LL`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- East step, case (a): the cycles are unchanged. -/
theorem cycles_stepEast_cons (s : KState) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    s.stepEast.cycles = s.cycles := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  simp [cycles, outerCycle, hUL, hUR', hLR, hLL, hfa, hUR]

/-- East step, case (a): the `phi` permutation is unchanged. -/
theorem phi?_stepEast_cons (s : KState) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') (d : ℕ) :
    s.stepEast.phi? d = s.phi? d := by
  unfold phi?; rw [cycles_stepEast_cons s hUR]

/-- East step, case (b): two new darts are inserted into the outer cycle after the old active dart. -/
theorem cycles_stepEast_nil (s : KState) (hUR : s.UR = []) :
    s.stepEast.cycles =
      (s.UL.map (2 * ·) ++ [2 * s.E.length, 2 * s.E.length + 1] ++ s.LR.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1)) :: s.faces.map faceCycle := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  simp [cycles, outerCycle, hUL, hUR', hLR, hLL, hfa]

/-- East step, case (b): the old outer cycle is `UL ++ rest`, the new one is `UL ++ [new darts] ++ rest`. -/
theorem outerCycle_stepEast_nil (s : KState) (hUR : s.UR = []) :
    s.outerCycle = s.UL.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) := by
  simp [outerCycle, hUR]

/-- Face step: the new outer cycle and the new face cycle. -/
theorem cycles_stepFace (s : KState) (x y : ℕ) :
    (s.stepFace x y).cycles =
      ((s.UL.take (fj s x) ++ [s.E.length + fm s x]).map (2 * ·) ++
        ((List.range y).map (fun i => s.E.length + fm s x + 1 + i) ++ s.UR).map (2 * ·) ++
        s.LR.reverse.map (2 * · + 1) ++
        (((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.LL).reverse.map (2 * · + 1))) ::
      (s.faces.map faceCycle ++
        [faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
          (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i))]) := by
  simp [cycles, outerCycle, stepFace_UL, stepFace_UR, stepFace_LR, stepFace_LL, stepFace_faces]

/-- The old outer cycle in the same coordinates: the consumed block `UL[j:]` sits between `UL[:j]` and `UR`. -/
theorem outerCycle_split (s : KState) (j : ℕ) :
    s.outerCycle = (s.UL.take j).map (2 * ·) ++ (s.UL.drop j).map (2 * ·) ++ s.UR.map (2 * ·) ++
      s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1) := by
  conv_lhs => rw [outerCycle, ← List.take_append_drop j s.UL]
  simp [List.map_append, List.append_assoc]

/-- A step only changes the `missing` flag of an old edge in case (a) of the east step, for the edge `UR[0]`. -/
theorem step_missing_old {s : KState} (hi : Inv s) (t : Step) {f : ℕ} (hf : f < s.E.length)
    (hne : ((s.step t).edge f).missing ≠ (s.edge f).missing) :
    t = Step.east ∧ s.UR.head? = some f := by
  cases t with
  | east =>
    refine ⟨rfl, ?_⟩
    have hne' : (s.stepEast.edge f).missing ≠ (s.edge f).missing := hne
    cases hUR : s.UR with
    | nil =>
      obtain ⟨hE, _⟩ := stepEast_nil_fields s hUR
      exact absurd (by simp [edge_def, hE, List.getElem?_append_left hf]) hne'
    | cons e UR' =>
      by_cases hfe : f = e
      · simp [hfe]
      · exact absurd ((stepEast_cons_edge hi.wf hUR).2.1 f hfe) hne'
  | face x y => exact absurd (show ((s.stepFace x y).edge f).missing = _ by rw [face_old s x y hf]) hne

end KState

end BipolarBusemann

end
