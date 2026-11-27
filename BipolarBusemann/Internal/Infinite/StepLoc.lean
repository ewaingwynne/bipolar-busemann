module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.LocalOut

/-!
# One step preserves the structure at interior vertices (packet LL-B1, (M1) core)

A step is a `Loc` embedding with the identity edge and vertex maps, the new faces being appended after the
old ones.  Hence a vertex that is not on the outer cycle stays off the outer cycle, and its leftmost and
rightmost outgoing edges do not change.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem mapFace_id (rl : List ℕ × List ℕ) : mapFace id rl = rl := by
  simp [mapFace]

theorem map_mapFace_id (l : List (List ℕ × List ℕ)) : l.map (mapFace id) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left (fun rl _ => mapFace_id rl)

theorem pD_id (d : ℕ) : pD id d = d := by
  unfold pD; simp; omega

theorem Loc.intV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length) (h0 : s.vt d0 = v) : IntV S (ψ v) := by
  intro o ho hov
  have hv' : S.vt (pD π d0) = ψ v := by rw [vt_pD h hd0, h0]
  have hlt : o < 2 * S.E.length := CycPart.lt_of_cyc hS.perm (outerCycle_mem_cycles S) ho
  obtain ⟨d, hd, hvd, rfl⟩ := Loc.orbit hs hS h hv hd0 h0 hlt (by rw [hov, hv'])
  obtain ⟨_, hno, _, _⟩ := Loc.phi_transport hs hS h hd (hv.not_outer hvd)
  exact hno ho

theorem Loc.step {s : KState} (hs : Good s) (t : Step) : Loc s (s.step t) id id := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases t with
    | east =>
      show ∃ F G, s.stepEast.faces = F ++ (s.faces.map (mapFace id) ++ G)
      refine ⟨[], [], ?_⟩
      cases hUR : s.UR with
      | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.2.2]; simp [map_mapFace_id]
      | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.2.2]; simp [map_mapFace_id]
    | face x y =>
      show ∃ F G, (s.stepFace x y).faces = F ++ (s.faces.map (mapFace id) ++ G)
      refine ⟨[], [(((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
        (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)))], ?_⟩
      rw [stepFace_faces]; simp [map_mapFace_id]
  · intro e he; exact lt_of_lt_of_le he (step_E_length_le s hs.inv t)
  · intro e he; exact (step_edge_ends s hs.inv t he).1
  · intro e he; exact (step_edge_ends s hs.inv t he).2
  · intro e he hm; exact step_present s hs.inv t he hm

theorem vt_step {s : KState} (hs : Good s) (t : Step) {d : ℕ} (hd : d < 2 * s.E.length) :
    (s.step t).vt d = s.vt d := by
  have h := vt_pD (Loc.step hs t) hd
  rw [pD_id] at h
  exact h

theorem vt_stageN (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) {d : ℕ} (hd : d < 2 * (stageN ζ a).E.length) :
    (stageN ζ b).vt d = (stageN ζ a).vt d := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have hd' : d < 2 * (stageN ζ b).E.length := by
      have := stageN_E_mono ζ hb; omega
    rw [stageN_succ, vt_step (good_stageN ζ b) _ hd', ih]

end KState

end BipolarBusemann

end
