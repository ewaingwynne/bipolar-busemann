module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RulePhi
public import BipolarBusemann.Internal.Infinite.LamId

/-!
# Values of `phi` created by one KMSW step, and face cycles (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rl_lt_of_phi? {s : KState} (hs : Inv s) {d y : ℕ} (h : s.phi? d = some y) :
    d < 2 * s.E.length := by
  unfold phi? at h
  obtain ⟨c, hc, h2⟩ := Option.bind_eq_some_iff.mp h
  have hc1 := List.mem_of_find?_eq_some hc
  have hc2 : d ∈ c := by simpa using List.find?_some hc
  exact CycPart.lt_of_cyc hs.wf.perm hc1 hc2

theorem rl_UL_split {s : KState} (hs : Inv s) : ∃ X, s.UL = X ++ [s.active] := by
  have hne : s.UL ≠ [] := hs.wf.ne
  refine ⟨s.UL.dropLast, ?_⟩
  unfold active
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  simp [List.dropLast_append_getLast hne]

/-- East step of case (a): the new active dart follows the old one. -/
theorem rl_phi?_east_cons {s : KState} (hs : Inv s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    s.stepEast.phi? (2 * s.active) = some (2 * e) := by
  rw [phi?_stepEast_cons s hUR]
  obtain ⟨X, hX⟩ := rl_UL_split hs
  have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
  have hnd := rl_nodup hs
  have hO : s.outerCycle = X.map (2 * ·) ++ 2 * s.active :: 2 * e ::
      (UR'.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1)) := by
    simp only [outerCycle, hUR]
    rw [hX]
    simp [List.append_assoc]
  have hnodO : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ hOc
  rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]

/-- East step of case (b): the new edge `E` is the new active edge, `phi (2·active) = 2E`,
`phi (2E) = 2E + 1` and `phi (2E + 1) = 2 z + 1` for the last `z` of `LR`. -/
theorem rl_phi?_east_nil {s : KState} (hs : Inv s) (hUR : s.UR = []) {z : ℕ}
    (hz : s.LR.getLast? = some z) :
    s.stepEast.phi? (2 * s.active) = some (2 * s.E.length) ∧
    s.stepEast.phi? (2 * s.E.length) = some (2 * s.E.length + 1) ∧
    s.stepEast.phi? (2 * s.E.length + 1) = some (2 * z + 1) := by
  obtain ⟨X, hX⟩ := rl_UL_split hs
  obtain ⟨Z, hZ⟩ := List.getLast?_eq_some_iff.mp hz
  have hnd := rl_nodup (hs.stepEast_nil hUR)
  have hOc : s.stepEast.outerCycle ∈ s.stepEast.cycles := by simp [cycles]
  have hnodO : s.stepEast.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ hOc
  have hO : s.stepEast.outerCycle = X.map (2 * ·) ++ 2 * s.active :: 2 * s.E.length ::
      ((2 * s.E.length + 1) :: ((2 * z + 1) :: (Z.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1)))) := by
    have := cycles_stepEast_nil s hUR
    simp only [cycles] at this
    rw [(List.cons.inj this).1]
    rw [hX, hZ]
    simp [List.append_assoc]
  have hO2 : s.stepEast.outerCycle = (X.map (2 * ·) ++ [2 * s.active]) ++ 2 * s.E.length ::
      (2 * s.E.length + 1) :: ((2 * z + 1) :: (Z.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1))) := by rw [hO]; simp
  have hO3 : s.stepEast.outerCycle = (X.map (2 * ·) ++ [2 * s.active, 2 * s.E.length]) ++
      (2 * s.E.length + 1) :: (2 * z + 1) :: (Z.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1)) := by rw [hO]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]
  · rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO2]
  · rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO3]

/-- The reverse dart of a missing edge on the left boundary of a recorded face is followed by a reverse
dart on the face cycle. -/
theorem rl_odd_of_face {s : KState} (hs : Inv s) {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) {e : ℕ}
    (he : e ∈ rl.2.tail) : ∃ z, s.phi? (2 * e + 1) = some (2 * z + 1) := by
  have hnd := rl_nodup hs
  have hcm : faceCycle rl ∈ s.cycles := by
    simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have hnodc : (faceCycle rl).Nodup := (List.nodup_flatten.mp hnd).1 _ hcm
  obtain ⟨lam', ms, hms⟩ : ∃ lam' ms, rl.2 = lam' :: ms := by
    cases h : rl.2 with
    | nil => simp [h] at he
    | cons a l => exact ⟨a, l, rfl⟩
  rw [hms] at he
  have he' : e ∈ ms.reverse := by simpa using he
  obtain ⟨A, B, hAB⟩ := List.append_of_mem he'
  have hcyc : faceCycle rl = rl.1.map (2 * ·) ++ A.map (2 * · + 1) ++ (2 * e + 1) ::
      ((B ++ [lam']).map (2 * · + 1)) := by
    unfold faceCycle
    rw [hms]
    simp only [List.reverse_cons, hAB]
    simp [List.append_assoc]
  cases hB : B ++ [lam'] with
  | nil => simp at hB
  | cons b B' =>
    rw [hB] at hcyc
    refine ⟨b, ?_⟩
    rw [rl_phi?_of_mem hnd hcm (by rw [hcyc]; simp), CycPart.rl_nxt_pair hnodc
      (X := rl.1.map (2 * ·) ++ A.map (2 * · + 1)) (Y := B'.map (2 * · + 1)) (a := 2 * e + 1) (b := 2 * b + 1)
      (by rw [hcyc]; simp)]

end KState

end BipolarBusemann

end
