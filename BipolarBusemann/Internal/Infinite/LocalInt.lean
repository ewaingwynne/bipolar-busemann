module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.LocalPhi

/-!
# Interior vertices (packet LL-B1)

Facts about vertices that are not on the outer cycle, and the orbit argument: the darts at the image of an
interior vertex are exactly the images of the darts at the vertex.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem outer_en {s : KState} (h : Good s) {d : ℕ} (hd : d ∈ s.outerCycle) :
    ∃ d'' ∈ s.outerCycle, s.vt d'' = s.en d := by
  have hlt : d < 2 * s.E.length := CycPart.lt_of_cyc h.perm (outerCycle_mem_cycles s) hd
  refine ⟨(phiOf h ⟨d, hlt⟩).1, ?_, Good.vt_phi h ⟨d, hlt⟩⟩
  rw [phiOf]
  exact CycPart.phiPerm_mem h.perm (outerCycle_mem_cycles s) ⟨d, hlt⟩ hd

theorem IntV.not_outer {s : KState} {v d : ℕ} (hv : IntV s v) (hd : s.vt d = v) :
    d ∉ s.outerCycle := fun ho => hv d ho hd

theorem IntV.xor1_not_outer {s : KState} (h : Good s) {v d : ℕ} (hv : IntV s v) (hd : s.vt d = v) :
    (d ^^^ 1) ∉ s.outerCycle := by
  intro ho
  obtain ⟨d'', hd'', he⟩ := outer_en h ho
  have : s.en (d ^^^ 1) = s.vt d := by
    have := vt_xor1 s (d ^^^ 1)
    rw [xor1_xor1] at this
    exact this.symm
  exact hv d'' hd'' (by rw [he, this, hd])

theorem IntV.present {s : KState} (h : Good s) {v d : ℕ} (hv : IntV s v) (hd : s.vt d = v)
    (hlt : d < 2 * s.E.length) : (s.edge (d / 2)).missing = false := by
  by_contra hm
  have hm' : (s.edge (d / 2)).missing = true := by simpa using hm
  rcases miss_mem_outer h hlt hm' with ho | ho
  · exact hv.not_outer hd ho
  · exact hv.xor1_not_outer h hd ho

theorem rot_vt {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.vt ((kmapCM s h).rot d).1 = s.vt d.1 := Good.vt_rot h d

/-- The orbit argument: every dart of `S` at the vertex of the image of a dart of an interior vertex is
the image of a dart at the interior vertex. -/
theorem Loc.orbit {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {v : ℕ} (hv : IntV s v) {d0 : ℕ} (hd0 : d0 < 2 * s.E.length) (h0 : s.vt d0 = v)
    {d'' : ℕ} (hd'' : d'' < 2 * S.E.length) (hv'' : S.vt d'' = S.vt (pD π d0)) :
    ∃ d, ∃ hd : d < 2 * s.E.length, s.vt d = v ∧ d'' = pD π d := by
  have hlt0 : pD π d0 < 2 * S.E.length := pD_lt h.lt hd0
  have hsc := (Good.vt_eq_iff hS (x := ⟨pD π d0, hlt0⟩) (y := ⟨d'', hd''⟩)).mp hv''.symm
  obtain ⟨k, hk⟩ := hsc.exists_pow_eq'
  have key : ∀ k : ℕ, ∃ d, ∃ hd : d < 2 * s.E.length, s.vt d = v ∧
      (((kmapCM S hS).rot ^ k) ⟨pD π d0, hlt0⟩).1 = pD π d := by
    intro k
    induction k with
    | zero => exact ⟨d0, hd0, h0, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd, hvd, hkd⟩ := ih
      have hno := hv.not_outer hvd
      obtain ⟨hlt, _, _, hinv⟩ := Loc.phi_transport hs hS h hd hno
      have e1 := leftNb_eq_rot hs ⟨d, hd⟩
      have e2 := leftNb_eq_rot hS ⟨pD π d, hlt⟩
      have hx : (((kmapCM S hS).rot ^ k) ⟨pD π d0, hlt0⟩) = ⟨pD π d, hlt⟩ := Fin.ext hkd
      refine ⟨((kmapCM s hs).rot ⟨d, hd⟩).1, ((kmapCM s hs).rot ⟨d, hd⟩).2, ?_, ?_⟩
      · rw [rot_vt hs ⟨d, hd⟩]; exact hvd
      · rw [pow_succ', Equiv.Perm.mul_apply, hx]
        unfold leftNb at e1 e2
        rcases hp : s.phiInv? d with _ | p
        · rw [hp] at e1; simp at e1
        · rw [hp] at e1
          rw [hinv, hp] at e2
          simp only [Option.map_some, Option.some.injEq] at e1 e2
          rw [← e1, ← e2, pD_xor1]
  obtain ⟨d, hd, hvd, hkd⟩ := key k
  exact ⟨d, hd, hvd, by rw [← hkd, hk.2]⟩

end KState

end BipolarBusemann

end
