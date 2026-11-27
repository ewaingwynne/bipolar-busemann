module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleStab
public import BipolarBusemann.Internal.Transport.RuleBridge
public import BipolarBusemann.Internal.Infinite.LocalPhi

/-!
# Stabilisation of the rules along one KMSW step (packet LL-T1, T2 for the real objects)

Non-vacuity of `Rule.Agree` for the actual stage maps: if the darts read by the rules at `λ_n` in the stage `s`
(at `s`, at `T`, on the two adjacent faces) are not on the outer cycle, the identity of darts is an `Agree`
embedding of the flag-free map of `s` into that of `s.step t`.  Hence the rule values at `λ_n` do not change
along later steps; this is the version of `Loc.phi_transport` used for the plane map.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem agree_step {s : KState} (hs : Good s) (t : Step) {r : ℕ} (hr : r < s.E.length)
    (hint : ∀ d : Fin (2 * s.E.length),
      d ∈ Rule.rotSet (ffMap s hs r hr) ∪ Rule.phiSet (ffMap s hs r hr) → d.1 ∉ s.outerCycle) :
    Rule.Agree (ffMap s hs r hr)
      (ffMap (s.step t) (hs.step t) r (lt_of_lt_of_le hr (step_E_length_le s hs.inv t)))
      (Fin.castLE (by have := step_E_length_le s hs.inv t; omega)) := by
  have hloc := Loc.step hs t
  have hpid : (pD id : ℕ → ℕ) = id := funext pD_id
  refine ⟨Fin.ext rfl, ?_, fun d _ => rfl, ?_, ?_, Fin.castLE_injective _ |>.injOn⟩
  · intro d _
    apply Fin.ext
    show (d.1 ^^^ 1) = (d.1 ^^^ 1)
    rfl
  · intro d hd
    obtain ⟨_, _, _, hinv⟩ := Loc.phi_transport hs (hs.step t) hloc d.2 (hint d (Or.inl hd))
    apply Fin.ext
    have e1 := leftNb_eq_rot hs d
    have e2 := leftNb_eq_rot (hs.step t)
      (Fin.castLE (by have := step_E_length_le s hs.inv t; omega) d)
    unfold leftNb at e1 e2
    simp only [hpid, Option.map_id, id_eq] at hinv
    have h3 : (some ((kmapCM (s.step t) (hs.step t)).rot
        (Fin.castLE (by have := step_E_length_le s hs.inv t; omega) d)).1 : Option ℕ) =
        some ((kmapCM s hs).rot d).1 := by
      rw [← e2, ← e1]
      show ((s.step t).phiInv? d.1).map _ = _
      rw [hinv]
    exact (Option.some.inj h3).symm
  · intro d hd
    obtain ⟨_, _, hphi, _⟩ := Loc.phi_transport hs (hs.step t) hloc d.2 (hint d (Or.inr hd))
    apply Fin.ext
    simp only [hpid, Option.map_id, id_eq] at hphi
    have e1 := ffMap_phiPerm_val s hs r hr d
    have e2 := ffMap_phiPerm_val (s.step t) (hs.step t) r (lt_of_lt_of_le hr (step_E_length_le s hs.inv t))
      (Fin.castLE (by have := step_E_length_le s hs.inv t; omega) d)
    show ((ffMap s hs r hr).phiPerm d).1 = _
    rw [e1, e2]
    show _ = ((s.step t).phi? d.1).getD 0
    rw [hphi]

end KState

end BipolarBusemann

end
