module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleDef
public import BipolarBusemann.Internal.Transport.RuleStage
public import BipolarBusemann.Internal.KMSW.KMap

/-!
# The flag-free rooted map of a stage (packet LL-T1)

`KState.ffMap s h r` is the rotation system of a reachable stage `s`, rooted at the forward dart `2r`, with all
flags erased: `missing` is constantly `false` and `tail` is the orientation (forward darts are the even ones).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open DirectedDistances.PlanarMap (CombinatorialMap)

theorem rl_tail_inv (n : ℕ) (d : Fin (2 * n)) :
    decide (d.1 % 2 = 0) = !decide ((alphaPerm n d).1 % 2 = 0) := by
  rw [alphaPerm_val]
  rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
  · rw [hk, xor1_even]; simp
  · rw [hk, xor1_odd]; simp [Nat.add_mod]

/-- The flag-free rooted rotation system of a stage, rooted at the forward dart of the edge `r`. -/
noncomputable def ffMap (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length) :
    RFMapOn (Fin (2 * s.E.length)) where
  edgeInv := alphaPerm s.E.length
  inv_invol := (kmapCM s h).edgeInv_invol
  inv_ne := (kmapCM s h).edgeInv_ne
  rot := (kmapCM s h).rot
  missing := fun _ => false
  tail := fun d => decide (d.1 % 2 = 0)
  missing_inv := fun _ => rfl
  tail_missing := fun _ hd => by simp at hd
  tail_inv := fun d _ => rl_tail_inv s.E.length d
  root := ⟨2 * r, by omega⟩

theorem ffMap_phiPerm (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length) :
    (ffMap s h r hr).phiPerm = phiOf h := by
  rw [← kmapCM_faceSucc s h]
  rfl

theorem ffMap_phiPerm_val (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length)
    (d : Fin (2 * s.E.length)) : ((ffMap s h r hr).phiPerm d).1 = (s.phi? d.1).getD 0 := by
  rw [ffMap_phiPerm, phi?_eq h d]; rfl

theorem ffMap_rotInv_val (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length)
    (d : Fin (2 * s.E.length)) :
    ((ffMap s h r hr).rot⁻¹ d).1 = (s.phi? (d.1 ^^^ 1)).getD 0 := by
  have : (ffMap s h r hr).rot⁻¹ d = (ffMap s h r hr).phiPerm (alphaPerm s.E.length d) := by
    show _ = (ffMap s h r hr).rot⁻¹ ((alphaPerm s.E.length) ((alphaPerm s.E.length) d))
    congr 1
    exact ((kmapCM s h).edgeInv_invol d).symm
  rw [this, ffMap_phiPerm_val]; rfl

end KState

end BipolarBusemann

end
