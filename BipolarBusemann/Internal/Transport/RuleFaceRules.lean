module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleBridge

/-!
# The rules on the darts of a recorded face (packet LL-T1)

Iterates of the face permutation of a stage along the cycle of a recorded face, and the counting of forward and
reverse darts of a face.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The iterates of `phi` along a cycle of a good stage. -/
theorem rl_iter_cycle {s : KState} (h : Good s) {cy : List ℕ} (hc : cy ∈ s.cycles) (r : ℕ)
    (hr : r < s.E.length) (k i : ℕ) (hi : i < cy.length) (j : ℕ) (hj : j < cy.length)
    (hij : j = (i + k) % cy.length) :
    (Nat.iterate (⇑(ffMap s h r hr).phiPerm) k
        ⟨cy[i], CycPart.lt_of_cyc h.perm hc (List.getElem_mem _)⟩).1 = cy[j] := by
  rw [Equiv.Perm.iterate_eq_pow, ffMap_phiPerm]
  have := CycPart.phiPerm_pow_getElem h.perm hc k i hi
  show (((CycPart.phiPerm h.perm) ^ k) ⟨cy[i], _⟩ : Fin _).1 = _
  rw [this]
  congr 1
  exact hij.symm

theorem rl_card_face {s : KState} (h : Good s) {cy : List ℕ} (hc : cy ∈ s.cycles) (r : ℕ)
    (hr : r < s.E.length) {p : Fin (2 * s.E.length)} (hp : p.1 ∈ cy) (Q : ℕ → Prop) [DecidablePred Q]
    (P : Fin (2 * s.E.length) → Prop) [DecidablePred P]
    (hP : ∀ d, P d ↔ (ffMap s h r hr).phiPerm.SameCycle p d ∧ Q d.1) :
    (Finset.univ.filter P).card = (cy.filter (fun v => decide (Q v))).length := by
  have hnd : cy.Nodup := (List.nodup_flatten.mp (h.perm.nodup_iff.mpr List.nodup_range)).1 cy hc
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have : (Finset.univ.filter P).image Fin.val = (cy.filter (fun v => decide (Q v))).toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hsc, hq⟩ := (hP d).mp hd
      rw [ffMap_phiPerm] at hsc
      exact ⟨CycPart.mem_of_sameCycle h.perm hc hp hsc, hq⟩
    · rintro ⟨hv, hq⟩
      refine ⟨⟨v, CycPart.lt_of_cyc h.perm hc hv⟩, (hP _).mpr ⟨?_, hq⟩, rfl⟩
      rw [ffMap_phiPerm]
      exact CycPart.sameCycle_of_mem h.perm hc hp hv
  rw [this, List.toFinset_card_of_nodup (hnd.filter _)]

end KState

end BipolarBusemann

end
