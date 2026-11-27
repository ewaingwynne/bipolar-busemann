/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.MAll_ofRel
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Internal.CutGlue.PartsIso
public import BipolarBusemann.Internal.KMSW.Lemma218Main

/-!
# Class uniqueness for `MAll.ofRel` (packet G78c, deliverable 2)

If `M' : Rep n ℓ r` satisfies `R (2n) M'` and every representative `M2` of every `M_{n',ℓ',r'}` with
`R (2n') M2` is `DIso` to `M'`, then `MAll.ofRel R = some ⟨n, ℓ, r, ⟦M'⟧⟩`.  The sizes `n' = n`, `ℓ' = ℓ`,
`r' = r` follow from the bijection of darts and the `DIso`-invariance of `leftLen` and `rightLen`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem ofRel_eq_of_diso (R : (N : ℕ) → DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N) → Prop)
    {n ℓ r : ℕ} (M' : Rep n ℓ r) (hR : R (2 * n) M'.1)
    (hu : ∀ (n' ℓ' r' : ℕ) (M2 : Rep n' ℓ' r'), R (2 * n') M2.1 → Nonempty (DIso M2.1 M'.1)) :
    MAll.ofRel R = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M'⟩ : MAll) := by
  have key : ∀ (n' ℓ' r' : ℕ) (c : Mnlr n' ℓ' r') (M2 : Rep n' ℓ' r'),
      c = Quotient.mk (isoSetoid n' ℓ' r') M2 → R (2 * n') M2.1 →
      (⟨n', ℓ', r', c⟩ : MAll) = ⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M'⟩ := by
    intro n' ℓ' r' c M2 hq hR2
    obtain ⟨D⟩ := hu n' ℓ' r' M2 hR2
    have h1 : 2 * n' = 2 * n := by simpa using Fintype.card_congr D.e
    obtain rfl : n' = n := by omega
    have h2 : ℓ' = ℓ := by
      rw [← M2.2.2.1, ← M'.2.2.1]; exact Lemma218.leftLen_diso D
    obtain rfl : ℓ' = ℓ := h2
    have h3 : r' = r := by
      rw [← M2.2.2.2, ← M'.2.2.2]; exact (CutGlue.rightLen_diso D).symm
    obtain rfl : r' = r := h3
    have : Quotient.mk (isoSetoid n' ℓ' r') M2 = Quotient.mk (isoSetoid n' ℓ' r') M' :=
      Quotient.sound ⟨D⟩
    rw [hq, this]
  have hex : ∃! x : MAll, ∃ M : Rep x.1 x.2.1 x.2.2.1,
      x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M ∧ R (2 * x.1) M.1 := by
    refine ⟨⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M'⟩, ⟨M', rfl, hR⟩, ?_⟩
    rintro ⟨n', ℓ', r', c⟩ ⟨M2, hq, hR2⟩
    exact key n' ℓ' r' c M2 hq hR2
  unfold MAll.ofRel
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hex.unique hex.choose_spec.1 ⟨M', rfl, hR⟩

end BipolarBusemann.Internal.Quadrant

end
