module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkSlice
public import BipolarBusemann.Internal.Section4.SliceClassCond

/-!
# Rigidity toolkit (packet RigidTk), part 4: invariance of `sliceMap`

`sliceMap_congr_of_restrPartIso`: the `MapWM` class of `sliceMap` is invariant under a restricted partial
isomorphism of the side map onto the corresponding finite edge set (`RigidTkSlice.ofRel_ksubDM_congr`
with `E = sliceDSet ζ p q θ R`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Filter

/-- **`sliceMap` is invariant under a restricted partial isomorphism of the side.**  `D0`, `D0'` are the side
edge sets (rooted at the dart `2 e`, `2 e'`), the slice edge sets lie in the side and in its radius-`r`
reach, and for late stages a radius-`R` `RestrPartIso` (`r + 1 ≤ R`) corresponds the slice edge sets within
the reach `R` and maps the marked dart `o` to `o'`. -/
theorem sliceMap_congr_of_restrPartIso {ζ ζ' : ℕ → Step} {p q p' q' : ℕ → ℕ} {θ θ' : ℕ × ℕ}
    {Rg Rg' D0 D0' : Set ℕ} {e e' o o' r R : ℕ} (hrR : r + 1 ≤ R)
    (hE : sliceDSet ζ p q θ Rg ⊆ D0) (hE' : sliceDSet ζ' p' q' θ' Rg' ⊆ D0')
    (hreach : ∀ᶠ k in atTop, ∀ e0 ∈ sliceDSet ζ p q θ Rg,
      ∃ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) r d ∧ d / 2 = e0)
    (hreach' : ∀ᶠ k in atTop, ∀ e0 ∈ sliceDSet ζ' p' q' θ' Rg',
      ∃ d, SideReachId (stageN ζ' k) D0' ∅ (2 * e') r d ∧ d / 2 = e0)
    (hiso : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ k) (stageN ζ' k') D0 ∅ D0' ∅ (2 * e) (2 * e') f ∧
      (∀ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) R d →
        (d / 2 ∈ sliceDSet ζ p q θ Rg ↔ f d / 2 ∈ sliceDSet ζ' p' q' θ' Rg')) ∧
      SideReachId (stageN ζ k) D0 ∅ (2 * e) R o ∧ f o = o') :
    sliceMap ζ p q θ Rg o = sliceMap ζ' p' q' θ' Rg' o' :=
  ofRel_ksubDM_congr hrR hE hE' hreach hreach' hiso

end BipolarBusemann.Internal.Section4

end
