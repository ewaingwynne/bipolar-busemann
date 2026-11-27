/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarBusemann.Frozen.KMSW.IsConeWalk

/-!
# Lemma 3.14, step S314.2: the event `E ∩ step` is the cylinder of a cone walk (packet G7)

Walk-level (deterministic) facts relating `A_n` and the cone walks of Theorem 2.5:

* `isConeWalk_of_quadA`: if `A_{m+1}` holds, `ζ m = east` and `L̂ ≥ 0`, then the first `m` increments of `ζ`
  form a cone walk `IsConeWalk (m+1) (L̂(m)+1) (1-R̂(m))`;
* `quadA_of_cone_cyl`: if the first `n` increments of `ζ` are `w ++ [east]` for a cone walk `w` of
  `M_{n,ℓ,r}`, then `A_n` holds.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem ZwalkN_succ_east {ζ : ℕ → Step} {m : ℕ} (hz : ζ m = Step.east) :
    ZwalkN ζ (m + 1) = ZwalkN ζ m + (1, -1) := by
  rw [ZwalkN_succ, hz]; rfl

theorem isConeWalk_of_quadA {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hz : ζ m = Step.east) :
    IsConeWalk (m + 1) ((ZwalkN ζ m).1 + 1).toNat (1 - (ZwalkN ζ m).2).toNat ((List.range m).map ζ) := by
  have h1 := ZwalkN_succ_east hz
  have hA0 := hA 0 (by omega)
  have hR0 : (ZwalkN ζ 0).2 = 0 := by simp [ZwalkN]
  have hRm : (ZwalkN ζ (m + 1)).2 = (ZwalkN ζ m).2 - 1 := by rw [h1]; simp; ring
  have hmR : (ZwalkN ζ m).2 ≤ 0 := by omega
  have hmL := hL m
  refine ⟨by simp, ?_, fun j hj => ?_⟩
  · rw [List.length_map, List.length_range, partSum_range ζ m m le_rfl]
    ext
    · simp only; omega
    · simp only; omega
  · rw [List.length_map, List.length_range] at hj
    rw [partSum_range ζ m j hj]
    refine ⟨hL j, ?_⟩
    have := hA j (by omega)
    omega

theorem partSum_cone_cyl {n ℓ r : ℕ} {w : List Step} {ζ : ℕ → Step}
    (hζ : ∀ i (h : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i]) {j : ℕ}
    (hj : j ≤ w.length + 1) : ZwalkN ζ j = partSum (w ++ [Step.east]) j := by
  have : ((List.range (w ++ [Step.east]).length).map ζ) = w ++ [Step.east] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hζ i (by simpa using h2)
  have hj' : j ≤ (w ++ [Step.east]).length := by simpa using hj
  rw [← partSum_range ζ _ j hj', this]

theorem quadA_of_cone_cyl {n ℓ r : ℕ} {w : List Step} (hw : IsConeWalk n ℓ r w) {ζ : ℕ → Step}
    (hζ : ∀ i (h : i < (w ++ [Step.east]).length), ζ i = (w ++ [Step.east])[i]) :
    ζ ∈ quadA n := by
  obtain ⟨hn, hend, hcone⟩ := hw
  subst hn
  intro j hj
  have hn1 := partSum_cone_cyl (n := w.length + 1) (ℓ := ℓ) (r := r) hζ (le_refl _)
  have hj1 := partSum_cone_cyl (n := w.length + 1) (ℓ := ℓ) (r := r) hζ (show j ≤ w.length + 1 by omega)
  rw [hn1, hj1, partSum_append_singleton, partSum_append_le w _ (by omega)]
  have := (hcone j (by omega)).2
  rw [hend]
  have : Step.east.vec.2 = -1 := rfl
  simp only [Prod.snd_add]
  omega

end BipolarBusemann.Internal.Quadrant

end
