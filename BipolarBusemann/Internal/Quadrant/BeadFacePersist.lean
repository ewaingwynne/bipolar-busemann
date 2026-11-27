/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadFaceExtra
public import BipolarBusemann.Internal.Quadrant.BeadFaceId
public import BipolarBusemann.Frozen.Infinite.faceSideHalf

/-!
# Face persistence at a cut time (packet G78c, deliverable 3, part 4)

Let `m + 1` be an `A ∩ B` time.  For `k ≥ m` and every dart `d < 2 (m + 1)`,
`faceIdOfDart (stageN ζ k) d = faceIdOfDart (stageN ζ m) d`; darts `≥ 2 (m + 1)` only get face ids `≥ m + 1`.
Hence `faceSideHalf ζ e σ = faceIdOfDart (stageN ζ m) (2 e + σ)` for `e < m + 1`, and `faceSideHalf ζ e σ ≥ m + 1`
(when defined) for `e ≥ m + 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem evLim_eq_none {α : Type*} {f : ℕ → Option α} (h : ∀ᶠ k in Filter.atTop, f k = none) :
    evLim f = none := by
  unfold evLim
  split_ifs with hex
  · exfalso
    obtain ⟨k, hk1, hk2⟩ := (h.and hex.choose_spec).exists
    rw [hk1] at hk2
    exact absurd hk2 (by simp)
  · rfl

theorem evLim_eventually_of_eq_some {α : Type*} {f : ℕ → Option α} {c : α} (h : evLim f = some c) :
    ∀ᶠ k in Filter.atTop, f k = some c := by
  unfold evLim at h
  by_cases hex : ∃ c, ∀ᶠ k in Filter.atTop, f k = some c
  · simp only [hex, ↓reduceDIte] at h
    have hf : hex.choose = c := Option.some.inj h
    have := hex.choose_spec
    rwa [hf] at this
  · simp only [hex, ↓reduceDIte] at h
    exact absurd h (by simp)

section

variable {ζ : ℕ → Step} {m : ℕ}

theorem faceId_persist (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1)) :
    faceIdOfDart (stageN ζ k) d = faceIdOfDart (stageN ζ m) d := by
  obtain ⟨T, X, -, -, hF, hX⟩ := cutDecomp hL hA hB k hk
  have hnone : X.find? (fun rl => decide (d ∈ KState.faceCycle rl)) = none := by
    rw [List.find?_eq_none]
    intro rl hrl
    have := hX rl hrl
    simp only [decide_eq_true_eq]
    intro hmem
    rcases KState.mem_faceCycle.mp hmem with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have := this.1 a ha; omega
    · have := this.2 b hb; omega
  unfold faceIdOfDart
  rw [hF, List.find?_append, hnone, Option.or_none]

theorem faceId_new (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : 2 * (m + 1) ≤ d) {f : ℕ}
    (h : faceIdOfDart (stageN ζ k) d = some f) : m + 1 ≤ f := by
  obtain ⟨T, X, -, -, hF, hX⟩ := cutDecomp hL hA hB k hk
  obtain ⟨rl, hrl, hdc, hhd⟩ := KState.faceIdOfDart_spec h
  rw [hF, List.mem_append] at hrl
  rcases hrl with hrl | hrl
  · have := KState.faceCycle_lt (KState.good_stageN ζ m) hrl hdc
    rw [E_length_at_cut hL hA] at this
    omega
  · exact (hX rl hrl).2 f (List.mem_of_mem_head? hhd)

theorem faceSide_old (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {e : ℕ} (he : e < m + 1) (σ : Bool) :
    faceSideHalf ζ e σ = faceIdOfDart (stageN ζ m) (2 * e + if σ then 1 else 0) := by
  have hd : 2 * e + (if σ then 1 else 0) < 2 * (m + 1) := by split_ifs <;> omega
  unfold faceSideHalf
  cases hc : faceIdOfDart (stageN ζ m) (2 * e + if σ then 1 else 0) with
  | none =>
    apply evLim_eq_none
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    rw [faceId_persist hL hA hB hk hd, hc]
  | some f =>
    apply evLim_eq_some
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    rw [faceId_persist hL hA hB hk hd, hc]

theorem faceSide_new (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {e : ℕ} (he : m + 1 ≤ e) (σ : Bool) {f : ℕ} (h : faceSideHalf ζ e σ = some f) : m + 1 ≤ f := by
  have hev := evLim_eventually_of_eq_some h
  obtain ⟨k, hk1, hk2⟩ := ((Filter.eventually_ge_atTop m).and hev).exists
  exact faceId_new hL hA hB hk1 (by split_ifs <;> omega) hk2

end

end BipolarBusemann.Internal.Quadrant

end
