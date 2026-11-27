module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.StageBasic
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Frozen.Infinite.urTimes

/-!
# Lemma 2.13, boundaries: time transport across starts (packet IN1-b, embeddings)

For `a' ≤ a` and `δ = (a - a').toNat`, the stage `m_{a,a+N}` embeds into `m_{a',a'+δ+N}` (`Emb.run`).
Here the embedding is made *coherent* along the run (later maps extend earlier ones), which gives the
transport of activation times of edges present in the earlier stage:
`π (lamId ζ i) = lamId ζ' (δ + i)` for every `i`, as soon as `lamId ζ i` is an edge of the stage `N`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

/-- A coherent family of embeddings: the embedding of the stage `N`, extended along the run. -/
theorem emb_run_coherent {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (N : ℕ) :
    ∃ π ψ : ℕ → ℕ, Emb (stageN ζ N) (stageN ζ' (δ + N)) π ψ ∧
      (∀ t ≤ N, π (lamId ζ t) = lamId ζ' (δ + t)) ∧
      ∀ m : ℕ, ∃ π' ψ' : ℕ → ℕ, Emb (stageN ζ (N + m)) (stageN ζ' (δ + (N + m))) π' ψ' ∧
        (∀ e < (stageN ζ N).E.length, π' e = π e) ∧
        ∀ t ≤ N + m, π' (lamId ζ t) = lamId ζ' (δ + t) := by
  obtain ⟨π, ψ, hE, hlam⟩ := Emb.run δ hζ N
  refine ⟨π, ψ, hE, hlam, fun m => ?_⟩
  induction m with
  | zero => exact ⟨π, ψ, hE, fun _ _ => rfl, hlam⟩
  | succ m ih =>
    obtain ⟨π1, ψ1, hE1, hco, hl1⟩ := ih
    have hs := good_stageN ζ (N + m)
    have hS := good_stageN ζ' (δ + (N + m))
    obtain ⟨π', ψ', hE', hold⟩ := Emb.step hs hS hE1 (ζ (N + m))
    have e1 : stageN ζ' (δ + (N + (m + 1))) = (stageN ζ' (δ + (N + m))).step (ζ (N + m)) := by
      rw [← hζ (N + m)]; rfl
    have e2 : stageN ζ (N + (m + 1)) = (stageN ζ (N + m)).step (ζ (N + m)) := rfl
    rw [e1, e2]
    refine ⟨π', ψ', hE', fun e he => ?_, fun t ht => ?_⟩
    · have hle := stageN_E_mono ζ (show N ≤ N + m by omega)
      rw [hold e (by omega), hco e he]
    · by_cases htn : t ≤ N + m
      · have hlt : lamId ζ t < (stageN ζ (N + m)).E.length :=
          lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ htn)
        rw [hold _ hlt, hl1 t htn]
      · obtain rfl : t = N + m + 1 := by omega
        have hw' := (good_stageN ζ (N + m + 1)).inv.wf
        have := hE'.active_eq hw'
        show π' (stageN ζ (N + m + 1)).active = (stageN ζ' (δ + (N + m + 1))).active
        have e3 : stageN ζ' (δ + (N + m + 1)) = (stageN ζ' (δ + (N + m))).step (ζ (N + m)) := e1
        rw [e3]
        exact this.symm

/-- The embedding of the stage `N` sends every edge `λ_i` that exists at the stage `N` to
`λ'_{δ+i}`, whatever `i` is (also when `λ_i` is a missing edge of the stage `N` that becomes active
only later). -/
theorem emb_lamId_eq {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (N : ℕ) :
    ∃ π ψ : ℕ → ℕ, Emb (stageN ζ N) (stageN ζ' (δ + N)) π ψ ∧
      (∀ t ≤ N, π (lamId ζ t) = lamId ζ' (δ + t)) ∧
      ∀ i : ℕ, lamId ζ i < (stageN ζ N).E.length → π (lamId ζ i) = lamId ζ' (δ + i) := by
  obtain ⟨π, ψ, hE, hlam, hco⟩ := emb_run_coherent δ hζ N
  refine ⟨π, ψ, hE, hlam, fun i hi => ?_⟩
  obtain ⟨π', ψ', _, hc, hl'⟩ := hco i
  rw [← hc _ hi]
  exact hl' i (by omega)

theorem planeEdgeTime_of_some {ξ : ℤ → Step} {a : ℤ} {k e i : ℕ}
    (h : edgeTime (shiftSeq ξ a) k e = some i) : planeEdgeTime ξ a k e = some (a + (i : ℤ)) := by
  simp [planeEdgeTime, h]

theorem exists_of_planeEdgeTime {ξ : ℤ → Step} {a t : ℤ} {k e : ℕ}
    (h : planeEdgeTime ξ a k e = some t) :
    ∃ i, edgeTime (shiftSeq ξ a) k e = some i ∧ t = a + (i : ℤ) := by
  unfold planeEdgeTime at h
  cases hk : edgeTime (shiftSeq ξ a) k e with
  | none => rw [hk] at h; simp at h
  | some i =>
    rw [hk] at h
    refine ⟨i, rfl, ?_⟩
    simpa using h.symm

theorem eventually_of_evLim_eq_some {α : Type*} {g : ℕ → Option α} {c : α}
    (h : evLim g = some c) : ∀ᶠ k in atTop, g k = some c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ k in atTop, g k = some x
  · have h1 : evLim g = some hc.choose := by simp only [evLim, dif_pos hc]
    rw [h1] at h
    have := hc.choose_spec
    rwa [Option.some.inj h] at this
  · simp only [evLim, dif_neg hc] at h
    exact absurd h (by simp)

end BipolarBusemann

end
