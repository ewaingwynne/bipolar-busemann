module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Infrastructure.Walk.Fluct.Ladder

/-!
# Lemma 4.3 (packet B1): the times `τ_k` are coordinate stopping times

`westTime k` is the `k`-th strict descending ladder time of the first coordinate `L` and `eastTime k`
the first time the second coordinate `R` hits `-k` (`⊤` if never); both are `ℕ∞`-valued functions of the
step sequence `ζ : ℕ → Step`, and both are `IsCoordStoppingTime`.  Almost surely `τ_{-k}` and `τ_k`
(`tauK`, with `none ↦ ⊤`) coincide with them on `ζ = shiftSeq ξ 0`.  (`tauK` itself depends on the
infinite future through the existence of `x_k`, so it is only almost surely equal to a stopping time.)
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Exhaust
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- The increments of the first coordinate. -/
def Lincr (ζ : ℕ → Step) : ℕ → ℤ := fun i => (ζ i).vec.1

/-- `ℕ∞`-valued view of an optional time (`none ↦ ⊤`). -/
def optE (o : Option ℕ) : ℕ∞ := o.elim ⊤ (fun n => (n : ℕ∞))

/-- `τ_{-k}` as a function of the walk: the `k`-th strict descending ladder time of `L`. -/
noncomputable def westTime (k : ℕ) (ζ : ℕ → Step) : ℕ∞ := ladderTime k (Lincr ζ)

/-- `τ_k` as a function of the walk: the first time `R = -k`. -/
noncomputable def eastTime (k : ℕ) (ζ : ℕ → Step) : ℕ∞ := optE (hitR ζ k)

theorem isCoordStoppingTime_comp {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (f : Step → ℤ) :
    IsCoordStoppingTime (fun ζ : ℕ → Step => τ (fun i => f (ζ i))) := by
  intro n ω ω' h
  exact hτ n (fun i => f (ω i)) (fun i => f (ω' i)) (fun i hi => by rw [h i hi])

theorem isCoordStoppingTime_westTime (k : ℕ) : IsCoordStoppingTime (westTime k) :=
  isCoordStoppingTime_comp (isCoordStoppingTime_ladderTime k) (fun s => s.vec.1)

theorem ZwalkN_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) : ZwalkN ζ n = ZwalkN ζ' n := by
  unfold ZwalkN
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem eastTime_eq_iff (k n : ℕ) (ζ : ℕ → Step) :
    eastTime k ζ = n ↔ (ZwalkN ζ n).2 = -(k : ℤ) ∧ ∀ j < n, (ZwalkN ζ j).2 ≠ -(k : ℤ) := by
  classical
  unfold eastTime hitR
  by_cases h : ∃ m, (ZwalkN ζ m).2 = -(k : ℤ)
  · rw [dif_pos h]
    simp only [optE, Option.elim, Nat.cast_inj]
    rw [Nat.find_eq_iff]
  · rw [dif_neg h]
    simp only [optE, Option.elim]
    constructor
    · intro h'; exact absurd h' (by exact_mod_cast (ENat.top_ne_natCast n))
    · rintro ⟨h1, -⟩; exact absurd ⟨n, h1⟩ h

theorem isCoordStoppingTime_eastTime (k : ℕ) : IsCoordStoppingTime (eastTime k) := by
  intro n ω ω' h
  simp only [Set.mem_setOf_eq, eastTime_eq_iff]
  have e : ∀ j ≤ n, ZwalkN ω j = ZwalkN ω' j := fun j hj => ZwalkN_congr (fun i hi => h i (by omega))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← e n le_rfl]; exact h1, fun j hj => by rw [← e j hj.le]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [e n le_rfl]; exact h1, fun j hj => by rw [e j hj.le]; exact h2 j hj⟩

theorem walkSum_Lincr (ζ : ℕ → Step) (n : ℕ) : walkSum n (Lincr ζ) = Lw1 ζ n := by
  unfold walkSum Lincr Lw1 ZwalkN
  rw [Prod.fst_sum]

theorem westTime_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    westTime k ζ = (Tk ζ k : ℕ∞) := by
  induction k with
  | zero => simp [westTime, ladderTime_zero, Tk_zero]
  | succ k ih =>
    unfold westTime at ih ⊢
    rw [ladderTime_succ, ih, ENat.toNat_natCast]
    obtain ⟨h1, h2, h3⟩ := Tk_succ hL k
    obtain ⟨d, hd⟩ : ∃ d, Tk ζ (k + 1) = Tk ζ k + d := ⟨Tk ζ (k + 1) - Tk ζ k, by omega⟩
    have hs : ∀ i, walkSum i (shiftN (Tk ζ k) (Lincr ζ)) = Lw1 ζ (Tk ζ k + i) - Lw1 ζ (Tk ζ k) := by
      intro i
      have := walkSum_add_shift (Tk ζ k) i (Lincr ζ)
      rw [walkSum_Lincr, walkSum_Lincr] at this
      omega
    have hneg : negTime (shiftN (Tk ζ k) (Lincr ζ)) = (d : ℕ∞) := by
      apply le_antisymm
      · apply negTime_le_of_walkSum_lt
        rw [hs]
        have : Lw1 ζ (Tk ζ k + d) < Lw1 ζ (Tk ζ k) := hd ▸ h2
        omega
      · by_contra hlt
        push Not at hlt
        have hne : negTime (shiftN (Tk ζ k) (Lincr ζ)) ≠ ⊤ := ne_top_of_lt hlt
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
        have hmd : m < d := by rw [← hm] at hlt; exact_mod_cast hlt
        have h4 := walkSum_negTime_lt hm.symm
        rw [hs] at h4
        have : Lw1 ζ (Tk ζ k) ≤ Lw1 ζ (Tk ζ k + m) := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · subst h0; simp
          · exact h3 _ (by omega) (by omega)
        omega
    rw [hneg, hd]
    push_cast
    rfl

/-- **Lemma 4.3 (stopping times).**  Almost surely `τ_{-k} = westTime k` and `τ_k = eastTime k` on
`shiftSeq ξ 0`, and these are coordinate stopping times. -/
theorem lemma_4_3_stopping (W : Weights) :
    (∀ k : ℕ, IsCoordStoppingTime (westTime k)) ∧ (∀ k : ℕ, IsCoordStoppingTime (eastTime k)) ∧
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, optE (tauK (shiftSeq ξ 0) (-(k : ℤ))) = westTime k (shiftSeq ξ 0) ∧
      optE (tauK (shiftSeq ξ 0) (k : ℤ)) = eastTime k (shiftSeq ξ 0) := by
  refine ⟨isCoordStoppingTime_westTime, isCoordStoppingTime_eastTime, ?_⟩
  filter_upwards [ae_oscZ W] with ξ hO k
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  refine ⟨?_, ?_⟩
  · rw [tauK_neg hL, westTime_eq hL]; rfl
  · rw [tauK_pos hR, eastTime, hitR_eq hR]

end BipolarBusemann.Internal.Section4

end
