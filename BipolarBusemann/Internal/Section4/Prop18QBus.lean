module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Internal.Section4.QBusFin

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 4: Busemann differences along a target sequence

`busAlong_diff_of_isBusemann`: if the target sequence `seqOf ζ e` is admissible for the family `u` and `U` is a
Busemann function of `u` in the quiver `HalfPlane ζ`, then `U k' - U k = busAlong X ζ e (u k') (u k)` for all
`k k' ∈ K` (the version of `busAlong_eq_of_isBusemann` with an arbitrary base point `k`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Filter BipolarBusemann.Internal.Quadrant

theorem busAlong_diff_of_isBusemann {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {K : Set ℤ}
    {h0 : (0 : ℤ) ∈ K} {u : ℤ → HalfPlane ζ} {U : K → ℤ}
    (hadm : Admissible K u (seqOf ζ e)) (hU : IsBusemann (V := HalfPlane ζ) X K h0 u U) (k k' : K) :
    U k' - U k = busAlong X ζ e (hpNat (u k')) (hpNat (u k)) := by
  have hev := hU.2 (seqOf ζ e) hadm k k'
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (busAlong_eq_of_eventually (c := U k' - U k) ?_).symm
  rw [eventually_atTop]
  refine ⟨(N : ℕ), fun m hm => ?_⟩
  obtain ⟨p, q, h1, h2, h3⟩ := hN m.succPNat (by
    rw [← PNat.coe_le_coe]; simp only [Nat.succPNat_coe]; have := N.pos; omega)
  rw [qbStepAlong_eq_some_iff]
  exact ⟨p, q, h1, h2, h3.symm⟩

/-- An admissible sequence for a family indexed by `ℤ` is admissible for the shifted family on `ℤ≥0`. -/
theorem admissible_shift_Ici {V : Type*} [Quiver V] {u : ℤ → V} {w : ℕ+ → V}
    (h : Admissible Set.univ u w) : Admissible (Set.Ici (0 : ℤ)) (fun k => u (k + 1)) w :=
  ⟨h.1, fun k _ => h.2 (k + 1) (Set.mem_univ _)⟩

end BipolarBusemann.Internal.Section4

end
