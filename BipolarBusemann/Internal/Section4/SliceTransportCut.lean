module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportUniv

/-!
# Slice transport (packet TR2), part 1: dart-level facts of a restricted partial isomorphism

For a radius-`R` `RestrPartIso f` between two stage restrictions, read on dart ids:

* `restrPartIso_map_xor`: `f` commutes with the reversal of a dart in the reach `R`;
* `restrPartIso_inj_keep`: `f` is injective on the darts `d` such that `d` or `d ^^^ 1` lies in the reach `R`
  (`KeepId`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.LocalLimit.Ball

/-- A dart id whose reverse or itself lies in the reach `j` of the restriction (the ids of `A.Keep j`). -/
def KeepId (s : KState) (D X : Set ℕ) (ρ j d : ℕ) : Prop :=
  SideReachId s D X ρ j d ∨ SideReachId s D X ρ j (d ^^^ 1)

theorem keepId_of_reach {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : SideReachId s D X ρ j d) :
    KeepId s D X ρ j d := Or.inl h

theorem keepId_xor {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : KeepId s D X ρ j d) :
    KeepId s D X ρ j (d ^^^ 1) := by
  rcases h with h | h
  · exact Or.inr (by rw [xor1_xor1]; exact h)
  · exact Or.inl h

/-- `f` commutes with the reversal of a dart of the reach. -/
theorem restrPartIso_map_xor {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) {d : ℕ} (hd : SideReachId s D X ρ R d) :
    f (d ^^^ 1) = f d ^^^ 1 := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K R d).1 hd
  have h1 : f d = (K'.e (ι x)).1 := by rw [hfι x (Or.inl hx), hxd]
  have hk : A.edgeInv x ∈ A.Keep R := Or.inr ⟨x, hx, rfl⟩
  have h2 : f (d ^^^ 1) = (K'.e (ι (A.edgeInv x))).1 := by
    rw [hfι _ hk, K.edgeInv, hxd]
  rw [h2, hι.inv x hx, K'.edgeInv, h1]

/-- `f` is injective on the darts of the keep set. -/
theorem restrPartIso_inj_keep {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) {d₁ d₂ : ℕ} (h₁ : KeepId s D X ρ R d₁)
    (h₂ : KeepId s D X ρ R d₂) (h : f d₁ = f d₂) : d₁ = d₂ := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  have key : ∀ d, KeepId s D X ρ R d → ∃ x ∈ A.Keep R, (K.e x).1 = d := by
    intro d hd
    rcases hd with hd | hd
    · obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K R d).1 hd
      exact ⟨x, Or.inl hx, hxd⟩
    · obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K R (d ^^^ 1)).1 hd
      refine ⟨A.edgeInv x, Or.inr ⟨x, hx, rfl⟩, ?_⟩
      rw [K.edgeInv, hxd, xor1_xor1]
  obtain ⟨x₁, hx₁, rfl⟩ := key d₁ h₁
  obtain ⟨x₂, hx₂, rfl⟩ := key d₂ h₂
  rw [← hfι x₁ hx₁, ← hfι x₂ hx₂] at h
  have := hι.inj hx₁ hx₂ (K'.e.injective (Subtype.ext h))
  rw [this]

end BipolarBusemann.Internal.Section4

end
