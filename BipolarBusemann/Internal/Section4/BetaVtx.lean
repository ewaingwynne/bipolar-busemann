module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLSegment
public import BipolarBusemann.Internal.Section4.BetaLPath
public import BipolarBusemann.Internal.Boundary.FaceExTransport
public import BipolarBusemann.Internal.Boundary.SelLStep
public import BipolarBusemann.Internal.Infinite.LocalOut

/-!
# `β_n` and `β_n^L` as paths of `M_{-∞,∞}` (packet B2, S41.2)

The selected edge of a stage selector sits at the selected vertex:
`leftOutPlane ξ j σ = some t` forces `Quot.mk (t, false) = Quot.mk (j, σ)` (the tail of `λ_t` is the
vertex `[(j, σ)]`) and `leftInPlane ξ j σ = some t` forces `Quot.mk (t, true) = Quot.mk (j, σ)`.  Hence
consecutive edges of `β_n^L` and of `β_n` are consecutive edges of the quiver `Vtx ξ`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

theorem evLim_some_ev {α : Type*} {g : ℕ → Option α} {c : α} (h : evLim g = some c) :
    ∀ᶠ k in atTop, g k = some c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ k in atTop, g k = some x
  · simp only [evLim, hc, dite_true] at h
    have := hc.choose_spec
    rwa [Option.some.inj h] at this
  · simp only [evLim, hc, dite_false] at h
    exact absurd h (by simp)

theorem evLimBot_some_ev {α : Type*} {g : ℤ → Option α} {c : α} (h : evLimBot g = some c) :
    ∀ᶠ a in atBot, g a = some c := by
  classical
  by_cases hc : ∃ x, ∀ᶠ a in atBot, g a = some x
  · simp only [evLimBot, hc, dite_true] at h
    have := hc.choose_spec
    rwa [Option.some.inj h] at this
  · simp only [evLimBot, hc, dite_false] at h
    exact absurd h (by simp)

/-- A selected edge sits at the selected vertex (tail dart for `b = false`, head dart for `b = true`). -/
theorem planeLim_vtx (f : KState → ℕ → Option ℕ) (b : Bool)
    (hf : ∀ (s : KState) (v e : ℕ), f s v = some e →
      e < s.E.length ∧ s.vt (2 * e + if b then 1 else 0) = v)
    {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ} (h : planeLim f ξ j σ = some t) :
    Quot.mk (Glue ξ) (t, b) = Quot.mk (Glue ξ) (j, σ) := by
  have h1 := evLimBot_some_ev h
  obtain ⟨a, ha, haj⟩ := (h1.and (eventually_le_atBot j)).exists
  rw [if_pos haj] at ha
  have h2 := evLim_some_ev ha
  obtain ⟨k, hk⟩ := h2.exists
  obtain ⟨e, he, hi⟩ := Option.bind_eq_some_iff.mp hk
  cases hc : edgeTime (shiftSeq ξ a) k e with
  | none => simp [hc] at hi
  | some i =>
    simp only [hc] at hi
    have hti' : a + (i : ℤ) = t := by simpa using hi
    obtain ⟨hik, hlam⟩ := edgeTime_some (shiftSeq ξ a) hc
    obtain ⟨hlt, hvt⟩ := hf _ _ _ he
    refine Quot.sound ⟨a, by omega, ?_⟩
    have hti : (t - a).toNat = i := by omega
    show endId (shiftSeq ξ a) (t - a).toNat b = endId (shiftSeq ξ a) (j - a).toNat σ
    rw [hti]
    have := vt_sideDart (shiftSeq ξ a) hik b
    rw [hlam] at this
    rw [← this]
    exact hvt

/-- The tail of the leftmost outgoing edge at `[(j, σ)]` is `[(j, σ)]`. -/
theorem leftOutPlane_vtx {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ}
    (h : leftOutPlane ξ j σ = some t) :
    Quot.mk (Glue ξ) (t, false) = Quot.mk (Glue ξ) (j, σ) := by
  refine planeLim_vtx KState.leftOut false ?_ h
  intro s v e he
  unfold KState.leftOut at he
  split at he
  · rename_i d hd
    simp only [Option.some.injEq] at he
    subst he
    have hmem : d ∈ (s.outDarts v).filter s.isLeftOut := by rw [hd]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, hv⟩ := KState.mem_outDarts.mp hmem.1
    have heven : d % 2 = 0 := by
      have := hp; unfold KState.presentFwd at this; simp at this; exact this.1
    refine ⟨by omega, ?_⟩
    have : 2 * (d / 2) + 0 = d := by omega
    simpa [this] using hv
  · simp at he

/-- The head of the leftmost incoming edge at `[(j, σ)]` is `[(j, σ)]`. -/
theorem leftInPlane_vtx {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ}
    (h : leftInPlane ξ j σ = some t) :
    Quot.mk (Glue ξ) (t, true) = Quot.mk (Glue ξ) (j, σ) := by
  refine planeLim_vtx KState.leftIn true ?_ h
  intro s v e he
  unfold KState.leftIn at he
  split at he
  · rename_i d hd
    simp only [Option.some.injEq] at he
    subst he
    have hmem : d ∈ (s.inDarts v).filter s.isLeftIn := by rw [hd]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, hv⟩ := KState.mem_inDarts.mp hmem.1
    have hodd : d % 2 = 1 := by
      have := hp; unfold KState.presentBwd at this; simp at this; exact this.1
    refine ⟨by omega, ?_⟩
    have : 2 * (d / 2) + 1 = d := by omega
    simpa [this] using hv
  · simp at he

end BipolarBusemann

end
