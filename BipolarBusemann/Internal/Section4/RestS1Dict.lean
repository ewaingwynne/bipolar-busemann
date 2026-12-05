module

public import BipolarBusemann.Internal.Section4.RestS1Glue

/-!
# Packet S-1, S4: the plane-time dictionaries of the quadrant geodesic

Verbatim from `review/plans/rest-interface.md` (section 0): `quadTime`, `sideTimes`, `sideRoot`, with the
evaluation lemma `quadTime_lamId`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

/-- plane time of the edge id `e` of the quadrant map `M(ẑ)`, `ẑ = Zhat (shiftSeq ξ n)` (`λ̂_j ↦ n + jdict j`) -/
noncomputable def quadTime (ξ : ℤ → Step) (n : ℕ) (e : ℕ) : Option ℤ := by
  classical
  exact if h : ∃ j : ℕ, lamId (Zhat (shiftSeq ξ (n : ℤ))) j = e then
    some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) h.choose : ℤ)) else none

/-- plane times of the edges of the closed side of the q-most geodesic `P̂` of the quadrant `M̂_{n,∞}(ξ)` -/
noncomputable def sideTimes (ξ : ℤ → Step) (n : ℕ) (left : Bool) (X : XDPKind) (side : Bool) : Set ℤ :=
  {t | ∃ p, qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 = some p ∧
    ∃ e ∈ SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range p) side, quadTime ξ n e = some t}

/-- plane time of the first edge of `P̂` -/
noncomputable def sideRoot (ξ : ℤ → Step) (n : ℕ) (left : Bool) (X : XDPKind) : ℤ :=
  match qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 with
  | some p => (quadTime ξ n (p 0)).getD 0
  | none => 0

theorem quadTime_lamId (ξ : ℤ → Step) (n i : ℕ) :
    quadTime ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) =
      some ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) i : ℤ)) := by
  classical
  have h : ∃ j : ℕ, lamId (Zhat (shiftSeq ξ (n : ℤ))) j = lamId (Zhat (shiftSeq ξ (n : ℤ))) i := ⟨i, rfl⟩
  have hc := lamId_inj _ h.choose_spec
  unfold quadTime
  simp only [h, ↓reduceDIte, hc]

end BipolarBusemann.Internal.Section4
