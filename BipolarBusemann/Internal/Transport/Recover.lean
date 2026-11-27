module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Phi
public import BipolarBusemann.Internal.Transport.RecoverLoc
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Frozen.Local.ballOfPlane

/-!
# Walk recovery `WR` (packet LL-T3)

* `phiAt_ballOfPlane`: on `VertexExh ξ`, the step recovered at every time `n ∈ ℤ` from the plane map of `ξ` is
  `ξ n`;
* `phi_ballOfPlane`: hence `Phi (ballOfPlane ξ 0) = ξ` on `VertexExh ξ`;
* `ae_phi_ballOfPlane`: almost surely, `∀ m, ballOfPlane ξ 0 = some m → Phi m = some ξ`.

The proof reads the rules on the window maps `planeA ξ K`.  Soundness: for every radius `ρ` the radius-`ρ` ball
of the plane map is that of `planeA ξ K` for `K` large (Lemma DC (ii)), the chain of moves of any representative
is then the chain of the roots `λ_{±i}` (`one_step`, from `rules_stage`) and the step read is `ξ n`.
Completeness: the read sets of the chain stay in a ball whose radius does not depend on `K` (`readGood_stable`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann

namespace Transport

open KState Internal.LocalLimit.Ball

/-- For a chain of `k` moves (`fw`) ending at time `n`. -/
theorem phiAt_aux {ξ : ℤ → Step} (hV : VertexExh ξ) {x : LocalMap} (hx : ballOfPlane ξ 0 = some x)
    (fw : Bool) (k : ℕ) (n : ℤ) (hn : ∀ K : ℕ, k + 2 ≤ K → -(K : ℤ) + (jf fw K k : ℤ) = n)
    (hz : ∀ ρ s, CondZ ρ n (x.1 ρ) s ↔ CondC fw ρ k (x.1 ρ) s) :
    PhiAt n x = some (ξ n) := by
  have hball' : ∀ ρ K, ξ ∈ GEv K ρ → x.1 ρ = ballCls (planeA ξ K) ρ := by
    intro ρ K hG
    rw [planeA_ball]
    exact ballOfPlane_ball_eq ξ hG hx
  -- soundness
  have hsound : ∀ ρ s, CondZ ρ n (x.1 ρ) s → s = ξ n := by
    intro ρ s hs
    obtain ⟨K₁, hK₁⟩ := exists_GEv_of_vertexExh hV ρ
    have hG := hK₁ (max K₁ (k + 2)) (le_max_left _ _)
    have hKk : k + 2 ≤ max K₁ (k + 2) := le_max_right _ _
    rw [hz, hball' ρ _ hG, condC_ballCls_iff] at hs
    have := eq_of_condStep (planeA_GS_iff ξ _ ρ hG) hKk hs
    rw [this, hn _ hKk]
  -- completeness
  have hcomp : ∃ ρ, CondZ ρ n (x.1 ρ) (ξ n) := by
    obtain ⟨ρ, K₁, hK₁, hrg⟩ := readGood_stable hV fw k
    obtain ⟨K₂, hK₂⟩ := exists_GEv_of_vertexExh hV ρ
    have hG := hK₂ (max K₁ K₂) (le_max_right _ _)
    have hK : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hKk : k + 2 ≤ max K₁ K₂ := le_trans hK₁ hK
    have hc := condStep_of_goodRoots (planeA_GS_iff ξ _ ρ hG) hKk (fw := fw)
      (fun i hi => hrg _ hK hG i hi)
    rw [hn _ hKk] at hc
    refine ⟨ρ, (hz ρ _).2 ?_⟩
    rw [hball' ρ _ hG, condC_ballCls_iff]
    exact hc
  rw [PhiAt_eq_some_iff]
  classical
  refine ⟨Nat.find hcomp, Nat.find_spec hcomp, fun ρ' hρ' ⟨s', hs'⟩ => ?_⟩
  have := hsound _ _ hs'
  subst this
  exact Nat.find_min hcomp hρ' hs'

theorem phiAt_ballOfPlane {ξ : ℤ → Step} (hV : VertexExh ξ) {x : LocalMap}
    (hx : ballOfPlane ξ 0 = some x) (n : ℤ) : PhiAt n x = some (ξ n) := by
  by_cases hn : 0 ≤ n
  · refine phiAt_aux hV hx true n.toNat n (fun K hK => ?_) (fun ρ s => ?_)
    · simp only [jf, ↓reduceIte]; omega
    · simp [CondZ, hn]
  · refine phiAt_aux hV hx false (-n).toNat n (fun K hK => ?_) (fun ρ s => ?_)
    · simp only [jf, Bool.false_eq_true, ↓reduceIte]; omega
    · simp [CondZ, hn]

/-- **Walk recovery, deterministic form.** -/
theorem phi_ballOfPlane {ξ : ℤ → Step} (hV : VertexExh ξ) {x : LocalMap}
    (hx : ballOfPlane ξ 0 = some x) : Phi x = some ξ := by
  rw [Phi_eq_some_iff]
  exact PhiT_eq_of_PhiAt (phiAt_ballOfPlane hV hx)

/-- **WR (walk recovery).**  Almost surely, `Phi` of the plane map is the walk. -/
theorem ae_phi_ballOfPlane (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : LocalMap, ballOfPlane ξ 0 = some m → Phi m = some ξ := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_vertexExh W] with ξ hV m hm
  exact phi_ballOfPlane hV hm

end Transport

end BipolarBusemann

end
