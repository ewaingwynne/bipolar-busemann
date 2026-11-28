module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictFinal2
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab6

/-!
# Lemma 4.5, the q-most geodesic of `M_{0,∞}` from `x_k` is the image of the quadrant one (packet B9a)

* `qGeodFrom_eq_some_of_unique`: `qGeodFrom` is `some p` when `p` is the unique q-most geodesic.
* `ae_qGeod_hat`: almost surely, for every `k` and `n = τ_k`, `P^q_{x_k} = ι ∘ P̂` where `P̂` is the q-most
  geodesic of the quadrant map `M(Ẑ)` from its root and `ι = hatEdgeId ξ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

theorem qGeodFrom_eq_some_of_unique {X : XDPKind} {left : Bool} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hex : ∃! p, IsQMostGeodesic left X ζ x p) (hp : IsQMostGeodesic left X ζ x p) :
    qGeodFrom left X ζ x = some p := by
  classical
  unfold qGeodFrom
  split_ifs
  exact congrArg some (hex.unique hex.choose_spec.1 hp)

theorem ae_qGeod_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∃ q : ℕ → ℕ, qGeod left X (Zhat (shiftSeq ξ (n : ℤ))) 0 = some q ∧
        IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q ∧
        qGeod left X (shiftSeq ξ 0) k = some (fun i => hatEdgeId ξ n (q i)) := by
  filter_upwards [cmpCtx_ae W, ae_qmost_hat_tau W X left, ae_hat_hasOut_used_tau W,
    ae_beadGood_hat_tau W] with ξ hcmp hq hho hbg k n hn
  have hc := hcmp k n hn
  set a0 := usedEnd ξ n 0 false with ha0def
  have ha0 : HatReach ξ n a0 := hatReach_root hc
  have ha0v : endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false = 0 := endId_zero_false _
  have hex : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a0.1 q := hq k n hn a0.1
  have hB := barrier_hat_eq hc (fun i => hho k n hn (usedEnd ξ n i true)) left a0 ha0 (hho k n hn a0)
  have hex' := existsUnique_half_of_hat hc left X a0 ha0 hB
    (noLeak_hat_of_barrier hc (hbg k n hn) left X a0 hB) hex
  obtain ⟨q, hqq, -⟩ := hex
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q := by
    have h := hq k n hn (endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false)
    rwa [ha0v] at h
  have hqq0 : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q := by
    have h : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false) q := hqq
    rwa [ha0v] at h
  refine ⟨q, qGeod_eq_some_of_exists_unique X left hex0 hqq0, hqq0, ?_⟩
  have hp := isQMost_hat_to_half_of_barrier hc left X a0 ha0 hB q hqq
  obtain ⟨v, hv, hnv, -⟩ := tauK_spec hn
  have hx : (hatToHalf0 ξ n a0).1 = v := by
    have hj : jdict (shiftSeq ξ (n : ℤ)) 0 = 0 := by simp [jdict]
    rw [hatToHalf0_endId hc a0 0 false rfl, hj, Nat.add_zero, hnv]
  unfold qGeod
  rw [hv]
  simp only [Option.bind_some]
  rw [← hx]
  exact qGeodFrom_eq_some_of_unique hex' hp

end BipolarBusemann.Internal.Section4

end
