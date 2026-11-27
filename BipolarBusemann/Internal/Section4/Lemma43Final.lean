module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43EastMain
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarBusemann.Internal.Boundary.BetaR3
public import BipolarBusemann.Internal.Boundary.BetaRMain

/-!
# Lemma 4.3 (packet B1): the almost sure statements

For `W : Weights` and `ζ = shiftSeq ξ 0`, almost surely (on `OscZ ξ`):

* `lemma_4_3_exists`: every `x_k`, `k ∈ ℤ`, exists;
* `lemma_4_3_left`: `τ_{-k} = T_k` and `T_k` is the first stage at which `x_{-k}` is a vertex;
* `lemma_4_3_right`: `τ_k` is the first time `R = -k`, `λ_{τ_k}` is the `k`-th lower-right boundary edge,
  and `β_0^R(k) = τ_k` as times.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Exhaust
open Filter

theorem ZwalkN_shiftSeq_zero (ξ : ℤ → Step) (j : ℕ) :
    ZwalkN (shiftSeq ξ 0) j = Zwalk ξ (j : ℤ) := by
  rw [ZwalkN_shiftSeq]; simp [Zwalk]

theorem hL_of_oscZ {ξ : ℤ → Step} (h : OscZ ξ) : ∀ c : ℤ, ∃ n, Lw1 (shiftSeq ξ 0) n ≤ c := by
  intro c
  obtain ⟨n, hn⟩ := h.infL_pos c
  exact ⟨n, by simpa [Lw1, ZwalkN_shiftSeq_zero] using hn⟩

theorem hR_of_oscZ {ξ : ℤ → Step} (h : OscZ ξ) : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c := by
  intro c
  obtain ⟨n, hn⟩ := h.infR_pos c
  exact ⟨n, by simpa [Rw2, ZwalkN_shiftSeq_zero] using hn⟩

/-- The first time `R = -k` (`none` if there is none). -/
noncomputable def hitR (ζ : ℕ → Step) (k : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ n, (ZwalkN ζ n).2 = -(k : ℤ) then some (Nat.find h) else none

theorem hitR_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) : hitR ζ k = some (eta ζ k) := by
  classical
  have h : ∃ n, (ZwalkN ζ n).2 = -(k : ℤ) := ⟨eta ζ k, eta_eq hR k⟩
  unfold hitR
  rw [dif_pos h]
  congr 1
  apply le_antisymm
  · exact Nat.find_min' h (eta_eq hR k)
  · have h1 := Nat.find_spec h
    by_contra hlt
    push Not at hlt
    have := (eta_spec hR k).2 _ hlt
    simp only [Rw2] at this
    omega

theorem lemma_4_3_exists_det {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℤ) : ∃ v, xk ζ k = some v := by
  rcases lt_trichotomy k 0 with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    exact ⟨_, xk_neg hL m⟩
  · subst h; exact ⟨_, xk_zero ζ⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    exact ⟨_, xk_pos hR (by omega)⟩

/-- **Lemma 4.3, existence of the boundary vertices.** -/
theorem lemma_4_3_exists (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ v, xk (shiftSeq ξ 0) k = some v := by
  filter_upwards [ae_oscZ W] with ξ hO k
  exact lemma_4_3_exists_det (hL_of_oscZ hO) (hR_of_oscZ hO) k

/-- **Lemma 4.3, left half.** -/
theorem lemma_4_3_left (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, tauK (shiftSeq ξ 0) (-(k : ℤ)) = ladderT (shiftSeq ξ 0) k ∧
      ∃ v T, xk (shiftSeq ξ 0) (-(k : ℤ)) = some v ∧ ladderT (shiftSeq ξ 0) k = some T ∧
        ∀ n, v < (stageN (shiftSeq ξ 0) n).nv ↔ T ≤ n := by
  filter_upwards [ae_oscZ W] with ξ hO k
  have hL := hL_of_oscZ hO
  refine ⟨by rw [tauK_neg hL, ladderT_eq hL], _, _, xk_neg hL k, ladderT_eq hL k, ?_⟩
  exact xk_neg_first hL k

/-- **Lemma 4.3, right half** (the identification of `λ_{τ_k}` with the `k`-th lower-right edge
and with `β_0^R(k)` as times). -/
theorem lemma_4_3_right (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, tauK (shiftSeq ξ 0) (k : ℤ) = hitR (shiftSeq ξ 0) k ∧
      (∃ n, tauK (shiftSeq ξ 0) (k : ℤ) = some n ∧ (ZwalkN (shiftSeq ξ 0) n).2 = -(k : ℤ) ∧
        (∀ j < n, -(k : ℤ) < (ZwalkN (shiftSeq ξ 0) j).2) ∧
        lrEntry (shiftSeq ξ 0) k = some (lamId (shiftSeq ξ 0) n)) ∧
      ∀ hk : 0 < k, ∀ n, tauK (shiftSeq ξ 0) (k : ℤ) = some n → betaR ξ 0 ⟨k, hk⟩ = some (n : ℤ) := by
  filter_upwards [ae_oscZ W] with ξ hO k
  have hR := hR_of_oscZ hO
  have ht := tauK_pos hR k
  refine ⟨by rw [ht, hitR_eq hR], ⟨eta _ k, ht, eta_eq hR k, (eta_spec hR k).2, lrEntry_eta hR k⟩, ?_⟩
  intro hk n hn
  rw [ht] at hn
  obtain rfl := Option.some.inj hn
  obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO 0 (k - 1)
  obtain ⟨m, hm, hlen, hLR, -⟩ := eta_new hR hk
  have he : (stage ξ 0 (eta (shiftSeq ξ 0) k)).LR[k]? = some (lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) k)) := by
    show (stageN (shiftSeq ξ 0) (eta (shiftSeq ξ 0) k)).LR[k]? = _
    rw [hm, hLR, List.getElem?_append_right (by simp only [LRn] at hlen; omega)]
    simp only [LRn] at hlen
    simp [hlen, hm]
  have hp := lr_time ξ hO 0 (i := k) hk h2 he
  unfold planeEdgeTime at hp
  rw [edgeTime_lamId _ le_rfl] at hp
  have : t' = ((eta (shiftSeq ξ 0) k : ℕ) : ℤ) := by
    have := Option.some.inj hp
    simp at this
    omega
  show rightPathPlane ξ (k - 1) (0, true) = _
  rw [h1, this]

end BipolarBusemann.Internal.Section4

end
