module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1BStage
public import BipolarBusemann.Internal.Section4.BallDetH1BHall
public import BipolarBusemann.Internal.Section4.BallDetH1ABeta
public import BipolarBusemann.Internal.Section4.BallDetH2SFinal

/-!
# `h1`, Stage A for the real objects (packet H1-B)

* `H1AGood ξ`: the almost sure regularity used: `CmpCtx` at every `τ_k`, long upper-left lists in the plane, and good
  walks `M_{s,∞}`.  `h1AGood_ae`: it holds almost surely (non-vacuity).
* `stageA_det`: **pointwise determination of the Stage A restriction by `(T, hatMap')`**, at an east time with
  `β_n(1) = λ'_0` for both walks: if `T` and `hatMap'` agree, then
  `ballOfSub ζ₀ (Old ∪ PrimeEdges) (betaFlagsE) λ_n` agree.

Findings (see `BallDetH1BHall`): for `β_n(1) ≠ λ'_0` the old active edge `λ_n` is not an edge of `PrimeEdges ξ n`, so `T.UL`
is not shared; the root edge is then a new edge and the glue has no shared dart at `head(λ_n)`; this case is not covered.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- the almost sure regularity used for Stage A -/
def H1AGood (ξ : ℤ → Step) : Prop :=
  (∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → CmpCtx ξ n) ∧
  (∀ (n : ℤ) (L : ℕ), ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) (n - a).toNat).UL.length) ∧
  (∀ s : ℤ, ZlGoodSeq (shiftSeq ξ s))

theorem h1AGood_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, H1AGood ξ := by
  filter_upwards [cmpCtx_ae W, ae_ul_long W, ae_goodSeq_all W] with ξ a b c
  exact ⟨a, b, c⟩

variable {ξ ξ' : ℤ → Step} {n : ℕ}

/-- `jdict` of the root edge of `hatMap'` is `jbeta ξ n 0` -/
theorem jdict_eq_jbeta (hc : CmpCtx ξ n) {i0 : ℕ}
    (hroot : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0))) :
    jdict (shiftSeq ξ (n : ℤ)) i0 = jbeta ξ n 0 := by
  have h1 : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (bedge (shiftSeq ξ (n : ℤ)) 0) := leftPathHalf_bedge hc.hL hc.hR 0
  rw [hroot] at h1
  have h2 := Option.some.inj h1
  rw [(jbeta_spec hc 0).1] at h2
  exact KState.lamId_inj _ h2

/-- **Stage A, pointwise.** -/
theorem stageA_det {k k' : ℤ} (hξ : H1AGood ξ) (hξ' : H1AGood ξ')
    (hk : tauK (shiftSeq ξ 0) k = some n) (hk' : tauK (shiftSeq ξ' 0) k' = some n)
    (hT : stageN (shiftSeq ξ' 0) n = stageN (shiftSeq ξ 0) n)
    (hUR : (stageN (shiftSeq ξ 0) n).UR = []) {i0 i0' : ℕ}
    (hroot : leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) 0 false) =
      some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0)))
    (hroot' : leftOutHalf (shiftSeq ξ' (n : ℤ)) (endId (shiftSeq ξ' (n : ℤ)) 0 false) =
      some (lamId (shiftSeq ξ' (n : ℤ)) (jdict (shiftSeq ξ' (n : ℤ)) i0')))
    (hj : jbeta ξ n 0 = 0) (hj' : jbeta ξ' n 0 = 0)
    (hhat : hatMap' (shiftSeq ξ (n : ℤ)) = hatMap' (shiftSeq ξ' (n : ℤ))) :
    ballOfSub (shiftSeq ξ 0) ({e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪ PrimeEdges ξ n)
        (betaFlagsE ξ n) (stageN (shiftSeq ξ 0) n).active =
      ballOfSub (shiftSeq ξ' 0) ({e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪ PrimeEdges ξ' n)
        (betaFlagsE ξ' n) (stageN (shiftSeq ξ 0) n).active := by
  classical
  set Z := shiftSeq ξ 0 with hZ
  set Z' := shiftSeq ξ' 0 with hZ'
  set T := stageN Z n with hTdef
  have hc := hξ.1 k n hk
  have hc' := hξ'.1 k' n hk'
  have hUL := hξ.2.1 (n : ℤ)
  have hUL' := hξ'.2.1 (n : ℤ)
  have hG0 := hξ.2.2 0
  have hG0' := hξ'.2.2 0
  have hUR' : (stageN Z' n).UR = [] := by rw [hT]; exact hUR
  have hT0 : Good T := good_stageN Z n
  have hactZ' : (stageN Z' n).active = T.active := by rw [hT]
  -- the root edges are `λ_n`
  have he0 : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i0) = T.active := by
    rw [hatEdgeId_lam, jdict_eq_jbeta hc hroot, hj]; rfl
  have he0' : hatEdgeId ξ' n (lamId (Zhat (shiftSeq ξ' (n : ℤ))) i0') = T.active := by
    rw [hatEdgeId_lam, jdict_eq_jbeta hc' hroot', hj', ← hactZ']; rfl
  have ha := hatMap'_eq_ballOfSub_primeE hc hUR hUL hG0 hroot
  have ha' := hatMap'_eq_ballOfSub_primeE hc' hUR' hUL' hG0' hroot'
  rw [he0] at ha
  rw [he0'] at ha'
  have hpieces : ballOfSub Z (PrimeEdges ξ n) (betaFlagsE ξ n) T.active =
      ballOfSub Z' (PrimeEdges ξ' n) (betaFlagsE ξ' n) T.active := by
    rw [← ha, hhat, ha']
  -- the sets
  have hall := hall_of_jbeta_zero hc hUR hUL hG0.1 hj
  have hall' := hall_of_jbeta_zero hc' hUR' hUL' hG0'.1 hj'
  have hSh : ∀ e, e < T.E.length → (e ∈ PrimeEdges ξ n ↔ e ∈ T.UL) := fun e he =>
    prime_old_iff_UL hUR hall he
  have hSh' : ∀ e, e < T.E.length → (e ∈ PrimeEdges ξ' n ↔ e ∈ T.UL) := fun e he => by
    have := prime_old_iff_UL hUR' hall' (e := e) (by rw [hT]; exact he)
    rwa [hT] at this
  have hXold : ∀ e, e < T.E.length → e ∉ T.UL → (e ∈ betaFlagsE ξ' n ↔ e ∈ betaFlagsE ξ n) := by
    intro e he heU
    constructor
    · intro h
      have := betaFlagsE_old_mem_UL hc' hUR' h (by rw [hT]; exact he)
      rw [hT] at this
      exact absurd this heU
    · intro h
      exact absurd (betaFlagsE_old_mem_UL hc hUR h he) heU
  have hDe : T.active ∈ PrimeEdges ξ n := lamn_mem_prime hc hj
  have hDe' : T.active ∈ PrimeEdges ξ' n := by rw [← hactZ']; exact lamn_mem_prime hc' hj'
  have hv0 : edgeEnd Z T.active false = some (endId Z n false) := edgeEnd_lam_false Z n
  have hv0' : edgeEnd Z' T.active false = some (endId Z' n false) := by
    rw [← hactZ']; exact edgeEnd_lam_false Z' n
  have hmem1 : T.active ∈ ({e | e < T.E.length} : Set ℕ) ∪ PrimeEdges ξ n := Or.inr hDe
  have hmem2 : T.active ∈ ({e | e < T.E.length} : Set ℕ) ∪ PrimeEdges ξ' n := Or.inr hDe'
  obtain ⟨x, hx⟩ := ballOfSub_spec_of_root hG0.1 hG0.2 _ (betaFlagsE ξ n) hmem1 hv0
  obtain ⟨x', hx'⟩ := ballOfSub_spec_of_root hG0'.1 hG0'.2 _ (betaFlagsE ξ' n) hmem2 hv0'
  refine localMap_ext_of_ballEq (by rw [hx.1]; rfl) (by rw [hx'.1]; rfl) fun r => ?_
  exact ballEq_glueB (r := r) (R := r + T.UL.length + 1) T hG0.1 hG0.2 hG0'.1 hG0'.2 hDe hDe' hv0 hv0' rfl hT
    hUR hSh hSh' hXold le_rfl (BallEq.of_eq hpieces)

theorem stageA_nonvacuous (W : Weights) : ∀ᵐ ξ ∂W.lawZ, H1AGood ξ := h1AGood_ae W

end BipolarBusemann.Internal.Section4

end
