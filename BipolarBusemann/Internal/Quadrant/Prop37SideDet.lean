/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideEval

/-!
# Prop 3.7, geometry, step 17: determinacy of the finite sides on a bead (packet G5b; S37.6)

`sideMapZ_eq_bead`: for a good sample path, a cut stage `m`, a representative `M'` of the bead
`M̂(T)`, `T = m + 1`, and `s` below both boundary lengths of the bead, the finite side `M̂^side_s` of the
infinite map (for the leftmost geodesic) is the class `sideMapF side s` of the left (right) part of the
class of `M'`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod

variable {ζ : ℕ → Step}

theorem sideMapZ_eq_bead (hg : BeadGood ζ) (hRinf : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (X : XDPKind)
    {m : ℕ} (hc : IsCut ζ m) {ℓ r : ℕ} (M' : Rep (m + 1) ℓ r) (K : KIso (stageN ζ m) M'.1)
    (s : ℕ) (hsL : s < (stageN ζ m).UL.length) (hsR : s < (stageN ζ m).LR.length) (side : Bool) :
    sideMapZ side true X s ζ = sideMapF side s
      ((some (⟨m + 1, ℓ, r, Quotient.mk (isoSetoid _ _ _) M'⟩ : MAll)).bind
        (if side then partL true X else partR true X)) := by
  obtain ⟨p, sv, tv, g, hqg, hsrc, hsnk, hgeo, hQ, hlen, hmap, hlt⟩ :=
    qGeod_restrict_bead hg X true hc M' K
  have hQ' : IsLeftmostGeodesic M'.1 X g := by simpa [IsQGeodesicFin] using hQ
  have hb : IsBipolar M'.1 := M'.2.1
  have hxdp : IsXDPGeodesic M'.1 X g := hQ'.1
  have hP : ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, eid K d = e) :=
    range_iff_of_bridge _ hmap hlt
  have hgt : ∀ d ∈ g, M'.1.tail d := fun d hd => (hgeo.1.1.1 d hd).2
  have hSS : IsSSPath M'.1 g := geod_isSSPath hb hsrc hsnk hxdp
  have hUL : 0 < (stageN ζ m).UL.length := by omega
  unfold sideMapZ
  rw [hqg]
  simp only [Option.bind_some]
  cases side
  · -- right side
    obtain ⟨h0, -, -, ⟨n', B, hB, -⟩⟩ := parts_spec_rep X M'
    simp only [Bool.false_eq_true, ↓reduceIte, partR]
    rw [hB]
    obtain ⟨hrp, huniq⟩ := (rightPart?_eq_some_iff X M' _).mp hB
    obtain ⟨P, hPl, N', Mr, ι, hR, hr, hmark, M'', hM'', ⟨φ⟩⟩ := hrp
    have hPg : P = g := (existsUnique_leftmostGeodesic hb X).unique hPl hQ'
    subst hPg
    obtain ⟨hbr, -, -⟩ := cutRight_spec hb hSS hR hr hmark
    obtain ⟨hF1, hF2, hF3⟩ := cutRight_facts hb hSS hR hr hmark
    obtain ⟨zr, hzr, hzrK, hvz, hvz'⟩ := right_link hg hRinf hc K hb hbr hR hF1 hF2 hF3 hUL s hsR
    have he0 : markEdgeZ ζ false = some ((stageN ζ m).LR[0]'(by omega)) := by
      unfold markEdgeZ
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [lrEntry_eq ζ (show 0 < (stageN ζ m).LR.length by omega)]
    exact side_eval hg hc hb K hgt hP false hR hr s _ hvz
      (fun u => hvz' u) he0 hzr (by simpa using hzrK) hbr hM'' φ
  · -- left side
    obtain ⟨h0, -, ⟨n', A0, hA0, -⟩, -⟩ := parts_spec_rep X M'
    simp only [↓reduceIte, partL]
    rw [hA0]
    obtain ⟨hlp, huniq⟩ := (leftPart?_eq_some_iff X M' _).mp hA0
    obtain ⟨P, hPl, N', Ml, ι, hR, hr, hmark, M'', hM'', ⟨φ⟩⟩ := hlp
    have hPg : P = g := (existsUnique_leftmostGeodesic hb X).unique hPl hQ'
    subst hPg
    obtain ⟨hbl, -, -⟩ := cutLeft_spec hb hSS hR hr hmark
    obtain ⟨hF1, hF2, hF3⟩ := cutLeft_facts hb hSS hR hr hmark
    obtain ⟨yl, hyl, hylK, hvz, hvz'⟩ := left_link hg hc K hb hbl hR hF1 hF2 hF3 s hsL
    have he0 : markEdgeZ ζ true = some ((stageN ζ m).UL[0]'hUL) := by
      unfold markEdgeZ
      simp only [↓reduceIte]
      rw [ulEntry_at_cut hg.1 hc.1 hc.2 hUL]
      simp
    exact side_eval hg hc hb K hgt hP true hR hr s _ hvz
      (fun u => hvz' u) he0 hyl (by simpa using hylK) hbl hM'' φ

theorem LR_length_cut {m : ℕ} (hA : ζ ∈ quadA (m + 1)) :
    ((stageN ζ m).LR.length : ℤ) = 1 - (ZwalkN ζ m).2 := by
  rw [LR_length_stageN ζ m,
    walkMin_eq_last (f := fun i => (ZwalkN ζ i).2) m (fun i hi => by
      have := hA i (by omega)
      have hs : (ZwalkN ζ (m + 1)).2 = (ZwalkN ζ m).2 - 1 := by
        have h1 := hA m (by omega)
        have h2 := R_succ_ge ζ m
        omega
      omega)]
  ring

open scoped ENNReal NNReal
open MeasureTheory

/-- **Determinacy of the finite sides on `E_k(s)`** (`bg25:prop4.7#on-Ek-determined`), `q = L`:
almost surely on `E_k(s)`, `M̂^{side}_s` is `sideMapF side s` of the left (right) part of the class of the
past map `M̂(T_{m_k})`. -/
theorem ae_sideMapZ_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (X : XDPKind) (s : ℕ) (side : Bool) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → sideMapZ side true X s ζ =
      sideMapF side s ((clsAll (qPast ζ k)).bind (if side then partL true X else partR true X)) := by
  filter_upwards [ae_beadGood W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ,
    ae_qCutTime_range W hμ, ae_tauR_finite W hμ, ae_qMk W hμ] with
    ζ hg hmono hmem hrange hτ hMk hE
  have hrange' : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n := fun n hn => (hrange n).1 hn
  have hmk : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k :=
    ⟨(hMk.1 k hk).1, (hMk.1 k hk).2.1⟩
  obtain ⟨hn, -, -⟩ := (qT_eq_iff_max hk hmono (fun m => hmem m) hrange' (hτ k hk) hmk
    (n := qT ζ k)).mp rfl
  have hRinf : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c := by
    intro c
    obtain ⟨n, -, hn⟩ := hτ (c.natAbs + 1) (by omega)
    exact ⟨n, by rw [hn]; omega⟩
  obtain ⟨hE1, hE2⟩ := hE
  have hT0 : qT ζ k ≠ 0 := by
    intro h0
    have : ZwalkN ζ (qT ζ k) = (0, 0) := by rw [h0]; exact ZwalkN_zero' ζ
    rw [this] at hE1
    simp at hE1
    omega
  have hcut : qCut ζ (qT ζ k) := hn.resolve_left hT0
  obtain ⟨m, hm⟩ : ∃ m, qT ζ k = m + 1 := ⟨qT ζ k - 1, by omega⟩
  have hcm : IsCut ζ m := by
    obtain ⟨-, hA, hB⟩ := hcut
    rw [hm] at hA hB
    exact ⟨hA, hB⟩
  obtain ⟨M', ⟨K⟩⟩ := exists_rep_stage hg.1 hcm.1
  have hz := (lemma_3_8_second hg.1 hcm.1).1
  have hstep : ZwalkN ζ (m + 1) = ZwalkN ζ m + (1, -1) := ZwalkN_succ_east hz
  have hZ : ZwalkN ζ (qT ζ k) = ZwalkN ζ (m + 1) := by rw [hm]
  rw [hZ, hstep] at hE1 hE2
  simp only [Prod.fst_add, Prod.snd_add] at hE1 hE2
  have hUL := UL_length_stageN hg.1 m
  have hLR := LR_length_cut hcm.1
  have hsL : s < (stageN ζ m).UL.length := by omega
  have hsR : s < (stageN ζ m).LR.length := by omega
  have hcls := (qGeod_restrict_past hg X true hm hcm M' K).1
  rw [hcls]
  exact sideMapZ_eq_bead hg hRinf X hcm M' K s hsL hsR side

/-- **`hA` of `product_formula_of_determined` for the real objects** (`q = L`, left side). -/
theorem determined_left (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (X : XDPKind) (s : ℕ) (S : Set (Option MapWM)) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ {ζ | sideMapZ true true X s ζ ∈ S} ↔
      qPast ζ k ∈ SL true X {o | sideMapF true s o ∈ S}) := by
  filter_upwards [ae_sideMapZ_eq W hμ hk X s true] with ζ h hE
  have := h hE
  simp only [↓reduceIte] at this
  simp only [Set.mem_ofPred_eq, SL, this]

/-- **`hB` of `product_formula_of_determined` for the real objects** (`q = L`, right side). -/
theorem determined_right (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (X : XDPKind) (s : ℕ) (S : Set (Option MapWM)) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ {ζ | sideMapZ false true X s ζ ∈ S} ↔
      qPast ζ k ∈ SR true X {o | sideMapF false s o ∈ S}) := by
  filter_upwards [ae_sideMapZ_eq W hμ hk X s false] with ζ h hE
  have := h hE
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  simp only [Set.mem_ofPred_eq, SR, this]

/-- **The product formula of Prop 3.7 for the finite sides** (`q = L`): for `A = {M̂^L_s ∈ S_L}`,
`B = {M̂^R_s ∈ S_R}` (measurable events) and `C ∈ F_k`,
`μ(A ∩ B ∩ E_k(s) ∩ C) = ∫_C E[1_A | F_k] E[1_B | F_k] 1_{E_k(s)} dμ`.  Conditional helper: the measurability
of the two events is supplied by the caller (G6). -/
theorem product_formula_sides (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    {k : ℕ} (hk : 1 ≤ k) (X : XDPKind) (s : ℕ) (SL' SR' : Set (Option MapWM))
    (hAm : MeasurableSet {ζ | sideMapZ true true X s ζ ∈ SL'})
    (hBm : MeasurableSet {ζ | sideMapZ false true X s ζ ∈ SR'})
    {C : Set (ℕ → Step)} (hC : MeasurableSet[qFilt (hfun X) k] C) :
    μ.real ({ζ | sideMapZ true true X s ζ ∈ SL'} ∩ {ζ | sideMapZ false true X s ζ ∈ SR'} ∩ Ek s k ∩ C) =
      ∫ ζ in C, μ[{ζ | sideMapZ true true X s ζ ∈ SL'}.indicator (fun _ => (1 : ℝ)) | qFilt (hfun X) k] ζ *
        μ[{ζ | sideMapZ false true X s ζ ∈ SR'}.indicator (fun _ => (1 : ℝ)) | qFilt (hfun X) k] ζ *
        (Ek s k).indicator (fun _ => (1 : ℝ)) ζ ∂μ :=
  product_formula_of_determined W hμ hk true X {o | sideMapF true s o ∈ SL'}
    {o | sideMapF false s o ∈ SR'} s hAm hBm (determined_left W hμ hk X s SL')
    (determined_right W hμ hk X s SR') hC

end BipolarBusemann.Internal.Quadrant

end
