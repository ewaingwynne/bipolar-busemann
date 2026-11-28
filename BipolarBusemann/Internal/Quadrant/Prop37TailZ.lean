/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37TailCat

/-!
# Prop 3.7, tail triviality, step 2: `F_k` in terms of the i.i.d. segments (packet G6; S37.7)

`Zs ζ = (Z_1, Z_2, …)` is the sequence of bead segments (indexed from `0`).  The generating variable
of `F_k` is, almost surely, a function of the segment sequence only:

`qPhi (hfun X) k ζ = zPsi X k (Zs ζ)` (`ae_qPhi_eq_zPsi`),

`zPsi X k z = (⌢ θ_{m} z, Σ_{j<m} Ẑ(z_j), 1 + Σ_{j<m} (hfun z_j - 1))` with `m = zMk z k`, the number of
segments up to the hitting time of `-k` by `R̂`.  The point of the formula is that, for `z`
with `zMk z k ≥ N`, it is invariant under permutations of the first `N` segments.
-/

@[expose] public section

noncomputable section

open scoped Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

/-- The bead segments `Z_1, Z_2, …` (indexed from `0`). -/
def Zs (ζ : ℕ → Step) : ℕ → List Step := fun j => qZ ζ (j + 1)

/-- Endpoint of the walk after the first `m` words. -/
def zWsum (z : ℕ → List Step) (m : ℕ) : ℤ × ℤ := ∑ j ∈ Finset.range m, wordVec (z j)

/-- The `R̂`-coordinate after the first `m` words. -/
def zRho (z : ℕ → List Step) (m : ℕ) : ℤ := ∑ j ∈ Finset.range m, (wordVec (z j)).2

/-- `m_k`, from the word sequence only. -/
def zMk (z : ℕ → List Step) (k : ℕ) : ℕ := sSup {m | -(k : ℤ) ≤ zRho z m}

/-- The `ℕ`-valued component of the generating variable, from the word sequence only. -/
def zHs (X : XDPKind) (z : ℕ → List Step) (m : ℕ) : ℕ :=
  if m = 0 then 0 else 1 + ∑ j ∈ Finset.range m, (hfun X (z j) - 1)

/-- The generating variable of `F_k` as a function of the segment sequence. -/
def zPsi (X : XDPKind) (k : ℕ) (z : ℕ → List Step) : (ℕ → Step) × (ℤ × ℤ) × ℕ :=
  (wordsCat (fun j => z (j + zMk z k)), zWsum z (zMk z k), zHs X z (zMk z k))

theorem qZ_succ_eq (ζ : ℕ → Step) (j : ℕ) :
    qZ ζ (j + 1) = Regen.seg ζ (qCutTime ζ j) (qCutTime ζ (j + 1)) := rfl

theorem catLen_Zs {ζ : ℕ → Step} (hmono : StrictMono (qCutTime ζ)) (m : ℕ) :
    catLen (Zs ζ) m = qCutTime ζ m :=
  catLen_seg ζ (qCutTime ζ) hmono.monotone (qCutTime_zero ζ) m

theorem wordsCat_Zs {ζ : ℕ → Step} (hmono : StrictMono (qCutTime ζ)) : wordsCat (Zs ζ) = ζ :=
  funext fun i => wordsCat_seg ζ (qCutTime ζ) hmono (qCutTime_zero ζ) i

theorem zRho_Zs {ζ : ℕ → Step} (hW : ∀ m, ZwalkN ζ (qCutTime ζ m) = zWsum (Zs ζ) m) (m : ℕ) :
    zRho (Zs ζ) m = (ZwalkN ζ (qCutTime ζ m)).2 := by
  rw [hW m]
  unfold zRho zWsum
  simp [Prod.snd_sum]

theorem zMk_Zs {ζ : ℕ → Step} {k : ℕ} (hk : 1 ≤ k) (hmono : StrictMono (qCutTime ζ))
    (hmem : ∀ m, qCut ζ (qCutTime ζ (m + 1)))
    (hτ : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ))
    (hW : ∀ m, ZwalkN ζ (qCutTime ζ m) = zWsum (Zs ζ) m) : zMk (Zs ζ) k = qMk ζ k := by
  unfold zMk qMk
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  rw [zRho_Zs hW]
  constructor
  · intro h
    have hA : ζ ∈ quadA (qCutTime ζ m) := by
      cases m with
      | zero => rw [qCutTime_zero]; exact quadA_zero ζ
      | succ m => exact (hmem m).2.1
    exact le_tauR_of_quadA hτ hA h
  · intro h
    exact R_ge_of_le_tauR hk hτ h

theorem hfun_seg_pos {ζ : ℕ → Step} (hg : BeadGood ζ) (X : XDPKind) {N : ℕ} (hc : qCut ζ N) :
    1 ≤ hfun X (Regen.seg ζ 0 N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := hc.1; omega⟩
  obtain ⟨h, hh, -⟩ := hfun_seg_cut hg X (m := m) ⟨hc.2.1, hc.2.2⟩
  omega

theorem zHs_Zs {ζ : ℕ → Step} (hg : BeadGood ζ) (X : XDPKind) (hmono : StrictMono (qCutTime ζ))
    (hmem : ∀ m, qCut ζ (qCutTime ζ (m + 1))) (m : ℕ) :
    hfun X (Regen.seg ζ 0 (qCutTime ζ m)) = zHs X (Zs ζ) m := by
  induction m with
  | zero => simp [qCutTime_zero, seg_zero_eq_nil, hfun_nil, zHs]
  | succ m ih =>
    have hlt : qCutTime ζ m < qCutTime ζ (m + 1) := hmono (Nat.lt_succ_self m)
    obtain ⟨N', hN'⟩ : ∃ N', qCutTime ζ (m + 1) = qCutTime ζ m + N' :=
      ⟨qCutTime ζ (m + 1) - qCutTime ζ m, by omega⟩
    have hN'1 : 1 ≤ N' := by omega
    have hn : qCutTime ζ m = 0 ∨ qCut ζ (qCutTime ζ m) := by
      cases m with
      | zero => exact Or.inl (qCutTime_zero ζ)
      | succ m => exact Or.inr (hmem m)
    have hA : ζ ∈ quadA (qCutTime ζ m) := by
      rcases hn with h0 | hc
      · rw [h0]; exact quadA_zero ζ
      · exact hc.2.1
    have hc' : qCut (shiftN (qCutTime ζ m) ζ) N' := by
      have := hmem m
      rw [hN'] at this
      exact (qCut_add_iff hN'1 hA).1 this
    have hadd := hfun_add hg X hn hc'
    have hseg : Regen.seg (shiftN (qCutTime ζ m) ζ) 0 N' = Zs ζ m := by
      have := Regen.seg_shift ζ (qCutTime ζ m) 0 N'
      rw [add_zero] at this
      rw [← this, ← hN']
      rfl
    have hg' : BeadGood (shiftN (qCutTime ζ m) ζ) := by
      rcases hn with h0 | hc
      · rw [h0, shiftN_zero']; exact hg
      · exact beadGood_shift hg hc
    have hpos := hfun_seg_pos hg' X hc'
    rw [hseg] at hadd hpos
    rw [hN', hadd, ih]
    cases m with
    | zero => simp [zHs, Finset.sum_range_succ]; omega
    | succ m =>
      simp only [zHs, Nat.succ_ne_zero, if_false, Finset.sum_range_succ]
      omega

/-- Almost surely `zMk (Zs ζ) k = qMk ζ k` for all `k ≥ 1`. -/
theorem ae_zMk_Zs (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ k : ℕ, 1 ≤ k → zMk (Zs ζ) k = qMk ζ k := by
  filter_upwards [ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ,
    ae_tauR_finite W hμ, ae_ZwalkN_qCutTime W hμ] with ζ hmono hmem hτ hWs k hk
  exact zMk_Zs hk hmono (fun m => hmem m) (hτ k hk) hWs

/-- **`F_k` in terms of the segments.**  Almost surely, for all `k ≥ 1`, the generating variable of
`F_k` is `zPsi X k` of the i.i.d. segment sequence. -/
theorem ae_qPhi_eq_zPsi (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (X : XDPKind) :
    ∀ᵐ ζ ∂μ, ∀ k : ℕ, 1 ≤ k → qPhi (hfun X) k ζ = zPsi X k (Zs ζ) := by
  filter_upwards [ae_beadGood W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ,
    ae_tauR_finite W hμ, ae_ZwalkN_qCutTime W hμ] with ζ hg hmono hmem hτ hWs k hk
  have hmem' : ∀ m, qCut ζ (qCutTime ζ (m + 1)) := fun m => hmem m
  have hW : ∀ m, ZwalkN ζ (qCutTime ζ m) = zWsum (Zs ζ) m := hWs
  have hM := zMk_Zs hk hmono hmem' (hτ k hk) hW
  unfold qPhi zPsi
  rw [hM]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show qFut ζ k = wordsCat (fun j => Zs ζ (j + qMk ζ k))
    funext i
    rw [wordsCat_shift, catLen_Zs hmono, wordsCat_Zs hmono]
    rfl
  · exact hW _
  · exact zHs_Zs hg X hmono hmem' (qMk ζ k)

end BipolarBusemann.Internal.Quadrant

end
