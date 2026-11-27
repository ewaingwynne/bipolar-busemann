/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Quadrant.RegenQuadrant
public import BipolarBusemann.Internal.Quadrant.StructureBead

/-!
# Additivity over the bead segments (G2; `bg25:eq4.10`, `eq4.12`)

* `ZwalkN_qCutTime`: `Ẑ(T_m) = Σ_{j ≤ m} Ẑ(Z_j)`, where `Ẑ(w)` (`wordVec w`) is the endpoint of the
  segment walk.
* `ae_xdp_add_qCutTime`: almost surely, for both XDP kinds,
  `XDP(λ̂_0^-, λ̂_{T_{m+1}}^-) = Σ_{j ≤ m} XDP(λ̂_{T_j}^-, λ̂_{T_{j+1}}^-)`.
  The later cut vertex lies outside `M̂_{0, T_j - 1}` by the cut invariant `cutInv_all`
  (`u2`: the upper-right vertices of later stages have id `≥ nv`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The endpoint `Ẑ(w)` of the walk with increments the word `w`. -/
def wordVec (w : List Step) : ℤ × ℤ := (w.map Step.vec).sum

theorem sum_map_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem ZwalkN_seg (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b) :
    ZwalkN ζ b = ZwalkN ζ a + wordVec (Regen.seg ζ a b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [wordVec, Regen.seg, List.map_map, Nat.add_sub_cancel_left]
  have := sum_map_range_eq (fun i => (ζ (a + i)).vec) c
  rw [Function.comp_def, this]
  simp only [ZwalkN]
  rw [Finset.sum_range_add]

/-- **Additivity of `Ẑ(T_m)` over the segments** (`bg25:eq4.10`/`eq4.12`, walk part), a.s.:
`Ẑ(T_m) = Σ_{j<m} Ẑ(Z_{j+1})`. -/
theorem ae_ZwalkN_qCutTime (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ m : ℕ,
      ZwalkN ζ (qCutTime ζ m) = ∑ j ∈ Finset.range m, wordVec (qZ ζ (j + 1)) := by
  filter_upwards [ae_qCutTime_strictMono W hμ] with ζ hmono m
  induction m with
  | zero => simp [qCutTime_zero, ZwalkN_zero']
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have := ZwalkN_seg ζ (hmono.monotone (Nat.le_succ m))
    rw [this]
    rfl

/-- A later cut vertex lies outside `M̂_{0,n-1}`: if `A_n ∩ B_n` (`n = m + 1`) and `A_{m'+1}` with
`n ≤ m'`, then `endId (m' + 1) ≥ nv (stage m)`. -/
theorem nv_le_endId_of_later {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m m' : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) (hA' : ζ ∈ quadA (m' + 1))
    (hmm : m + 1 ≤ m') : (stageN ζ m).nv ≤ endId ζ (m' + 1) false := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  obtain ⟨hz', hUR', -⟩ := lemma_3_8_second hL hA'
  have hCI := cutInv_all hL hUR hz hB hmm
  have hc := endId_succ_east_nil hUR' hz'
  have hurV : KState.urV (stageN ζ m') = [endId ζ (m' + 1) false] := by
    rw [hc]; simp [KState.urV, hUR']
  exact hCI.u2 _ (by rw [hurV]; simp)

/-- **XDP additivity over the bead segments** (`bg25:eq4.10`, `eq4.12`), a.s., for both XDP kinds:
`XDP(λ̂_0^-, λ̂_{T_{m+1}}^-) = Σ_{j ≤ m} XDP(λ̂_{T_j}^-, λ̂_{T_{j+1}}^-)` (with `T_0 = 0`). -/
theorem ae_xdp_add_qCutTime (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (X : XDPKind) (m : ℕ),
      X.dist (hpOf ζ (endId ζ 0 false)) (hpOf ζ (endId ζ (qCutTime ζ (m + 1)) false)) =
        ∑ j ∈ Finset.range (m + 1), X.dist (hpOf ζ (endId ζ (qCutTime ζ j) false))
          (hpOf ζ (endId ζ (qCutTime ζ (j + 1)) false)) := by
  filter_upwards [ae_L_nonneg W hμ, ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ,
    ae_xdp_add_cut W hμ] with ζ hL hmono hmem hxdp X m
  induction m with
  | zero => simp [qCutTime_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    obtain ⟨h1, hA, hB⟩ := hmem m
    obtain ⟨h1', hA', -⟩ := hmem (m + 1)
    obtain ⟨M, hM⟩ : ∃ M, qCutTime ζ (m + 1) = M + 1 := ⟨qCutTime ζ (m + 1) - 1, by omega⟩
    obtain ⟨M', hM'⟩ : ∃ M', qCutTime ζ (m + 1 + 1) = M' + 1 :=
      ⟨qCutTime ζ (m + 1 + 1) - 1, by omega⟩
    have hlt : qCutTime ζ (m + 1) < qCutTime ζ (m + 1 + 1) := hmono (by omega)
    rw [hM] at hA hB
    rw [hM'] at hA'
    have hx : hpNat (hpOf ζ (endId ζ 0 false)) < (stageN ζ M).nv := by
      show endId ζ 0 false < _
      rw [endId_zero_false]
      have := (inv_stageN ζ M).nv2
      omega
    have hy : (stageN ζ M).nv ≤ hpNat (hpOf ζ (endId ζ (M' + 1) false)) :=
      nv_le_endId_of_later hL hA hB hA' (by omega)
    have := hxdp M hA hB X _ _ hx hy
    rw [hM, hM']
    exact this

end BipolarBusemann.Internal.Quadrant
