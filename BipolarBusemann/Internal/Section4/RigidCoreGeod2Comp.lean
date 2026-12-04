module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Sec

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 6: the transported competitor

`compSeq f P P' i i'`: the sequence of edges of the second walk made of the images under `f` of the first `i`
edges of `P`, followed by `P'` from its index `i'` on.

`competitor_dirSeq`: for a `RestrSpec f` between stage restrictions, geodesics `P ⊆ D` from `x` and `P'` from
`x'`, a dart `w0` at `x` with image at `x'`, and `f (2 * P i) = 2 * P' i'`: the darts `2 * P s`, `s < i`, and
their reverses lie in the reach, their images are forward darts of active edges, and `compSeq` is a directed
sequence of active edges of the second walk from `x'`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The transported competitor. -/
def compSeq (f : ℕ → ℕ) (P P' : ℕ → ℕ) (i i' : ℕ) : ℕ → ℕ :=
  fun s => if s < i then f (2 * P s) / 2 else P' (s - i + i')

theorem compSeq_lt {f : ℕ → ℕ} {P P' : ℕ → ℕ} {i i' s : ℕ} (h : s < i) :
    compSeq f P P' i i' s = f (2 * P s) / 2 := by
  simp only [compSeq, if_pos h]

theorem compSeq_ge {f : ℕ → ℕ} {P P' : ℕ → ℕ} {i i' s : ℕ} (h : i ≤ s) :
    compSeq f P P' i i' s = P' (s - i + i') := by
  simp only [compSeq, if_neg (not_lt.2 h)]

/-- **The transported competitor is a directed sequence of active edges.** -/
theorem competitor_dirSeq {X : XDPKind} {ζ ζ' : ℕ → Step} {K K' R : ℕ} {D D' : Set ℕ} {ρ ρ' : ℕ}
    {f : ℕ → ℕ} (hs : RestrSpec R (stageN ζ K) (stageN ζ' K') D ∅ D' ∅ ρ ρ' f) {x x' : ℕ}
    {P P' : ℕ → ℕ} (hP : IsInfGeodesic X ζ x P) (hP' : IsInfGeodesic X ζ' x' P')
    (hD : ∀ s, P s ∈ D) {i i' R0 : ℕ} (hi : 1 ≤ i) (hR : R0 + i + 1 ≤ R)
    (hst : ∀ s ≤ i, P s < (stageN ζ K).E.length)
    (hpr : ∀ s < i, ((stageN ζ K).edge (P s)).missing = false)
    (hP'i : P' i' < (stageN ζ' K').E.length) {w0 : ℕ}
    (hw0 : SideReachId (stageN ζ K) D ∅ ρ R w0) (hw0v : (stageN ζ K).vt w0 = x)
    (hw0v' : (stageN ζ' K').vt (f w0) = x')
    (hv0 : SideReachId (stageN ζ K) D ∅ ρ R0 (2 * P i)) (hfv0 : f (2 * P i) = 2 * P' i') :
    (∀ s < i, SideReachId (stageN ζ K) D ∅ ρ R (2 * P s) ∧
      SideReachId (stageN ζ K) D ∅ ρ R (2 * P s ^^^ 1)) ∧
    (∀ s < i, f (2 * P s) = 2 * (f (2 * P s) / 2) ∧
      f (2 * P s) / 2 < (stageN ζ' K').E.length) ∧
    edgeEnd ζ' (compSeq f P P' i i' 0) false = some x' ∧
    ∀ n, IsActiveEdge ζ' (compSeq f P P' i i' n) ∧
      edgeEnd ζ' (compSeq f P P' i i' n) true = edgeEnd ζ' (compSeq f P P' i i' (n + 1)) false := by
  have hsK := good_stageN ζ K
  have hsK' := good_stageN ζ' K'
  have hdart : ∀ s ≤ i, 2 * P s < 2 * (stageN ζ K).E.length ∧ 2 * P s / 2 ∈ D := fun s hs' =>
    ⟨by have := hst s hs'; omega, by rw [show 2 * P s / 2 = P s by omega]; exact hD s⟩
  have hdart' : ∀ s ≤ i, 2 * P s ^^^ 1 < 2 * (stageN ζ K).E.length ∧ (2 * P s ^^^ 1) / 2 ∈ D :=
    fun s hs' => ⟨xor1_lt (hdart s hs').1, by rw [xor1_div]; exact (hdart s hs').2⟩
  -- consecutive darts at the same vertex of the stage `K`
  have hvt : ∀ s < i, (stageN ζ K).vt (2 * P s ^^^ 1) = (stageN ζ K).vt (2 * P (s + 1)) := by
    intro s hs'
    have h1 := (hP.2.1 s).2
    rw [edgeEnd_head_eq ζ (hst s (by omega)), edgeEnd_tail_eq ζ (hst (s + 1) (by omega))] at h1
    rw [vt_xor_one_eq_en, en_fwd, vt_fwd]; exact Option.some.inj h1
  have hreach0 : ∀ r, r ≤ i → SideReachId (stageN ζ K) D ∅ ρ (R0 + r) (2 * P (i - r)) := by
    intro r
    induction r with
    | zero => intro _; simpa using hv0
    | succ r ih =>
      intro hr
      have h := ih (by omega)
      have h1 := sideReachId_same_vertex hsK h (hdart' (i - (r + 1)) (by omega))
        (by rw [hvt (i - (r + 1)) (by omega), show i - (r + 1) + 1 = i - r by omega])
      have h2 := sideReachId_inv h1
      rw [xor1_xor1] at h2
      exact h2
  have hreach : ∀ s < i, SideReachId (stageN ζ K) D ∅ ρ R (2 * P s) ∧
      SideReachId (stageN ζ K) D ∅ ρ R (2 * P s ^^^ 1) := by
    intro s hs'
    have h := hreach0 (i - s) (by omega)
    rw [show i - (i - s) = s by omega] at h
    exact ⟨sideReachId_mono h (by omega), sideReachId_mono (sideReachId_inv h) (by omega)⟩
  have hreachi : SideReachId (stageN ζ K) D ∅ ρ R (2 * P i) := sideReachId_mono hv0 (by omega)
  -- the images are forward darts of present edges
  have himg : ∀ s < i, f (2 * P s) = 2 * (f (2 * P s) / 2) ∧
      f (2 * P s) / 2 < (stageN ζ' K').E.length ∧
      ((stageN ζ' K').edge (f (2 * P s) / 2)).missing = false := by
    intro s hs'
    have hd := (hreach s hs').1
    have hnm : ¬ (2 * P s / 2 ∈ (∅ : Set ℕ) ∨
        ((stageN ζ K).E[2 * P s / 2]?.map ERec.missing) = some true) := by
      rintro (h | h)
      · exact h
      · have := (edge_missing_iff (hdart s (by omega)).1).1 h
        rw [show 2 * P s / 2 = P s by omega, hpr s hs'] at this
        exact absurd this (by simp)
    have hpar := hs.par _ hd hnm
    have hmem := hs.mem _ hd
    have hm' : ¬ (f (2 * P s) / 2 ∈ (∅ : Set ℕ) ∨
        ((stageN ζ' K').E[f (2 * P s) / 2]?.map ERec.missing) = some true) :=
      fun h => hnm ((hs.miss _ hd).1 h)
    refine ⟨by omega, by omega, ?_⟩
    cases hh : ((stageN ζ' K').edge (f (2 * P s) / 2)).missing with
    | false => rfl
    | true => exact absurd (Or.inr ((edge_missing_iff hmem.1).2 hh)) hm'
  have hact : ∀ s < i, IsActiveEdge ζ' (f (2 * P s) / 2) := fun s hs' =>
    (isActiveEdge_iff ζ' _).2 ⟨K', (himg s hs').2.1, (himg s hs').2.2⟩
  have htail : ∀ s < i, edgeEnd ζ' (f (2 * P s) / 2) false =
      some ((stageN ζ' K').vt (f (2 * P s))) := by
    intro s hs'
    rw [edgeEnd_tail_eq ζ' (himg s hs').2.1]
    conv_rhs => rw [(himg s hs').1, vt_fwd]
  have hhead : ∀ s < i, edgeEnd ζ' (f (2 * P s) / 2) true =
      some ((stageN ζ' K').vt (f (2 * P s ^^^ 1))) := by
    intro s hs'
    rw [edgeEnd_head_eq ζ' (himg s hs').2.1, hs.inv _ (hreach s hs').1, vt_xor_one_eq_en]
    conv_rhs => rw [(himg s hs').1, en_fwd]
  refine ⟨hreach, fun s hs' => ⟨(himg s hs').1, (himg s hs').2.1⟩, ?_, fun n => ?_⟩
  · rw [compSeq_lt (by omega : 0 < i), htail 0 (by omega)]
    have hv : (stageN ζ K).vt (2 * P 0) = (stageN ζ K).vt w0 := by
      have h1 := edgeEnd_tail_eq ζ (hst 0 (by omega))
      rw [hP.1] at h1
      rw [vt_fwd, hw0v]; exact (Option.some.inj h1).symm
    rw [restrSpec_vt hsK hsK' hs (hreach 0 (by omega)).1 hw0 hv, hw0v']
  · rcases Nat.lt_or_ge n i with hn | hn
    · refine ⟨by rw [compSeq_lt hn]; exact hact n hn, ?_⟩
      rw [compSeq_lt hn, hhead n hn]
      rcases Nat.lt_or_ge (n + 1) i with hn1 | hn1
      · rw [compSeq_lt hn1, htail (n + 1) hn1,
          restrSpec_vt hsK hsK' hs (hreach n hn).2 (hreach (n + 1) hn1).1 (hvt n hn)]
      · have hni : n + 1 = i := by omega
        rw [compSeq_ge hn1, show n + 1 - i + i' = i' by omega, edgeEnd_tail_eq ζ' hP'i]
        have h1 := restrSpec_vt hsK hsK' hs (hreach n hn).2 hreachi (by rw [hvt n hn, hni])
        rw [h1, hfv0, vt_fwd]
    · rw [compSeq_ge hn, compSeq_ge (by omega : i ≤ n + 1),
        show n + 1 - i + i' = n - i + i' + 1 by omega]
      exact hP'.2.1 (n - i + i')

end BipolarBusemann.Internal.Section4

end
