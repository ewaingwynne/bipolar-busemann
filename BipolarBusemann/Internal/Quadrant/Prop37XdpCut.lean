/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37GeodRestrict
public import BipolarBusemann.Internal.Quadrant.Prop37ShiftDist

/-!
# Prop 3.7, XDP monotonicity, step 1: `hfun` of a cut word is `1 +` the XDP distance in the quadrant map

For a good sample path `ζ` and a cut `m` (`A_{m+1} ∩ B_{m+1}`) the past word `u = ζ|[0, m+1)` satisfies
`hfun X u = h + 1` where `h = XDP_{M̂(ζ)}(λ̂_0^-, λ̂_{m+1}^-)` (`hfun_seg_cut`); and `hfun X [] = 0`
(`hfun_nil`).  This identifies the `ℕ`-valued component of the generating variable of `F_k` with a
quadrant-map distance.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The class of the word `ζ|[0, m+1)` at a cut `m`. -/
theorem clsAll_seg_cut (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m)
    (M' : Rep (m + 1) (((ZwalkN ζ m).1 + 1).toNat) ((1 - (ZwalkN ζ m).2).toNat))
    (K : KIso (stageN ζ m) M'.1) :
    clsAll (Regen.seg ζ 0 (m + 1)) = some ⟨m + 1, ((ZwalkN ζ m).1 + 1).toNat,
      (1 - (ZwalkN ζ m).2).toNat, Quotient.mk (isoSetoid _ _ _) M'⟩ := by
  have hz := (lemma_3_8_second hg.1 hc.1).1
  have hv : wordVec (Regen.seg ζ 0 (m + 1)) = ZwalkN ζ (m + 1) := by
    have := ZwalkN_seg ζ (Nat.zero_le (m + 1))
    rw [this, ZwalkN_zero']; simp
  have hv' : ZwalkN ζ (m + 1) = ZwalkN ζ m + (1, -1) := ZwalkN_succ_east hz
  have hL := hg.1 m
  refine clsAll_eq_of_kiso (by rw [Regen.length_seg]; omega) ?_ ?_ (runSteps_seg_succ_dropLast ζ m) M' K
  · rw [hv, hv']
    simp only [Prod.fst_add]
  · rw [hv, hv']
    simp only [Prod.snd_add]
    congr 1; omega

/-- **`hfun` at a cut.**  `hfun X (ζ|[0, m+1)) = h + 1`, where `h` is the XDP distance
`XDP(λ̂_0^-, λ̂_{m+1}^-)` in the quadrant map. -/
theorem hfun_seg_cut (hg : BeadGood ζ) (X : XDPKind) {m : ℕ} (hc : IsCut ζ m) :
    ∃ h : ℕ, hfun X (Regen.seg ζ 0 (m + 1)) = h + 1 ∧
      X.dist (hpOf ζ (endId ζ 0 false)) (hpOf ζ (endId ζ (m + 1) false)) =
        (((h : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨M', ⟨K⟩⟩ := exists_rep_stage hg.1 hc.1
  have hcls := clsAll_seg_cut hg hc M' K
  obtain ⟨p, s, t, g, -, hs, ht, hgeo, -, hlen, -, -⟩ := qGeod_restrict_bead hg X true hc M' K
  refine ⟨g.length, ?_, ?_⟩
  · unfold hfun
    exact (congrArg (lenCode X) hcls).trans ((lenCode_some X _).trans
      (by rw [hlen] : (match geodLen? X (Quotient.mk (isoSetoid _ _ _) M') with
        | none => 0 | some h => h + 1) = g.length + 1))
  · have h1 := dist_vid hg.1 hc.1 hc.2 K X s t
    have h2 : vidH (m := m) (ζ := ζ) K s = hpOf ζ (endId ζ 0 false) := by
      rw [endId_zero_false]; exact (isSourceV_iff_vid hg.1 hc.1 K s).mp hs
    have h3 : vidH (m := m) (ζ := ζ) K t = hpOf ζ (endId ζ (m + 1) false) :=
      (isSinkV_iff_vid hg.1 hc.1 K t).mp ht
    have h4 : X.dist s t = (((g.length : ℕ) : ℕ∞) : WithBot ℕ∞) := hgeo.2
    rw [← h4, ← h1, h2, h3]

/-- The empty word has no class: `hfun X [] = 0`. -/
theorem hfun_nil (X : XDPKind) : hfun X [] = 0 := by
  have hnone : clsAll [] = none := by
    unfold clsAll
    split_ifs with h
    · exfalso
      obtain ⟨x, ⟨h1, h2, h3, h4⟩, -⟩ := h
      obtain ⟨M, -, ⟨K⟩⟩ := h4
      have h0 : x.1 = 0 := by simpa using h1
      have hd : (0 : ℕ) < 2 * (runSteps ([] : List Step).dropLast).E.length := by
        simp [runSteps, KState.init]
      have := (K.e.symm ⟨0, hd⟩).2
      omega
    · rfl
  unfold hfun
  rw [hnone]; rfl

end BipolarBusemann.Internal.Quadrant

end
