module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CommonCutDesc
public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Internal.Section4.ContainTau

/-!
# S16.5: the right boundary is an admissible sequence for `K = ℤ` (packet B7)

Almost surely, the vertices `eastVtx ζ j`, `j ≥ 1` (`ζ = shiftSeq ξ 0`), of the lower-right boundary
`{λ_0} ∪ β_0^R` are pairwise distinct, and every boundary vertex `x_k`, `k ∈ ℤ`, of `M_{0,∞}` reaches all but
finitely many of them.  For `k ≥ 1` this is the boundary path; for `x_k = λ_{τ_k}^-` in general it is the merging of
the rightmost paths from `λ_{τ_k}^+` and `λ_0^+` (`lemma_2_15_right`), transported to `M_{0,∞}` as in
`ae_common_descendant`, the merged tail being identified with `eastVtx` through `lemma_4_3_right`
(`β_0^R(k) = λ_{η_k}`).

* `ae_east_reach`: for every `n` there is `m₀` such that `λ_n^-` reaches `eastVtx ζ m` for `m ≥ m₀`;
* `ae_east_admissible`: `seqOf ζ (eastVtx ζ)` is `Admissible` for every family `u` with `xk ζ k = some (u k)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

/-- Deterministic core: if the rightmost path from `λ_n^+` has times `e k`, and `e (s + i)` is the time `η_{t+i+1}`
of the `(t+i+1)`-st lower-right edge, then `λ_n^-` reaches `eastVtx ζ (t + i + 1)`. -/
theorem reach_east_of_merge {ξ : ℤ → Step} {n : ℕ} (h213 : Sub213 ξ (n : ℤ)) {e : ℕ → ℤ}
    (he : ∀ k, rightPathPlane ξ k ((n : ℤ), true) = some (e k)) {m : ℕ} (s : ℕ)
    (hm : e s = ((eta (shiftSeq ξ 0) m : ℕ) : ℤ)) :
    Nonempty (Quiver.Path (hatSrc ξ n)
      (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) m) false))) := by
  have r1 := reach_rightPath h213 he s
  rw [hm] at r1
  have P1 := path_of_stepGE0 r1
  let U := usedHPEmbHalf (shiftSeq ξ 0)
  let B := halfToPlaneQEmb (halfToPlaneAt ξ 0)
  have hB : ∀ m : ℕ, B.f (⟨endId (shiftSeq ξ 0) m false, m, false, rfl⟩ : UsedHP (shiftSeq ξ 0)) =
      (Quot.mk (Glue ξ) ((m : ℤ), false) : Vtx ξ) := by
    intro m
    show (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) m false) = _
    rw [(halfToPlaneAt ξ 0).f_endId]
    simp only [zero_add]
    rfl
  obtain ⟨b, hb, pb, -⟩ := B.lift_path_mem' (hB n) P1.some
  have hbb : b = ⟨endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) m) false, eta (shiftSeq ξ 0) m, false, rfl⟩ :=
    B.inj (hb.trans (hB _).symm)
  subst hbb
  exact ⟨U.mapPath pb⟩

/-- Almost surely, every `λ_n^-` reaches all but finitely many right-boundary vertices. -/
theorem ae_east_reach (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    Nonempty (Quiver.Path (hatSrc ξ n)
      (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) m) false))) := by
  filter_upwards [lemma_2_15_right W, lemma_2_13_submap W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W, lemma_4_3_right W] with
    ξ h15 h213 hO h43 n
  have hR := hR_of_oscZ hO
  obtain ⟨hp, hq, s, t, hst⟩ := h15 ((n : ℤ), true) (0, true)
  choose e he using fun k => Option.isSome_iff_exists.1 (hp k)
  refine ⟨t + 1, by omega, fun m hm => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = t + 1 + i := ⟨m - (t + 1), by omega⟩
  have h1 := hst i
  rw [he] at h1
  have h2 := (h43 (t + 1 + i)).2.2 (by omega) (eta (shiftSeq ξ 0) (t + 1 + i)) (tauK_pos hR _)
  have h3 : rightPathPlane ξ (t + i) (0, true) = some ((eta (shiftSeq ξ 0) (t + 1 + i) : ℕ) : ℤ) := by
    have h4 : rightPathPlane ξ (t + 1 + i - 1) (0, true) = _ := h2
    rwa [show t + 1 + i - 1 = t + i by omega] at h4
  have h5 : e (s + i) = ((eta (shiftSeq ξ 0) (t + 1 + i) : ℕ) : ℤ) := by
    rw [h3] at h1
    exact Option.some.inj h1
  exact reach_east_of_merge (h213 (n : ℤ)) he (s + i) h5

theorem seqOf_east_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ+) :
    seqOf ζ (eastVtx ζ) j = hpOf ζ (endId ζ (eta ζ j) false) := by
  simp only [seqOf, eastVtx_eta hR, Option.getD_some]

/-- **S16.5.**  Almost surely, the right boundary `eastVtx ζ j`, `j ≥ 1`, is an admissible sequence for every
family `u` of vertices with `xk ζ k = some (u k)` (`K = ℤ`). -/
theorem ae_east_admissible (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) := by
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W, ae_tauK_isSome W,
    ae_east_reach W] with ξ hO htau hre u hu
  have hR := hR_of_oscZ hO
  refine ⟨fun a b hab => ?_, fun k _ => ?_⟩
  · rw [seqOf_east_eq hR, seqOf_east_eq hR] at hab
    have h1 := eastVtx_eta hR (a : ℕ)
    have h2 := eastVtx_eta hR (b : ℕ)
    have h3 : endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) a) false =
        endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) b) false := hab
    rw [← h3] at h2
    exact PNat.coe_injective (BipolarBusemann.Internal.Quadrant.rightBdy_inj hR h1 h2)
  · obtain ⟨n, hn⟩ := htau k
    obtain ⟨x, hx, hnx, -⟩ := tauK_spec hn
    obtain ⟨m₀, -, hm₀⟩ := hre n
    have hxu : x = hpNat (u k) := Option.some.inj (hx.symm.trans (hu k))
    rw [Filter.eventually_atTop]
    refine ⟨m₀.toPNat', fun j hj => ?_⟩
    have hj' : m₀ ≤ (j : ℕ) := by
      have := PNat.coe_le_coe _ _ |>.2 hj
      simp only [Nat.toPNat'_coe] at this
      split_ifs at this <;> omega
    rw [seqOf_east_eq hR]
    have hsrc : u k = hatSrc ξ n := by
      show hpOf (shiftSeq ξ 0) (hpNat (u k)) = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)
      rw [← hxu, hnx]
    rw [hsrc]
    exact hm₀ j hj'

end BipolarBusemann.Internal.Section4

end
