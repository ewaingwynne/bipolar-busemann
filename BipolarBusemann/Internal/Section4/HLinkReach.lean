module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HLinkVtx
public import BipolarBusemann.Internal.Section4.BR2QAe
public import BipolarBusemann.Internal.Section4.QBusCut
public import BipolarBusemann.Internal.Section4.Lemma42Edge

/-!
# `hlink`, part 2: reachability from the root (packet HL)

Both sides of the side-edge dictionary characterise the edges reachable from the root `λ_n^-` (`ζ = shiftSeq ξ n`):

* `hl_reach_of_s1c`: an `S_1`-created edge `λ_k` has its tail `λ_{n+k}^-` reachable from `λ_n^-` in the plane
  (every vertex of the quadrant map `M(Ẑ)` is reachable from the source: `qb_reach_source`; the canonical dictionary
  `canon_endId_iff` and the BH1 identification `quot_eq_iff_endId` carry the path to the plane);
* `hl_hat_reach_s1v`: a vertex reachable from `λ_n^-` through edges of `M̂_{n,∞}` (`HatStep`) is the endpoint of an
  edge `λ_{n+k}` whose endpoint id is `S_1`-created (induction along the path, using the out-closure
  `s1c_of_tail` of `HLinkVtx`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Relation Quiver BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball MeasureTheory

section
variable {ξ : ℤ → Step} {n : ℤ}

/-- Vertices of `M(Ẑ)` reachable from the source are plane-reachable from `λ_n^-`. -/
theorem hl_path_reach
    (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ n) n' ≤ c) (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ n) n' ≤ c)
    {b : HalfPlane (Zhat (shiftSeq ξ n))} (p : Quiver.Path (hpOf (Zhat (shiftSeq ξ n)) 0) b) :
    ∃ (i : ℕ) (σ : Bool), endId (Zhat (shiftSeq ξ n)) i σ = hpNat b ∧
      ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false))
        (Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) i : ℕ), σ)) := by
  induction p with
  | nil =>
    refine ⟨0, false, endId_zero_false _, ?_⟩
    rw [jdict_zero, Nat.cast_zero, add_zero]
    exact ReflTransGen.refl
  | cons p e ih =>
    obtain ⟨i, σ, hi, hr⟩ := ih
    obtain ⟨k, -, hk1, hk2⟩ := arrow_data e
    have hq : (Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) i : ℕ), σ) : Vtx ξ) =
        Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) k : ℕ), false) := by
      rw [quot_eq_iff_endId ξ n _ _ _ _, canon_endId_iff hL hR]
      exact hi.trans hk1.symm
    refine ⟨k, true, hk2, ?_⟩
    rw [hq] at hr
    exact hr.tail ⟨n + (jdict (shiftSeq ξ n) k : ℕ), rfl, rfl⟩

theorem hl_reach_of_s1c
    (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ n) n' ≤ c) (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ n) n' ≤ c)
    (hg : QbGood (Zhat (shiftSeq ξ n))) (k : ℕ)
    (hs : S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k)) :
    ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (n + (k : ℤ), false)) := by
  obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ hs
  have hik : jdict (shiftSeq ξ n) i = k := KState.lamId_inj _ hi
  have hcr : QbCreated (Zhat (shiftSeq ξ n)) (endId (Zhat (shiftSeq ξ n)) i false) :=
    qbCreated_of_edgeEnd (edgeEnd_lamId _ i false)
  obtain ⟨j, hj⟩ := (qbCreated_iff hg _).1 hcr
  obtain ⟨p⟩ := qb_reach_source hg (x := hpOf (Zhat (shiftSeq ξ n)) (endId (Zhat (shiftSeq ξ n)) i false)) hj
  obtain ⟨i', σ, h1, h2⟩ := hl_path_reach hL hR p
  have hq : (Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) i' : ℕ), σ) : Vtx ξ) =
      Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) i : ℕ), false) := by
    rw [quot_eq_iff_endId ξ n _ _ _ _, canon_endId_iff hL hR]
    exact h1
  rw [hq, hik] at h2
  exact h2

/-- Plane-reachability through edges of `M̂_{n,∞}` forces the endpoint to be `S_1`-created. -/
theorem hl_hat_reach_s1v
    (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ n) n' ≤ c) (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ n) n' ≤ c)
    {w : Vtx ξ} (hw : ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) w) :
    ∃ (k : ℕ) (σ : Bool), (Quot.mk (Glue ξ) (n + (k : ℤ), σ) : Vtx ξ) = w ∧
      S1V (shiftSeq ξ n) (endId (shiftSeq ξ n) k σ) := by
  induction hw with
  | refl =>
    exact ⟨0, false, by simp, s1v_root hL⟩
  | tail _ hstep ih =>
    obtain ⟨k, σ, hk, hv⟩ := ih
    obtain ⟨t, ht, h1, h2⟩ := hstep
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = n + (j : ℤ) := ⟨(t - n).toNat, by have := ht.1; omega⟩
    have he : endId (shiftSeq ξ n) j false = endId (shiftSeq ξ n) k σ :=
      (quot_eq_iff_endId ξ n _ _ _ _).1 (h1.trans hk.symm)
    have hS : S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) j) :=
      s1c_of_tail hL hR j (by rw [he]; exact hv)
    exact ⟨j, true, h2, s1v_of_s1c hL hR j true hS⟩

end

end BipolarBusemann.Internal.Section4
