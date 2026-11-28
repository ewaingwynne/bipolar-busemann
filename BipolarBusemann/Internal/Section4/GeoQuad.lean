module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoRoot

/-!
# GEO-D, part 2: the quadrant statement (`geo_quad`)

The planar content of S4-P4(d) for `M̂_{τ₁,∞}`.  By Lemma 4.2 (edge level), `E(M̂_{n,∞})` is the set of
`λ_t`, `t ≥ n`, whose tail is reachable from `λ_n^-`.  For `n = τ₁` the condition `t ≥ n` is automatic
(`reach_ge`, `hat_no_past_out` and the fact that `τ₁` is the first time `x_1` is a tail), so
`hatEdges ξ τ₁ = {t | λ_t^- reachable from x_1}`.  Directed reachability is invariant under the mirror
isomorphism (it preserves orientation), and `ι(x_1) = x̄_1`, whence `geo_quad`.

* `PlaneReg ξ`: the almost sure regularity package used by the deterministic statements;
  `ae_planeReg`, `ae_planeReg_psi` are its non-vacuity.
* `hatEdges_tau_iff`: `t ∈ hatEdges ξ τ₁ ↔ λ_t^- reachable from x_1`.
* `geo_quad`: `ι '' hatEdges ξ τ₁ = hatEdges η τ̄₁`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust Internal.Quadrant
  Internal.Section4

/-- The almost sure regularity of a plane step sequence used by the deterministic planar statements:
oscillation, vertex exhaustion, acyclicity, and `Sub213` (Lemma 2.13) for every `n`. -/
structure PlaneReg (ξ : ℤ → Step) : Prop where
  osc : OscZ ξ
  exh : VertexExh ξ
  acyc : PAcyclic ξ
  sub : ∀ n : ℤ, Sub213 ξ n

theorem ae_planeReg (W : Weights) : ∀ᵐ ξ ∂W.lawZ, PlaneReg ξ := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W,
    lemma_2_13_submap W] with ξ hO hV hP h213
  exact ⟨hO, hV, pAcyclic_of_paths ξ hP.2.2, h213⟩

theorem ae_planeReg_psi (W : Weights) : ∀ᵐ ξ ∂W.lawZ, PlaneReg (Transport.Psi ξ) := by
  have h : ∀ᵐ η ∂(W.lawZ.map Transport.Psi), PlaneReg η := by
    rw [Transport.coup_law]; exact ae_planeReg W.dual
  exact MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W) h

variable {ξ η : ℤ → Step}

section Reach

variable (hR : PlaneReg ξ)

include hR in
/-- The invariant of a directed path from `λ_n^-` when no edge of time `< n` starts at `λ_n^-`:
either the path is trivial or its last vertex is an endpoint of an edge of time `≥ n`. -/
theorem reach_inv_ge {n : ℤ}
    (hmin : ∀ s : ℤ, s < n → (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) (n, false))
    {w : Vtx ξ} (hr : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w) :
    w = Quot.mk (Glue ξ) (n, false) ∨ ∃ (t' : ℤ) (σ' : Bool), n ≤ t' ∧ Quot.mk (Glue ξ) (t', σ') = w := by
  induction hr with
  | refl => exact Or.inl rfl
  | tail hrs hstep ih =>
    rename_i w w'
    obtain ⟨t, htw, htw'⟩ := hstep
    have hnt : n ≤ t := by
      by_contra hlt
      push Not at hlt
      rcases ih with rfl | ⟨t', σ', ht', htw''⟩
      · exact hmin t hlt htw
      · exact hmin t hlt (htw.trans (hat_no_past_out hR.osc hR.exh hR.acyc (hR.sub n) hlt htw ht' htw'' hrs))
    exact Or.inr ⟨t, true, hnt, htw'⟩

include hR in
/-- With the same hypothesis, a vertex reachable from `λ_n^-` that is the tail of `λ_t` has `n ≤ t`. -/
theorem reach_ge {n : ℤ}
    (hmin : ∀ s : ℤ, s < n → (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) (n, false))
    {t : ℤ} (hr : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (t, false))) :
    n ≤ t := by
  by_contra hlt
  push Not at hlt
  rcases reach_inv_ge hR hmin hr with h | ⟨t', σ', ht', htw⟩
  · exact hmin t hlt h
  · exact hmin t hlt (hat_no_past_out hR.osc hR.exh hR.acyc (hR.sub n) hlt rfl ht' htw hr)

end Reach

section Tau

variable (hR : PlaneReg ξ) {n : ℕ} (hn : tauK (shiftSeq ξ 0) 1 = some n)

include hR hn in
/-- `λ_{τ₁}^- = λ_0^+`. -/
theorem tau_vtx : (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ) = Quot.mk (Glue ξ) (0, true) := by
  have h : rightOutPlane ξ 0 true = some (n : ℤ) := lemma43R_det hR.osc hn
  exact rightOutPlane_vtx h

include hR hn in
/-- No edge of time `< τ₁` starts at `x_1`. -/
theorem tau_first : ∀ s : ℤ, s < (n : ℤ) →
    (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) ((n : ℤ), false) := by
  intro s hs heq
  have hv := tau_vtx hR hn
  by_cases hs0 : s < 0
  · have hreach : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) ((0 : ℤ), false))
        (Quot.mk (Glue ξ) ((n : ℤ), false)) :=
      ReflTransGen.single ⟨0, rfl, hv.symm⟩
    have := hat_no_past_out hR.osc hR.exh hR.acyc (hR.sub 0) hs0 heq (le_refl 0) hv.symm hreach
    have hst : PStep ξ (Quot.mk (Glue ξ) ((0 : ℤ), false)) (Quot.mk (Glue ξ) ((0 : ℤ), false)) :=
      ⟨0, rfl, hv.symm.trans this⟩
    exact hR.acyc _ (TransGen.single hst)
  · push Not at hs0
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = (k : ℤ) := ⟨s.toNat, by omega⟩
    have h1 := (quot_eq_iff_endId ξ 0 k n false false).1 (by rw [zero_add, zero_add]; exact heq)
    obtain ⟨v, -, hvn, hmin⟩ := tauK_spec hn
    exact hmin k (by exact_mod_cast hs) (h1.trans hvn)

include hR hn in
/-- **Edge set of `M̂_{τ₁,∞}`**: `λ_t ∈ M̂_{τ₁,∞}` iff `λ_t^-` is reachable from `x_1`. -/
theorem hatEdges_tau_iff (t : ℤ) :
    t ∈ hatEdges ξ (n : ℤ) ↔
      ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) ((n : ℤ), false)) (Quot.mk (Glue ξ) (t, false)) := by
  rw [lemma42_edges hR.osc hR.exh hR.acyc (n : ℤ) (hR.sub n)]
  exact ⟨fun h => h.2, fun h => ⟨reach_ge hR (tau_first hR hn) h, h⟩⟩

end Tau

section Mirror

variable (I : MirrorPlaneIso ξ η)

theorem pstep_vtx_iff (v w : Vtx ξ) : PStep η (I.vtx v) (I.vtx w) ↔ PStep ξ v w := by
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨t, rfl⟩ := I.tm.surjective s
    refine ⟨t, I.vtx_bijective.1 ?_, I.vtx_bijective.1 ?_⟩
    · rw [I.vtx_mk]; exact h1
    · rw [I.vtx_mk]; exact h2
  · rintro ⟨t, h1, h2⟩
    exact ⟨I.tm t, by rw [← h1, I.vtx_mk], by rw [← h2, I.vtx_mk]⟩

theorem reach_vtx_iff (v w : Vtx ξ) :
    ReflTransGen (PStep η) (I.vtx v) (I.vtx w) ↔ ReflTransGen (PStep ξ) v w := by
  constructor
  · intro h
    have key : ∀ a b : Vtx η, ReflTransGen (PStep η) a b →
        ReflTransGen (PStep ξ) (I.vtxEquiv.symm a) (I.vtxEquiv.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact ReflTransGen.refl
      | @tail b c _ hs ih =>
        refine ih.tail ?_
        rw [← pstep_vtx_iff I]
        have e1 : I.vtx (I.vtxEquiv.symm b) = b := I.vtxEquiv.apply_symm_apply b
        have e2 : I.vtx (I.vtxEquiv.symm c) = c := I.vtxEquiv.apply_symm_apply c
        rw [e1, e2]; exact hs
    have := key _ _ h
    have e1 : I.vtxEquiv.symm (I.vtx v) = v := I.vtxEquiv.symm_apply_apply v
    have e2 : I.vtxEquiv.symm (I.vtx w) = w := I.vtxEquiv.symm_apply_apply w
    rwa [e1, e2] at this
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((pstep_vtx_iff I _ _).2 hs)

end Mirror

/-- **GEO-2 (quadrant).**  The mirror carries `M̂_{τ₁,∞}(ξ)` onto `M̂_{τ̄₁,∞}(η)` (as sets of edge times). -/
theorem geo_quad (hRξ : PlaneReg ξ) (hRη : PlaneReg η) (I : MirrorPlaneIso ξ η)
    (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    I.tm '' hatEdges ξ (tau1Z ξ) = hatEdges η (tau1Z η) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hτ
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hτ'
  obtain ⟨h1, h2⟩ := geo_root hRξ.osc hRη.osc I hτ hτ'
  rw [tau1Z_of_tauK hn] at h1 ⊢
  rw [tau1Z_of_tauK hn'] at h2 ⊢
  have hroot : I.vtx (Quot.mk (Glue ξ) ((n : ℤ), false)) = Quot.mk (Glue η) ((n' : ℤ), false) := by
    rw [I.vtx_mk]
    exact (leftOutPlane_vtx h1).trans (rightOutPlane_vtx h2).symm
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hatEdges_tau_iff hRξ hn] at ht
    rw [hatEdges_tau_iff hRη hn', ← hroot, ← I.vtx_mk (t, false)]
    exact (reach_vtx_iff I _ _).2 ht
  · intro hs
    rw [hatEdges_tau_iff hRη hn', ← hroot] at hs
    obtain ⟨t, rfl⟩ := I.tm.surjective s
    refine ⟨t, ?_, rfl⟩
    rw [hatEdges_tau_iff hRξ hn]
    rw [← I.vtx_mk (t, false)] at hs
    exact (reach_vtx_iff I _ _).1 hs

end BipolarBusemann

end
