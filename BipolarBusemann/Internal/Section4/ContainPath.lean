module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainPlane
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.ContainQEmb
public import BipolarBusemann.Internal.Quadrant.StructureCutProp

/-!
# BG25 Lemma 5.2: directed paths from `x_k` lie in `M̂_{τ_k,∞}` (packet B6a)

`tauK_spec`: `τ_k` is the first time `n` at which `x_k = λ_n^-` (so no earlier edge starts at `x_k`).

`pathEdgeIds p`: the ids `e.1` of the arrows of a path in a half-plane quiver.

`contain_paths`: almost surely, for every `k ∈ ℤ` with `τ_k = n` and `x_k = v`, every arrow of every directed
path of the quiver `HalfPlane (shiftSeq ξ 0)` starting from `v` is `λ_j` for a time `j` with `n ≤ j` and
`j ∈ hatEdges ξ n`, i.e. an edge of `M̂_{τ_k,∞}`.  The proof is the induction along the path of the plane-level
statement `hat_no_past_out` (via the BH1 dictionary `planeVtxOf`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Relation BipolarBusemann.Internal.Quadrant MeasureTheory
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- `τ_k` is the first `n` with `λ_n^- = x_k`. -/
theorem tauK_spec {ζ : ℕ → Step} {k : ℤ} {n : ℕ} (h : tauK ζ k = some n) :
    ∃ v, xk ζ k = some v ∧ endId ζ n false = v ∧ ∀ s : ℕ, s < n → endId ζ s false ≠ v := by
  classical
  unfold tauK at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    obtain ⟨v, hv, hn⟩ := Nat.find_spec hex
    refine ⟨v, hv, hn, fun s hs hsv => ?_⟩
    exact Nat.find_min hex hs ⟨v, hv, hsv⟩

/-- The ids of the arrows of a path in the half-plane quiver. -/
def pathEdgeIds {ζ : ℕ → Step} : ∀ {a b : HalfPlane ζ}, Quiver.Path a b → List ℕ
  | _, _, .nil => []
  | _, _, .cons p e => pathEdgeIds p ++ [e.1]

theorem hatReach_pStep {ξ : ℤ → Step} {n : ℤ} {a b : Vtx ξ}
    (h : ReflTransGen (HatStep ξ n) a b) : ReflTransGen (PStep ξ) a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨e, _, h1, h2⟩ := hs
    exact ih.tail ⟨e, h1, h2⟩

/-- Plane level: from `λ_n^-`, inside `M̂_{n,∞}`, no past edge `λ_s` (`s < n`) starts at a vertex other than
`λ_n^-`. -/
theorem hat_reach_no_past {ξ : ℤ → Step} {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h : Sub213 ξ n) {s : ℤ} (hs : s < n) {w : Vtx ξ}
    (hsw : (Quot.mk (Glue ξ) (s, false) : Vtx ξ) = w)
    (hr : ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) w) :
    w = Quot.mk (Glue ξ) (n, false) := by
  rcases ReflTransGen.cases_tail hr with rfl | ⟨x, -, t, ht, -, h2⟩
  · rfl
  · exact hat_no_past_out hO hV hA h hs hsw ht.1 h2 (hatReach_pStep hr)

/-- The induction along a path of the half-plane quiver. -/
theorem path_in_hatEdges {ξ : ℤ → Step} {n : ℕ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h : Sub213 ξ (n : ℤ))
    (hmin : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false)
    {a b : HalfPlane (shiftSeq ξ 0)} (p : Quiver.Path a b)
    (hr : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
      (planeVtxOf ξ 0 a)) :
    (∀ i ∈ pathEdgeIds p, ∃ k : ℕ, i = lamId (shiftSeq ξ 0) k ∧ (k : ℤ) ∈ hatEdges ξ (n : ℤ)) ∧
      ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false)) (planeVtxOf ξ 0 b) := by
  induction p with
  | nil => exact ⟨by simp [pathEdgeIds], hr⟩
  | cons p e ih =>
    rename_i c d
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨k, hk1, hk2, hk3⟩ := arrow_data e
    have hc : planeVtxOf ξ 0 c = Quot.mk (Glue ξ) ((k : ℤ), false) := by
      rw [planeVtxOf_of_endId ξ 0 hk2, zero_add]
    have hd : planeVtxOf ξ 0 d = Quot.mk (Glue ξ) ((k : ℤ), true) := by
      rw [planeVtxOf_of_endId ξ 0 hk3, zero_add]
    rw [hc] at ih2
    have hkn : (n : ℤ) ≤ (k : ℤ) := by
      by_contra hlt
      push Not at hlt
      have heq := hat_reach_no_past hO hV hA h hlt rfl ih2
      have hkn' : k < n := by exact_mod_cast hlt
      refine hmin k hkn' ?_
      have := (quot_eq_iff_endId ξ 0 k n false false).1 (by rw [zero_add, zero_add]; exact heq)
      exact this
    have hkh : (k : ℤ) ∈ hatEdges ξ (n : ℤ) := by
      have hO' := lemma42_edges hO hV hA (n : ℤ) h (t := (k : ℤ))
      exact hO'.2 ⟨hkn, hatReach_pStep ih2⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [pathEdgeIds, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact ih1 i hi
      · exact ⟨k, hk1, hkh⟩
    · rw [hd]
      exact ih2.tail ⟨(k : ℤ), hkh, rfl, rfl⟩

/-- **BG25 Lemma 5.2 (containment).**  Almost surely, for every `k ∈ ℤ`, if `τ_k = n` and `x_k = v`, every arrow
of every directed path of the quiver `HalfPlane (shiftSeq ξ 0)` from `v` is an edge `λ_j` of `M̂_{τ_k,∞}`
(`n ≤ j`, `j ∈ hatEdges ξ n`), and the endpoint `b` of the path is, as a plane vertex, reachable from
`λ_n^-` inside `M̂_{τ_k,∞}`. -/
theorem contain_paths (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n v : ℕ), tauK (shiftSeq ξ 0) k = some n → xk (shiftSeq ξ 0) k = some v →
      ∀ (b : HalfPlane (shiftSeq ξ 0)) (p : Quiver.Path (hpOf (shiftSeq ξ 0) v) b),
        (∀ i ∈ pathEdgeIds p, ∃ j : ℕ, i = lamId (shiftSeq ξ 0) j ∧ n ≤ j ∧
          (j : ℤ) ∈ hatEdges ξ (n : ℤ)) ∧
        ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false)) (planeVtxOf ξ 0 b) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W]
    with ξ hO hV hP h213 k n v hn hv b p
  have hA := pAcyclic_of_paths ξ hP.2.2
  obtain ⟨v', hv', hnv, hmin⟩ := tauK_spec hn
  have hvv : v = v' := Option.some.inj (hv.symm.trans hv')
  subst hvv
  have hstart : planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)) =
      Quot.mk (Glue ξ) ((n : ℤ), false) := by
    rw [planeVtxOf_endId, zero_add]
  have hv0 : hpOf (shiftSeq ξ 0) v = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false) := by
    rw [hnv]
  have hmin' : ∀ s : ℕ, s < n → endId (shiftSeq ξ 0) s false ≠ endId (shiftSeq ξ 0) n false :=
    fun s hs => by rw [hnv]; exact hmin s hs
  have hr : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
      (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v)) := by
    rw [hv0, hstart]
    exact ReflTransGen.refl
  obtain ⟨hall, hreach⟩ := path_in_hatEdges hO hV hA (h213 n) hmin' p hr
  refine ⟨fun i hi => ?_, hreach⟩
  obtain ⟨j, hj1, hj2⟩ := hall i hi
  refine ⟨j, hj1, ?_, hj2⟩
  exact_mod_cast (lemma42_edges hO hV hA (n : ℤ) (h213 n) (t := (j : ℤ))).1 hj2 |>.1

/-- Arrow form of the containment: an arrow `e` leaving a vertex reachable from `x_k` in
`HalfPlane (shiftSeq ξ 0)` is an edge of `M̂_{τ_k,∞}`. -/
theorem contain_arrows (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n v : ℕ), tauK (shiftSeq ξ 0) k = some n → xk (shiftSeq ξ 0) k = some v →
      ∀ (c d : HalfPlane (shiftSeq ξ 0)), Nonempty (Quiver.Path (hpOf (shiftSeq ξ 0) v) c) →
        ∀ e : c ⟶ d, ∃ j : ℕ, e.1 = lamId (shiftSeq ξ 0) j ∧ n ≤ j ∧ (j : ℤ) ∈ hatEdges ξ (n : ℤ) := by
  filter_upwards [contain_paths W] with ξ h k n v hn hv c d ⟨p⟩ e
  have := (h k n v hn hv d (p.cons e)).1 e.1 (by simp [pathEdgeIds])
  exact this

/-- **B1 closure.**  For every `k ∈ ℤ`, `τ_k` is, almost surely, an a.s. finite coordinate stopping time of the
walk `shiftSeq ξ 0`. -/
theorem exists_stopping_tauK (W : Weights) (k : ℤ) :
    ∃ τ : (ℕ → Step) → ℕ∞, Infrastructure.Walk.IsCoordStoppingTime τ ∧ (∀ᵐ ζ ∂W.lawN, τ ζ ≠ ⊤) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) k = some n ↔ τ (shiftSeq ξ 0) = n := by
  refine ⟨tauStop k, isCoordStoppingTime_tauStop k, ae_tauStop_ne_top W k, ?_⟩
  filter_upwards [ae_optE_tauK W] with ξ h n
  have := h k
  constructor
  · intro hn; rw [← this, hn]; rfl
  · intro hn
    rw [← this] at hn
    cases ht : tauK (shiftSeq ξ 0) k with
    | none => rw [ht] at hn; simp [optE] at hn
    | some m => rw [ht] at hn; simp [optE] at hn; rw [hn]

end BipolarBusemann.Internal.Section4

end
