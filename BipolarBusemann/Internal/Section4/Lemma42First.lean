module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma42Angle

/-!
# Lemma 4.2, first claim (packet B2b)

Every vertex of `M̂_{n,∞}` is reachable from `λ_n^-` inside `M̂_{n,∞}` (`lemma42_first`).  Proof by
strong induction on the time `m` of the edge `λ_m` with tail `x`: the leftmost incoming edge `a` at `x`
(the first edge of `β_m^L`) has time in `[n, m)` (`betaL_segment`; otherwise `x` lies on `β_n^L`, which is
excluded by the angle lemma) and has a face on the right of `β_n^L ∪ β_n` (`ring_const`: all faces around
`x` are on the right, since `x` is off the path and has one such face), hence belongs to `M̂_{n,∞}`.
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The vertices of `M̂_{n,∞}`: endpoints of its edges. -/
def hatVtx (ξ : ℤ → Step) (n : ℤ) (x : Vtx ξ) : Prop :=
  ∃ t ∈ hatEdges ξ n, Quot.mk (Glue ξ) (t, false) = x ∨ Quot.mk (Glue ξ) (t, true) = x

/-- One edge of `M̂_{n,∞}`. -/
def HatStep (ξ : ℤ → Step) (n : ℤ) (v w : Vtx ξ) : Prop :=
  ∃ t ∈ hatEdges ξ n, Quot.mk (Glue ξ) (t, false) = v ∧ Quot.mk (Glue ξ) (t, true) = w

section
variable {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ)

include hO hV hA in
/-- The vertices of `β_n` are reachable from `λ_n^-` inside `M̂_{n,∞}`. -/
theorem hatReach_bVtx (h213 : Sub213 ξ n) :
    ∀ (k : ℕ) (x : Vtx ξ), bVtx ξ n k = some x →
      ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    change some _ = some x at hx
    rw [← Option.some.inj hx]
    exact ReflTransGen.refl
  | succ k ih =>
    intro x hx
    obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat k)
    have e := bVtx_of ht
    rw [e] at hx
    have hx' := Option.some.inj hx
    have h0 := ih _ (bVtx_tail ξ n ht)
    rw [← hx']
    exact h0.tail ⟨t, ⟨betaV_ge hO hV hA h213 k t ht, Or.inl ⟨_, ht⟩⟩, rfl, rfl⟩

include hO hV hA in
/-- A vertex of `M̂_{n,∞}` on `β_n^L ∪ β_n` lies on `β_n`. -/
theorem hatVtx_not_jVtx (h213 : Sub213 ξ n) {x : Vtx ξ} (hx : hatVtx ξ n x) {j : ℤ}
    (hj : jVtx ξ n j = x) : ∃ k, bVtx ξ n k = some x := by
  by_cases hj0 : 0 ≤ j
  · refine ⟨j.toNat, ?_⟩
    obtain ⟨t, ht⟩ := betaV_exists hV n (Nat.succPNat j.toNat)
    have := bVtx_tail ξ n ht
    have e : (jEdge ξ n j) = t := by
      have h1 := jEdge_nonneg hV n hj0
      rw [ht] at h1
      exact (Option.some.inj h1).symm
    rw [← hj, jVtx, if_pos hj0]
    cases hb : bVtx ξ n j.toNat with
    | none => simp [hb] at this
    | some y => rfl
  · exfalso
    obtain ⟨t, ht, h⟩ := hx
    rcases h with h | h
    · exact hatEdges_not_at_left hO hV hA n h213 (not_le.mp hj0) ht (b := false) (by rw [h, hj])
    · exact hatEdges_not_at_left hO hV hA n h213 (not_le.mp hj0) ht (b := true) (by rw [h, hj])

include hO hV hA in
/-- Every vertex of `M̂_{n,∞}` is the tail of an edge `λ_m`, `m ≥ n`. -/
theorem hatVtx_tail (h213 : Sub213 ξ n) {x : Vtx ξ} (hx : hatVtx ξ n x) :
    ∃ m : ℤ, n ≤ m ∧ x = Quot.mk (Glue ξ) (m, false) := by
  obtain ⟨t, ht, h⟩ := hx
  rcases h with h | h
  · exact ⟨t, ht.1, h.symm⟩
  · obtain ⟨e, he⟩ := leftOutPlane_isSome hV t true
    have hv := leftOutPlane_vtx he
    rcases leftOut_ge hO hV h213 he (Or.inl ⟨t, ht.1, rfl⟩) with h1 | ⟨k, hk⟩
    · exact ⟨e, h1, by rw [← h, hv]⟩
    · exfalso
      have hlt := h213.2.2.2.2.1 k e hk
      obtain ⟨m', hm'⟩ := (mem_jEdge_range hO hV n).mp (Or.inl ⟨k, hk⟩)
      have hm0 : m' < 0 := by
        by_contra hge
        have h1 := jEdge_ge hO hV hA n h213 m'.toNat
        rw [Int.toNat_of_nonneg (not_lt.mp hge), hm'] at h1
        omega
      refine hatEdges_not_at_left hO hV hA n h213 hm0 ht (b := true) ?_
      rw [← hm'] at hv
      rw [← jEdge_tail hO hV n m']
      exact hv.symm

include hV in
theorem rightSeed {P F : Set ℤ} (hF : FClosed ξ P F) {d : ℤ × Bool} (hd : d.1 ∉ P) {j : ℤ}
    (hjF : j ∈ F) (hj : faceLeftOf ξ d.1 = some j ∨ faceRightOf ξ d.1 = some j) :
    ∃ f, dartRightFace ξ d = some f ∧ f ∈ F := by
  obtain ⟨t, b⟩ := d
  obtain ⟨fl, hfl⟩ := faceLeftOf_exists hV t
  obtain ⟨fr, hfr⟩ := faceRightOf_exists hV t
  have hiff := hF t hd fl fr hfl hfr
  cases b
  · refine ⟨fr, hfr, ?_⟩
    rcases hj with h | h
    · rw [hfl] at h; rw [← hiff]; rw [Option.some.inj h]; exact hjF
    · rw [hfr] at h; rw [Option.some.inj h]; exact hjF
  · refine ⟨fl, hfl, ?_⟩
    rcases hj with h | h
    · rw [hfl] at h; rw [Option.some.inj h]; exact hjF
    · rw [hfr] at h; rw [hiff]; rw [Option.some.inj h]; exact hjF

include hO hV hA in
/-- **Lemma 4.2, first claim**: every vertex of `M̂_{n,∞}` is reachable from `λ_n^-` inside `M̂_{n,∞}`. -/
theorem lemma42_first (h213 : Sub213 ξ n) {x : Vtx ξ} (hx : hatVtx ξ n x) :
    ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) x := by
  classical
  set P := betaLSet ξ n ∪ betaVSet ξ n with hP
  obtain ⟨m, hnm, rfl⟩ := hatVtx_tail hO hV hA n h213 hx
  suffices H : ∀ N : ℕ, ∀ m : ℤ, n ≤ m → (m - n).toNat = N →
      hatVtx ξ n (Quot.mk (Glue ξ) (m, false)) →
      ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (m, false)) from
    H _ m hnm rfl hx
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m hnm hN hx
    by_cases hb : ∃ k, bVtx ξ n k = some (Quot.mk (Glue ξ) (m, false))
    · obtain ⟨k, hk⟩ := hb
      exact hatReach_bVtx hO hV hA n h213 k _ hk
    · push Not at hb
      have hxP : ∀ j, jVtx ξ n j ≠ Quot.mk (Glue ξ) (m, false) :=
        fun j hj => hb _ (hatVtx_not_jVtx hO hV hA n h213 hx hj).choose_spec
      have hmn : n < m := by
        rcases eq_or_lt_of_le hnm with h | h
        · exfalso; subst h; exact hb 0 rfl
        · exact h
      have hav : (alphaE ξ m 0) ∈ ({alphaE ξ m 0} : Set ℤ) := rfl
      set a := alphaE ξ m 0 with ha
      have ha_spec : betaL ξ m (Nat.succPNat 0) = some a := alphaE_spec hO m 0
      have hax : Quot.mk (Glue ξ) (a, true) = Quot.mk (Glue ξ) (m, false) :=
        leftInPlane_vtx (show leftInPlane ξ m false = some a from ha_spec)
      have ham : a < m := betaL_lt hO m (Nat.succPNat 0) a ha_spec
      obtain ⟨kk, hiff, hseg⟩ := betaL_segment hO hV hmn.le
      have hna : n ≤ a := by
        rcases Nat.eq_zero_or_pos kk with h0 | h0
        · exfalso
          obtain ⟨j, t, h1, h2⟩ := (hiff (Nat.succPNat 0)).mpr (by simp [h0])
          rw [ha_spec] at h1
          have hta : a = t := Option.some.inj h1
          obtain ⟨m', hm'⟩ := (mem_jEdge_range hO hV n).mp (Or.inl ⟨j, h2⟩)
          have hlt := h213.2.2.2.2.1 j t h2
          have hm0 : m' < 0 := by
            by_contra hge
            have h1 := jEdge_ge hO hV hA n h213 m'.toNat
            rw [Int.toNat_of_nonneg (not_lt.mp hge), hm'] at h1
            omega
          apply hxP (m' + 1)
          rw [← jEdge_head hO hV n m', hm', ← hta]
          exact hax
        · obtain ⟨t, h1, h2, -⟩ := hseg (Nat.succPNat 0) (by show 1 ≤ kk; omega)
          rw [ha_spec] at h1
          rw [Option.some.inj h1]; exact h2
      have hno : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (m, false) → d.1 ∉ P := by
        intro d hd hdP
        obtain ⟨m', hm'⟩ := (mem_jEdge_range hO hV n).mp hdP
        obtain ⟨t, β⟩ := d
        simp only at hm'
        subst hm'
        cases β
        · exact hxP m' (by rw [← jEdge_tail hO hV n m']; exact hd)
        · exact hxP (m' + 1) (by rw [← jEdge_head hO hV n m']; exact hd)
      have hF := rightFaces_closed ξ P
      obtain ⟨t0, ht0, h0⟩ := hx
      have hseed : ∃ z0 : ℤ × Bool, Quot.mk (Glue ξ) z0 = Quot.mk (Glue ξ) (m, false) ∧
          ∃ f, dartRightFace ξ z0 = some f ∧ f ∈ RightFacesPlane ξ P := by
        have hz0 : ∃ β : Bool, Quot.mk (Glue ξ) (t0, β) = Quot.mk (Glue ξ) (m, false) := by
          rcases h0 with h0 | h0
          · exact ⟨false, h0⟩
          · exact ⟨true, h0⟩
        obtain ⟨β, hβ⟩ := hz0
        have ht0P : t0 ∉ P := hno (t0, β) hβ
        rcases ht0.2 with h | ⟨j, hjR, hj⟩
        · exact absurd (Or.inr h) ht0P
        · exact ⟨(t0, β), hβ, rightSeed hV hF ht0P hjR hj⟩
      obtain ⟨z0, hz0, hzF⟩ := hseed
      obtain ⟨⟨f, hfR, hfRF⟩, -⟩ := ring_const hV hF (j := m) (σ := false) hno hz0 hzF (a, true) hax
      have haH : a ∈ hatEdges ξ n := ⟨hna, Or.inr ⟨f, hfRF, Or.inl hfR⟩⟩
      have hya : hatVtx ξ n (Quot.mk (Glue ξ) (a, false)) := ⟨a, haH, Or.inl rfl⟩
      have := ih (a - n).toNat (by omega) a hna rfl hya
      exact this.tail ⟨a, haH, rfl, hax⟩

end

end BipolarBusemann

end
