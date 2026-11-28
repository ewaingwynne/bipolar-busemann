module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainRing
public import BipolarBusemann.Internal.Section4.Lemma42Edge

/-!
# Directed paths from `λ_n^-` do not use edges of `M_{-∞,n-1}` (packet B6a, plane level)

The geometric core of BG25 Lemma 5.2.  Let `P = pathTimes ξ n = β_n^L ∪ {λ_n} ∪ β_n^R` be the bi-infinite
simple path separating the past faces (right of `P`, `j ≤ n`) from the future faces (left of `P`, `j > n`).

`hat_no_past_out`: if `w` is reachable from `λ_n^-` and is a vertex of `M̂_{n,∞}` (an endpoint of an edge of
`M_{n,∞}`), then no edge `λ_s` with `s < n` leaves `w`, unless `w = λ_n^-`.

1. `exists_ring_dart`: a vertex with a past edge and a future edge lies on `P` (`ring_const`).
2. A vertex of `β_n^L` reachable from `λ_n^-` is `λ_n^-` (Lemma 4.2).
3. A vertex of `{λ_n} ∪ β_n^R` has its rightmost outgoing edge on `P`; going around the vertex from an
   incoming dart (`ring_exists_R`) every outgoing dart other than the rightmost one has its right face
   on the left of `P`, so a past outgoing edge cannot exist (`past_out_rightmost`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

section
variable {ξ : ℤ → Step} {n : ℤ}

theorem ring_faces_disjoint (h : Sub213 ξ n) {f : ℤ}
    (hF : f ∈ RightFacesPlane ξ (pathTimes ξ n)) (hG : f ∈ LeftFacesPlane ξ (pathTimes ξ n)) :
    False := by
  rw [h.2.1] at hF
  rw [h.1] at hG
  have h1 := hF.1
  have h2 := hG.1
  omega

theorem rightFace_seed {P : Set ℤ} {t : ℤ} (ht : t ∈ P) {g : ℤ} (hg : faceRightOf ξ t = some g) :
    g ∈ RightFacesPlane ξ P := ⟨t, ht, g, hg, ReflTransGen.refl⟩

theorem offRing_past (hV : VertexExh ξ) (h : Sub213 ξ n) {s : ℤ} (hs : s < n)
    (hsP : s ∉ pathTimes ξ n) :
    ∃ f g, faceLeftOf ξ s = some f ∧ faceRightOf ξ s = some g ∧
      f ∈ RightFacesPlane ξ (pathTimes ξ n) ∧ g ∈ RightFacesPlane ξ (pathTimes ξ n) := by
  have hmem : s ∈ {t : ℤ | t ≤ n} := le_of_lt hs
  rw [h.2.2.2.1] at hmem
  obtain ⟨f, hf⟩ := faceLeftOf_exists hV s
  obtain ⟨g, hg⟩ := faceRightOf_exists hV s
  have hcl := rightFaces_closed ξ (pathTimes ξ n) s hsP f g hf hg
  rcases hmem with (hn | ⟨k, hk⟩) | ⟨-, j, hj, hl | hr⟩
  · exact absurd (Or.inl hn) hsP
  · exact absurd (Or.inr (Or.inl ⟨k, hk⟩)) hsP
  · rw [hf] at hl
    obtain rfl := Option.some.inj hl
    exact ⟨f, g, hf, hg, hj, hcl.mp hj⟩
  · rw [hg] at hr
    obtain rfl := Option.some.inj hr
    exact ⟨f, g, hf, hg, hcl.mpr hj, hj⟩

theorem offRing_future (hV : VertexExh ξ) (h : Sub213 ξ n) {t : ℤ} (ht : n ≤ t)
    (htP : t ∉ pathTimes ξ n) :
    ∃ f g, faceLeftOf ξ t = some f ∧ faceRightOf ξ t = some g ∧
      f ∈ LeftFacesPlane ξ (pathTimes ξ n) ∧ g ∈ LeftFacesPlane ξ (pathTimes ξ n) := by
  have hmem : t ∈ {t : ℤ | n ≤ t} := ht
  rw [h.2.2.1] at hmem
  obtain ⟨f, hf⟩ := faceLeftOf_exists hV t
  obtain ⟨g, hg⟩ := faceRightOf_exists hV t
  have hcl := leftFaces_closed ξ (pathTimes ξ n) t htP f g hf hg
  rcases hmem with (hn | ⟨k, hk⟩) | ⟨-, j, hj, hl | hr⟩
  · exact absurd (Or.inl hn) htP
  · exact absurd (Or.inr (Or.inr ⟨k, hk⟩)) htP
  · rw [hf] at hl
    obtain rfl := Option.some.inj hl
    exact ⟨f, g, hf, hg, hj, hcl.mp hj⟩
  · rw [hg] at hr
    obtain rfl := Option.some.inj hr
    exact ⟨f, g, hf, hg, hcl.mpr hj, hj⟩

/-- A vertex with a past edge as its tail and a future edge at it lies on the ring `P`. -/
theorem exists_ring_dart (hV : VertexExh ξ) (h : Sub213 ξ n) {s t' : ℤ} {σ' : Bool} {w : Vtx ξ}
    (hs : s < n) (hsw : (Quot.mk (Glue ξ) (s, false) : Vtx ξ) = w) (ht' : n ≤ t')
    (htw : (Quot.mk (Glue ξ) (t', σ') : Vtx ξ) = w) :
    ∃ r ∈ pathTimes ξ n, ∃ b : Bool, (Quot.mk (Glue ξ) (r, b) : Vtx ξ) = w := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (s, false) → d.1 ∉ pathTimes ξ n :=
    fun d hd hdP => hcon d.1 hdP d.2 (by rw [hsw] at hd; exact hd)
  have hsP : s ∉ pathTimes ξ n := hno (s, false) rfl
  have ht'P : t' ∉ pathTimes ξ n := hno (t', σ') (htw.trans hsw.symm)
  obtain ⟨f0, g0, hf0, hg0, hf0F, hg0F⟩ := offRing_past hV h hs hsP
  obtain ⟨f1, g1, hf1, hg1, hf1G, hg1G⟩ := offRing_future hV h ht' ht'P
  have hseed : ∃ f, dartRightFace ξ (s, false) = some f ∧ f ∈ RightFacesPlane ξ (pathTimes ξ n) :=
    ⟨g0, hg0, hg0F⟩
  have key := (ring_const hV (rightFaces_closed ξ (pathTimes ξ n)) hno (z := (s, false)) rfl hseed
    (t', σ') (htw.trans hsw.symm))
  obtain ⟨⟨fr, hfr, hfrF⟩, ⟨fl, hfl, hflF⟩⟩ := key
  cases σ'
  · have : dartLeftFace ξ (t', false) = some f1 := hf1
    rw [this] at hfl
    obtain rfl := Option.some.inj hfl
    exact ring_faces_disjoint h hflF hf1G
  · have : dartLeftFace ξ (t', true) = some g1 := hg1
    rw [this] at hfl
    obtain rfl := Option.some.inj hfl
    exact ring_faces_disjoint h hflF hg1G

/-- Around a vertex whose rightmost outgoing edge `c` lies on `P`, an outgoing edge `s ∉ P` whose right
face is in `F` (disjoint from the closed set `G` of the faces left of `P`) cannot exist. -/
theorem past_out_rightmost (hO : OscZ ξ) (hV : VertexExh ξ) {P F G : Set ℤ} (hGc : FClosed ξ P G)
    (hFG : ∀ f, f ∈ F → f ∈ G → False) (hseed : ∀ t ∈ P, ∀ f, faceLeftOf ξ t = some f → f ∈ G)
    {j : ℤ} {σ : Bool} {c : ℤ} (hc : rightOutPlane ξ j σ = some c) (hcP : c ∈ P) {j' : ℤ}
    (hin : (Quot.mk (Glue ξ) (j', true) : Vtx ξ) = Quot.mk (Glue ξ) (j, σ)) {s : ℤ}
    (hs : (Quot.mk (Glue ξ) (s, false) : Vtx ξ) = Quot.mk (Glue ξ) (j, σ)) (hsP : s ∉ P) {g : ℤ}
    (hg : faceRightOf ξ s = some g) (hgF : g ∈ F) : False := by
  obtain ⟨N, hN1, hN2, -, hN5⟩ := ring_exists_R hO hV j σ
  have key : ∀ d : ℤ × Bool, ReflTransGen N (j', true) d →
      d.2 = true ∨ (d.2 = false ∧ (d.1 = c ∨ ∃ f, dartRightFace ξ d = some f ∧ f ∈ G)) := by
    intro d hd
    induction hd with
    | refl => exact Or.inl rfl
    | tail hb hbd ih =>
      rename_i b d'
      obtain ⟨-, -, f, hf1, hf2⟩ := hN1 b d' hbd
      rcases ih with h2 | ⟨h2, h3⟩
      · by_cases hd2 : d'.2 = true
        · exact Or.inl hd2
        · refine Or.inr ⟨by simpa using hd2, Or.inl ?_⟩
          have := hN5 b d' hbd h2 (by simpa using hd2)
          rw [hc] at this
          exact (Option.some.inj this).symm
      · have hfG : f ∈ G := by
          obtain ⟨t, bb⟩ := b
          simp only at h2
          subst h2
          have hf1' : faceLeftOf ξ t = some f := hf1
          rcases h3 with h3 | ⟨f0, hf0, hf0G⟩
          · subst h3
            exact hseed _ hcP f hf1'
          · by_cases htP : t ∈ P
            · exact hseed t htP f hf1'
            · have hf0' : faceRightOf ξ t = some f0 := hf0
              exact (hGc t htP f f0 hf1' hf0').mpr hf0G
        by_cases hd2 : d'.2 = true
        · exact Or.inl hd2
        · exact Or.inr ⟨by simpa using hd2, Or.inr ⟨f, hf2, hfG⟩⟩
  rcases key (s, false) (hN2 _ _ hin hs) with h | ⟨-, h | ⟨f, hf, hfG⟩⟩
  · exact absurd h (by simp)
  · exact hsP (by have h' : s = c := h; rw [h']; exact hcP)
  · have : dartRightFace ξ (s, false) = some g := hg
    rw [this] at hf
    obtain rfl := Option.some.inj hf
    exact hFG _ hgF hfG

/-- A vertex of `β_n^L` reachable from `λ_n^-` is `λ_n^-`. -/
theorem inVL_eq (hA : PAcyclic ξ) {w : Vtx ξ}
    (hreach : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w) (hv : inVL ξ n w) :
    w = Quot.mk (Glue ξ) (n, false) := by
  obtain ⟨i, hi⟩ := not_inVL_of_reach hA hreach hv
  obtain ⟨j, hj⟩ := hv
  obtain ⟨rfl, rfl⟩ := bVtx_lVtx_eq hA hi hj
  have h0 : bVtx ξ n 0 = some (Quot.mk (Glue ξ) (n, false)) := rfl
  exact (Option.some.inj (hi.symm.trans h0))

theorem inVL_of_betaL {k : ℕ+} {r : ℤ} (hk : betaL ξ n k = some r) (b : Bool) :
    inVL ξ n (Quot.mk (Glue ξ) (r, b)) := by
  obtain ⟨m, rfl⟩ := exists_succPNat k
  cases b
  · exact ⟨m + 1, lVtx_of hk⟩
  · exact ⟨m, lVtx_head hk⟩

/-- **Directed paths from `λ_n^-` do not leave through a past edge.**  A vertex `w ≠ λ_n^-` that is reachable
from `λ_n^-` and is an endpoint of an edge `λ_{t'}`, `t' ≥ n`, is not the tail of any edge `λ_s`, `s < n`. -/
theorem hat_no_past_out (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (h : Sub213 ξ n)
    {s t' : ℤ} {σ' : Bool} {w : Vtx ξ} (hs : s < n)
    (hsw : (Quot.mk (Glue ξ) (s, false) : Vtx ξ) = w) (ht' : n ≤ t')
    (htw : (Quot.mk (Glue ξ) (t', σ') : Vtx ξ) = w)
    (hreach : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w) :
    w = Quot.mk (Glue ξ) (n, false) := by
  by_contra hne
  have hVL : ¬ inVL ξ n w := fun hv => hne (inVL_eq hA hreach hv)
  have hsP : s ∉ pathTimes ξ n := by
    intro hsP
    rcases hsP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
    · omega
    · exact hVL (hsw ▸ inVL_of_betaL hk false)
    · have := h.2.2.2.2.2 k s hk
      omega
  obtain ⟨r, hrP, b, hrb⟩ := exists_ring_dart hV h hs hsw ht' htw
  -- the rightmost outgoing edge at `w` lies on the ring, and `w` has an incoming ring dart
  have hRv : ∃ (j : ℤ) (σ : Bool) (c j' : ℤ), rightOutPlane ξ j σ = some c ∧ c ∈ pathTimes ξ n ∧
      (Quot.mk (Glue ξ) (j', true) : Vtx ξ) = w ∧ (Quot.mk (Glue ξ) (j, σ) : Vtx ξ) = w := by
    rcases hrP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
    · cases b
      · exact absurd hrb.symm hne
      · obtain ⟨c, hc⟩ := rightOutPlane_isSome hO hV r true
        exact ⟨r, true, c, r, hc, Or.inr (Or.inr ⟨Nat.succPNat 0, by rw [betaR_zero]; exact hc⟩),
          hrb, hrb⟩
    · exact absurd (hrb ▸ inVL_of_betaL hk b) hVL
    · obtain ⟨m, rfl⟩ := exists_succPNat k
      cases b
      · cases m with
        | zero =>
          rw [betaR_zero] at hk
          exact ⟨n, true, r, n, hk, Or.inr (Or.inr ⟨Nat.succPNat 0, by rw [betaR_zero]; exact hk⟩),
            (rightOutPlane_vtx hk).symm.trans hrb, (rightOutPlane_vtx hk).symm.trans hrb⟩
        | succ m' =>
          rw [betaR_succ'] at hk
          obtain ⟨t0, ht0, hk'⟩ := Option.bind_eq_some_iff.mp hk
          have hv := (rightOutPlane_vtx hk').symm.trans hrb
          exact ⟨t0, true, r, t0, hk',
            Or.inr (Or.inr ⟨Nat.succPNat (m' + 1), by rw [betaR_succ', ht0]; exact hk'⟩), hv, hv⟩
      · obtain ⟨c, hc⟩ := rightOutPlane_isSome hO hV r true
        refine ⟨r, true, c, r, hc, Or.inr (Or.inr ⟨Nat.succPNat (m + 1), ?_⟩), hrb, hrb⟩
        rw [betaR_succ', hk]; exact hc
  obtain ⟨j, σ, c, j', hc, hcP, hin, hjw⟩ := hRv
  obtain ⟨f, g, -, hg, -, hgF⟩ := offRing_past hV h hs hsP
  exact past_out_rightmost hO hV (leftFaces_closed ξ (pathTimes ξ n))
    (fun f hF hG => ring_faces_disjoint h hF hG) (fun t ht f hf => leftFace_seed ht hf) hc hcP
    (hin.trans hjw.symm) (hsw.trans hjw.symm) hsP hg hgF

end

end BipolarBusemann

end
