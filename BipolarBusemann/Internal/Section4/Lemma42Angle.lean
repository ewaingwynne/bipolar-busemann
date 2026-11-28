module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanMain

/-!
# Lemma 4.2, first claim: the angle lemma at the vertices of `β_n^L` (packet B2b)

At a vertex `y = jVtx ξ n m₀`, `m₀ < 0`, of `β_n^L` other than `λ_n^-`, the only edges of
`pathTimes ξ n` are those of `β_n^L` (`pathTimes_at_left`: the others would close a directed cycle).
Hence every other edge of `M_{n,∞}` at `y` lies in the angle on the left of `β_n^L ∪ β_n`, with both
faces in `LeftFacesPlane` (`angle_left`).  Consequently no edge of `M̂_{n,∞}` touches `β_n^L` except at
`λ_n^-` (`hatEdges_not_at_left`).
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

section
variable {ξ : ℤ → Step}

theorem betaR_tail_reach (hO : OscZ ξ) (hV : VertexExh ξ) (n : ℤ) :
    ∀ (k : ℕ) (e : ℤ), betaR ξ n (Nat.succPNat k) = some e →
      ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, true)) (Quot.mk (Glue ξ) (e, false)) := by
  intro k
  induction k with
  | zero =>
    intro e he
    rw [betaR_zero] at he
    rw [rightOutPlane_vtx he]
    exact ReflTransGen.refl
  | succ k ih =>
    intro e he
    rw [betaR_succ'] at he
    obtain ⟨t, ht, he'⟩ := Option.bind_eq_some_iff.mp he
    have h1 := ih t ht
    rw [rightOutPlane_vtx he']
    exact h1.tail ⟨t, rfl, rfl⟩

theorem jVtx_path (hO : OscZ ξ) (hV : VertexExh ξ) (n : ℤ) :
    ∀ (d : ℕ) (m0 : ℤ), -m0 = d → ReflTransGen (PStep ξ) (jVtx ξ n m0) (jVtx ξ n 0) := by
  intro d
  induction d with
  | zero =>
    intro m0 h
    have : m0 = 0 := by omega
    subst this
    exact ReflTransGen.refl
  | succ d ih =>
    intro m0 h
    have h1 := ih (m0 + 1) (by omega)
    exact ReflTransGen.head ⟨jEdge ξ n m0, jEdge_tail hO hV n m0, jEdge_head hO hV n m0⟩ h1

theorem jVtx_zero (n : ℤ) : jVtx ξ n 0 = Quot.mk (Glue ξ) (n, false) := by
  simp [jVtx, bVtx]; rfl

/-- At a vertex `jVtx m₀`, `m₀ < 0`, of `β_n^L`, every edge of `pathTimes ξ n` is an edge of
`β_n^L ∪ β_n` (in fact of `β_n^L`). -/
theorem pathTimes_at_left (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ) {m0 : ℤ}
    (hm : m0 < 0) {e : ℤ} (he : e ∈ pathTimes ξ n) {b : Bool}
    (hat : Quot.mk (Glue ξ) (e, b) = jVtx ξ n m0) :
    e ∈ betaLSet ξ n ∪ betaVSet ξ n := by
  have hy : ReflTransGen (PStep ξ) (jVtx ξ n m0) (Quot.mk (Glue ξ) (n, false)) := by
    rw [← jVtx_zero n]; exact jVtx_path hO hV n (-m0).toNat m0 (by omega)
  have hn : PStep ξ (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (n, true)) := ⟨n, rfl, rfl⟩
  -- a directed cycle through `y` and `λ_n^+` if `y` is reachable from `λ_n^+`
  have cyc : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, true)) (jVtx ξ n m0) → False := by
    intro h
    exact hA _ (TransGen.tail' (h.trans hy) hn)
  rcases he with he | ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    rw [he] at hat
    cases b
    · have : jVtx ξ n m0 = jVtx ξ n 0 := by rw [← hat, jVtx_zero]
      have := jVtx_inj hO hV n hA this
      omega
    · exact cyc (by rw [← hat]; exact ReflTransGen.refl)
  · exact Or.inl ⟨k, hk⟩
  · exfalso
    obtain ⟨j, rfl⟩ := exists_succPNat k
    have h1 := betaR_tail_reach hO hV n j e hk
    cases b
    · exact cyc (by rw [← hat]; exact h1)
    · exact cyc (by rw [← hat]; exact h1.tail ⟨e, rfl, rfl⟩)

theorem rtg_last_blocker {α : Type*} (N : α → α → Prop) (w z d : α) (hd1 : d ≠ w) (hd2 : d ≠ z)
    (h : ReflTransGen N w d) :
    ∃ s, (s = w ∨ s = z) ∧ ReflTransGen (fun a b => N a b ∧ b ≠ w ∧ b ≠ z) s d := by
  have key : ∀ c, ReflTransGen N w c → (c = w ∨ c = z) ∨ ∃ s, (s = w ∨ s = z) ∧
      ReflTransGen (fun a b => N a b ∧ b ≠ w ∧ b ≠ z) s c := by
    intro c hc
    induction hc with
    | refl => exact Or.inl (Or.inl rfl)
    | @tail b c _ hbc ih =>
      by_cases hc' : c = w ∨ c = z
      · exact Or.inl hc'
      · right
        push Not at hc'
        rcases ih with hb | ⟨s, hs, hch⟩
        · exact ⟨b, hb, ReflTransGen.single ⟨hbc, hc'.1, hc'.2⟩⟩
        · exact ⟨s, hs, hch.tail ⟨hbc, hc'.1, hc'.2⟩⟩
  rcases key d h with h1 | h1
  · rcases h1 with h1 | h1
    · exact absurd h1 hd1
    · exact absurd h1 hd2
  · exact h1

/-- A face adjacency step across an edge off `P`, read at a dart. -/
theorem adj_of_dart {ξ : ℤ → Step} {P : Set ℤ} {d : ℤ × Bool} (hd : d.1 ∉ P) {f g : ℤ}
    (hf : dartLeftFace ξ d = some f) (hg : dartRightFace ξ d = some g) :
    FaceAdjPlane ξ P f g ∨ FaceAdjPlane ξ P g f := by
  obtain ⟨t, b⟩ := d
  cases b
  · exact Or.inl ⟨t, hd, hf, hg⟩
  · exact Or.inr ⟨t, hd, hg, hf⟩

variable (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ)

include hO hV hA in
/-- **Angle lemma.** An edge `t ≥ n` off `β_n^L ∪ β_n` at a vertex of `β_n^L` other than `λ_n^-` has both
faces on the left of `β_n^L ∪ β_n`. -/
theorem angle_left {m0 : ℤ} (hm : m0 < 0) {t : ℤ} (hnt : n ≤ t) {b : Bool}
    (hat : Quot.mk (Glue ξ) (t, b) = jVtx ξ n m0)
    (htP : t ∉ betaLSet ξ n ∪ betaVSet ξ n) {f : ℤ}
    (hf : faceLeftOf ξ t = some f ∨ faceRightOf ξ t = some f) :
    f ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, m0 = m + 1 := ⟨m0 - 1, by ring⟩
  set P := betaLSet ξ n ∪ betaVSet ξ n with hP
  set a := jEdge ξ n m with ha
  set o := jEdge ξ n (m + 1) with ho
  have haP : a ∈ P := (mem_jEdge_range hO hV n).mpr ⟨_, rfl⟩
  have hoP : o ∈ P := (mem_jEdge_range hO hV n).mpr ⟨_, rfl⟩
  have hy : Quot.mk (Glue ξ) (a, true) = jVtx ξ n (m + 1) := jEdge_head hO hV n m
  obtain ⟨N, hN1, hN2, -, -⟩ := ring_exists hV a true
  set w : ℤ × Bool := (o, false) with hw
  set z : ℤ × Bool := (a, true) with hz
  have hxw : Quot.mk (Glue ξ) w = Quot.mk (Glue ξ) z := by
    rw [hw, hz]; show Quot.mk (Glue ξ) (o, false) = _
    rw [jEdge_tail hO hV n]; exact hy.symm
  have hxd : Quot.mk (Glue ξ) (t, b) = Quot.mk (Glue ξ) z := hat.trans hy.symm
  have hoff : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) z → d ≠ w → d ≠ z → d.1 ∉ P := by
    intro d hd hdw hdz hmem
    obtain ⟨m', hm'⟩ := (mem_jEdge_range hO hV n).mp hmem
    obtain ⟨t', β⟩ := d
    simp only at hm'
    subst hm'
    have hx : Quot.mk (Glue ξ) z = jVtx ξ n (m + 1) := hy
    cases β
    · rw [jEdge_tail hO hV n] at hd
      have := jVtx_inj hO hV n hA (hd.trans hx)
      subst this
      exact hdw rfl
    · rw [jEdge_head hO hV n] at hd
      have := jVtx_inj hO hV n hA (hd.trans hx)
      have : m' = m := by omega
      subst this
      exact hdz rfl
  have hnoPn : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) z → d ≠ w → d ≠ z →
      d.1 ∉ pathTimes ξ n := by
    intro d hd hdw hdz hmem
    refine hoff d hd hdw hdz (pathTimes_at_left hO hV hA n (m0 := m + 1) hm hmem (b := d.2) ?_)
    rw [← hy]; exact hd
  -- side function `n < ·` is constant across the darts other than `w`, `z`
  have hSig : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) z → d ≠ w → d ≠ z →
      ∀ f' g', dartLeftFace ξ d = some f' → dartRightFace ξ d = some g' → (n < f' ↔ n < g') := by
    intro d hd hdw hdz f' g' h1 h2
    have hnp := hnoPn d hd hdw hdz
    obtain ⟨t', β⟩ := d
    cases β
    · have := side_preservation hO n t' f' g' h1 h2 hnp
      omega
    · have := side_preservation hO n t' g' f' h2 h1 hnp
      omega
  have htw : (t, b) ≠ w := fun h => htP (by have := congrArg Prod.fst h; simp only at this; rw [this]; exact hoP)
  have htz : (t, b) ≠ z := fun h => htP (by have := congrArg Prod.fst h; simp only at this; rw [this]; exact haP)
  have hch := hN2 w (t, b) hxw hxd
  obtain ⟨s, hs, hchain⟩ := rtg_last_blocker N w z (t, b) (Ne.symm htw |>.symm) htz hch
  -- faces of `t`: both with `n < ·`
  obtain ⟨jl, hjl⟩ := faceLeftOf_exists hV t
  obtain ⟨jr, hjr⟩ := faceRightOf_exists hV t
  have htnp : t ∉ pathTimes ξ n := hnoPn (t, b) hxd htw htz
  have hjlt : n < jl := by have := (time_dictionary hjl hjr).2.1; omega
  have hjrt : n < jr := by
    have := side_preservation hO n t jl jr hjl hjr htnp
    omega
  have hexL : ∀ d : ℤ × Bool, ∃ g, dartLeftFace ξ d = some g := by
    rintro ⟨t', β⟩
    cases β
    · exact faceLeftOf_exists hV t'
    · exact faceRightOf_exists hV t'
  have hexR : ∀ d : ℤ × Bool, ∃ g, dartRightFace ξ d = some g := by
    rintro ⟨t', β⟩
    cases β
    · exact faceRightOf_exists hV t'
    · exact faceLeftOf_exists hV t'
  have hrFd : ∀ g, dartRightFace ξ (t, b) = some g → n < g := by
    intro g hg
    cases b
    · have : g = jr := by rw [show dartRightFace ξ (t, false) = faceRightOf ξ t from rfl, hjr] at hg; exact (Option.some.inj hg).symm
      omega
    · have : g = jl := by rw [show dartRightFace ξ (t, true) = faceLeftOf ξ t from rfl, hjl] at hg; exact (Option.some.inj hg).symm
      omega
  -- `s = w`
  have hsw : s = w := by
    rcases hs with hs | hs
    · exact hs
    · exfalso
      subst hs
      obtain ⟨ja, hja⟩ := faceRightOf_exists hV a
      obtain ⟨jal, hjal⟩ := faceLeftOf_exists hV a
      have haPn : a ∈ pathTimes ξ n := by
        obtain ⟨hm1⟩ : Nonempty (m < 0) := ⟨by omega⟩
        exact Or.inr (Or.inl ⟨_, jEdge_neg hO n hm1⟩)
      have hja_le : ja ≤ n := ((straddle_iff hO n a jal ja hjal hja).mpr haPn).1
      have hlF : dartLeftFace ξ z = some ja := hja
      have claim : ∀ c, ReflTransGen (fun a b => N a b ∧ b ≠ w ∧ b ≠ z) z c →
          c = z ∨ (c ≠ w ∧ c ≠ z ∧ ∀ g, dartRightFace ξ c = some g → (n < g ↔ n < ja)) := by
        intro c hc
        induction hc with
        | refl => exact Or.inl rfl
        | @tail b' c' _ hstep ih =>
          obtain ⟨hNb, hcw, hcz⟩ := hstep
          obtain ⟨hbv, hcv, f1, hl, hr⟩ := hN1 b' c' hNb
          refine Or.inr ⟨hcw, hcz, fun g hg => ?_⟩
          rw [hr] at hg
          have hg' : f1 = g := Option.some.inj hg
          subst hg'
          rcases ih with rfl | ⟨hbw, hbz, ih⟩
          · rw [hlF] at hl
            rw [Option.some.inj hl]
          · obtain ⟨g2, hg2⟩ := hexR b'
            rw [← ih g2 hg2]
            exact (hSig b' hbv hbw hbz f1 g2 hl hg2)
      rcases claim _ hchain with h | ⟨-, -, h⟩
      · exact htz h
      · obtain ⟨g, hg⟩ := hexR (t, b)
        have := (h g hg).mp (hrFd g hg)
        omega
  subst hsw
  -- the chain from `w`
  obtain ⟨jo, hjo⟩ := faceLeftOf_exists hV o
  have hlF : dartLeftFace ξ w = some jo := hjo
  have claim : ∀ c, ReflTransGen (fun a b => N a b ∧ b ≠ w ∧ b ≠ z) w c →
      c = w ∨ (c ≠ w ∧ c ≠ z ∧ ∀ g, dartRightFace ξ c = some g →
        ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) jo g) := by
    intro c hc
    induction hc with
    | refl => exact Or.inl rfl
    | @tail b' c' _ hstep ih =>
      obtain ⟨hNb, hcw, hcz⟩ := hstep
      obtain ⟨hbv, hcv, f1, hl, hr⟩ := hN1 b' c' hNb
      refine Or.inr ⟨hcw, hcz, fun g hg => ?_⟩
      rw [hr] at hg
      have hg' : f1 = g := Option.some.inj hg
      subst hg'
      rcases ih with rfl | ⟨hbw, hbz, ih⟩
      · rw [hlF] at hl
        rw [← Option.some.inj hl]
      · obtain ⟨g2, hg2⟩ := hexR b'
        have h1 := ih g2 hg2
        exact h1.tail (by rcases adj_of_dart (hoff b' hbv hbw hbz) hl hg2 with h | h
                          · exact Or.inr h
                          · exact Or.inl h)
  rcases claim _ hchain with h | ⟨-, -, h⟩
  · exact absurd h htw
  · obtain ⟨gr, hgr⟩ := hexR (t, b)
    obtain ⟨gl, hgl⟩ := hexL (t, b)
    have hr := h gr hgr
    have hl : ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) jo gl := by
      refine hr.tail ?_
      rcases adj_of_dart (d := (t, b)) htP hgl hgr with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
    have hmem : ∀ g, ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) jo g →
        g ∈ LeftFacesPlane ξ P := fun g hg => ⟨o, hoP, jo, hjo, hg⟩
    cases b
    · rcases hf with hf | hf
      · rw [show dartLeftFace ξ (t, false) = faceLeftOf ξ t from rfl, hf] at hgl
        rw [Option.some.inj hgl]; exact hmem _ hl
      · rw [show dartRightFace ξ (t, false) = faceRightOf ξ t from rfl, hf] at hgr
        rw [Option.some.inj hgr]; exact hmem _ hr
    · rcases hf with hf | hf
      · rw [show dartRightFace ξ (t, true) = faceLeftOf ξ t from rfl, hf] at hgr
        rw [Option.some.inj hgr]; exact hmem _ hr
      · rw [show dartLeftFace ξ (t, true) = faceRightOf ξ t from rfl, hf] at hgl
        rw [Option.some.inj hgl]; exact hmem _ hl

include hO hV hA in
/-- No edge of `M̂_{n,∞}` touches `β_n^L` except at `λ_n^-`. -/
theorem hatEdges_not_at_left (h213 : Sub213 ξ n) {m0 : ℤ} (hm : m0 < 0) {t : ℤ}
    (ht : t ∈ hatEdges ξ n) {b : Bool} (hat : Quot.mk (Glue ξ) (t, b) = jVtx ξ n m0) : False := by
  obtain ⟨hnt, h⟩ := ht
  by_cases hB : t ∈ betaVSet ξ n
  · obtain ⟨k, hk⟩ := hB
    obtain ⟨i, rfl⟩ := exists_succPNat k
    have h1 := jEdge_nonneg hV n (m := (i : ℤ)) (by omega)
    rw [Int.toNat_natCast] at h1
    rw [hk] at h1
    have hti : jEdge ξ n i = t := (Option.some.inj h1).symm
    rw [← hti] at hat
    cases b
    · rw [jEdge_tail hO hV n] at hat
      have := jVtx_inj hO hV n hA hat
      omega
    · rw [jEdge_head hO hV n] at hat
      have := jVtx_inj hO hV n hA hat
      omega
  · rcases h with h | ⟨j, hjR, hj⟩
    · exact hB h
    · have htP : t ∉ betaLSet ξ n ∪ betaVSet ξ n := by
        rintro (⟨k, hk⟩ | h')
        · have := h213.2.2.2.2.1 k t hk
          omega
        · exact hB h'
      have hjL := angle_left hO hV hA n hm hnt hat htP hj
      exact Set.disjoint_left.mp (jordan_disjoint hO hV hA n h213) hjL hjR

end

end BipolarBusemann

end
