module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaPn
public import BipolarBusemann.Internal.Section4.BetaRing
public import BipolarBusemann.Frozen.Anchors.lemma_2_13_submap
public import BipolarBusemann.Frozen.Infinite.LeftFacesPlane
public import BipolarBusemann.Frozen.Infinite.FaceAdjPlane

/-!
# `β_n` lies in `M_{n,∞}` (packet B2, S41.2)

Following the paper (`paper.txt:L2105-2118`), the leftmost outgoing edge at a vertex which is the head of
an edge of `M_{n,∞}` (or `λ_n^-`) is again an edge of `M_{n,∞}`, unless it lies on `β_n^L`; the latter is
excluded by acyclicity.  The planar content is the rotation system at a vertex (`ring_exists`): going
counterclockwise around the vertex, the face on the left of a dart is the face on the right of its
successor, so the side (left of `β_n^L ∪ {λ_n} ∪ β_n^R` or not) is transported around the vertex until it
reaches the leftmost outgoing dart.

`betaV_ge`: `n ≤ β_n(k)` for every `k`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The conclusion of `lemma_2_13_submap` (sealed) for one `n`. -/
def Sub213 (ξ : ℤ → Step) (n : ℤ) : Prop :=
  LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ Step.east} ∧
  RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ Step.east} ∧
  {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t) ∨
    ((¬ ∃ k : ℕ+, betaL ξ n k = some t) ∧ ∃ j ∈ LeftFacesPlane ξ (pathTimes ξ n),
      faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
  {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t) ∨
    ((¬ ∃ k : ℕ+, betaR ξ n k = some t) ∧ ∃ j ∈ RightFacesPlane ξ (pathTimes ξ n),
      faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
  (∀ (k : ℕ+) (t : ℤ), betaL ξ n k = some t → t < n) ∧
  (∀ (k : ℕ+) (t : ℤ), betaR ξ n k = some t → n < t)

/-- Crossing an edge outside `P` stays in the left faces of `P`. -/
theorem leftFaces_adj {ξ : ℤ → Step} {P : Set ℤ} {t : ℤ} (ht : t ∉ P) {f g : ℤ}
    (hf : faceLeftOf ξ t = some f) (hg : faceRightOf ξ t = some g) :
    f ∈ LeftFacesPlane ξ P ↔ g ∈ LeftFacesPlane ξ P := by
  have hadj : FaceAdjPlane ξ P f g := ⟨t, ht, hf, hg⟩
  constructor
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inl hadj)⟩
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inr hadj)⟩

theorem leftFace_seed {ξ : ℤ → Step} {P : Set ℤ} {t : ℤ} (ht : t ∈ P) {f : ℤ}
    (hf : faceLeftOf ξ t = some f) : f ∈ LeftFacesPlane ξ P :=
  ⟨t, ht, f, hf, ReflTransGen.refl⟩

theorem ge_of_leftFace {ξ : ℤ → Step} {n : ℤ} (h : Sub213 ξ n) {e f : ℤ}
    (hf : faceLeftOf ξ e = some f) (hL : f ∈ LeftFacesPlane ξ (pathTimes ξ n)) :
    n ≤ e ∨ ∃ k : ℕ+, betaL ξ n k = some e := by
  by_cases hk : ∃ k : ℕ+, betaL ξ n k = some e
  · exact Or.inr hk
  · left
    have : e ∈ {t : ℤ | n ≤ t} := by
      rw [h.2.2.1]
      exact Or.inr ⟨hk, f, hL, Or.inl hf⟩
    exact this

theorem leftOut_ge {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {n : ℤ} (h : Sub213 ξ n)
    {j : ℤ} {σ : Bool} {e : ℤ} (he : leftOutPlane ξ j σ = some e)
    (hstart : (∃ t : ℤ, n ≤ t ∧ Quot.mk (Glue ξ) (t, true) = Quot.mk (Glue ξ) (j, σ)) ∨
      Quot.mk (Glue ξ) (n, false) = Quot.mk (Glue ξ) (j, σ)) :
    n ≤ e ∨ ∃ k : ℕ+, betaL ξ n k = some e := by
  obtain ⟨N, hN1, hN2, -, hN3⟩ := ring_exists hV j σ
  set P := pathTimes ξ n with hP
  have hev : Quot.mk (Glue ξ) (e, false) = Quot.mk (Glue ξ) (j, σ) := leftOutPlane_vtx he
  -- the two faces of a dart whose edge is off `P` are on the same side
  have hdart : ∀ d : ℤ × Bool, d.1 ∉ P → ∀ f g : ℤ, dartLeftFace ξ d = some f →
      dartRightFace ξ d = some g → (f ∈ LeftFacesPlane ξ P ↔ g ∈ LeftFacesPlane ξ P) := by
    rintro ⟨t, b⟩ ht f g hf hg
    cases b
    · exact leftFaces_adj ht hf hg
    · exact (leftFaces_adj ht hg hf).symm
  have key : ∃ f, faceLeftOf ξ e = some f ∧ f ∈ LeftFacesPlane ξ P := by
    by_cases hc : ∃ c : ℤ, c ∈ P ∧ Quot.mk (Glue ξ) (c, false) = Quot.mk (Glue ξ) (j, σ)
    · obtain ⟨c, hcP, hcv⟩ := hc
      have hchain := hN2 _ _ hcv hev
      have A : ∀ d, ReflTransGen N d (e, false) → d.2 = false →
          (∃ f, dartLeftFace ξ d = some f ∧ f ∈ LeftFacesPlane ξ P) →
          ∃ f, faceLeftOf ξ e = some f ∧ f ∈ LeftFacesPlane ξ P := by
        intro d hd
        induction hd using ReflTransGen.head_induction_on with
        | refl => intro _ hh; exact hh
        | head hstep hrest ih =>
          rename_i d d'
          intro hd2 hLf
          by_cases hd' : d'.2 = true
          · have := hN3 d d' hstep hd2 hd'
            rw [he] at this
            have hde : d.1 = e := (Option.some.inj this).symm
            obtain ⟨t, b⟩ := d
            simp only at hde hd2
            subst hde; subst hd2
            exact hLf
          · have hd'2 : d'.2 = false := by simpa using hd'
            obtain ⟨-, -, f, hf1, hf2⟩ := hN1 d d' hstep
            obtain ⟨f0, hf0, hf0L⟩ := hLf
            rw [hf1] at hf0
            have hff : f = f0 := Option.some.inj hf0
            rw [← hff] at hf0L
            obtain ⟨t', b'⟩ := d'
            simp only at hd'2
            subst hd'2
            obtain ⟨g, hg⟩ := faceLeftOf_exists hV t'
            refine ih rfl ⟨g, hg, ?_⟩
            by_cases ht' : t' ∈ P
            · exact leftFace_seed ht' hg
            · exact (hdart (t', false) ht' g f hg hf2).mpr hf0L
      obtain ⟨g, hg⟩ := faceLeftOf_exists hV c
      exact A (c, false) hchain rfl ⟨g, hg, leftFace_seed hcP hg⟩
    · have hnoP : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) → d.1 ∉ P := by
        rintro ⟨t, b⟩ hd hdP
        cases b
        · exact hc ⟨t, hdP, hd⟩
        · obtain ⟨s, hsP, hs⟩ := pathTimes_next hO hV hdP
          exact hc ⟨s, hsP, hs.trans hd⟩
      obtain ⟨t, hnt, hz⟩ : ∃ t : ℤ, n ≤ t ∧
          Quot.mk (Glue ξ) (t, true) = Quot.mk (Glue ξ) (j, σ) := by
        rcases hstart with hs | hs
        · exact hs
        · exact absurd ⟨n, Or.inl rfl, hs⟩ hc
      have htP : t ∉ P := hnoP (t, true) hz
      obtain ⟨fl, hfl⟩ := faceLeftOf_exists hV t
      obtain ⟨fr, hfr⟩ := faceRightOf_exists hV t
      have hfl' : fl ∈ LeftFacesPlane ξ P := by
        have : t ∈ {t : ℤ | n ≤ t} := hnt
        rw [h.2.2.1] at this
        rcases this with (rfl | ⟨k, hk⟩) | ⟨-, j', hj', hj''⟩
        · exact absurd (Or.inl rfl) htP
        · exact absurd (Or.inr (Or.inr ⟨k, hk⟩)) htP
        · rcases hj'' with hj'' | hj''
          · rw [hfl] at hj''; obtain rfl := Option.some.inj hj''; exact hj'
          · rw [hfr] at hj''; obtain rfl := Option.some.inj hj''
            exact (leftFaces_adj htP hfl hfr).mpr hj'
      have B : ∀ d, ReflTransGen N (t, true) d →
          ∃ f, dartRightFace ξ d = some f ∧ f ∈ LeftFacesPlane ξ P := by
        intro d hd
        induction hd with
        | refl => exact ⟨fl, by simpa [dartRightFace, faceLeftOf] using hfl, hfl'⟩
        | tail hb hc' ih =>
          rename_i b c
          obtain ⟨hbv, hcv, f, hf1, hf2⟩ := hN1 b c hc'
          obtain ⟨g, hg, hgL⟩ := ih
          obtain ⟨-, -, f', hf1', hf2'⟩ := hN1 b c hc'
          rw [hf1] at hf1'
          obtain rfl := Option.some.inj hf1'
          refine ⟨f, hf2, ?_⟩
          exact (hdart b (hnoP b hbv) f g hf1 hg).mpr hgL
      obtain ⟨g, hg, hgL⟩ := B (e, false) (hN2 _ _ hz hev)
      obtain ⟨gl, hgl⟩ := faceLeftOf_exists hV e
      refine ⟨gl, hgl, ?_⟩
      have heP : e ∉ P := hnoP (e, false) hev
      exact (hdart (e, false) heP gl g hgl hg).mpr hgL
  obtain ⟨f, hf, hfL⟩ := key
  exact ge_of_leftFace h hf hfL

end BipolarBusemann

end
