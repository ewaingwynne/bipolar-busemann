module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoRing
public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.Transport.MirrorPlane
public import BipolarBusemann.Internal.Boundary.TD
public import BipolarBusemann.Internal.Boundary.Straddle

/-!
# GEO-D: local ring facts and the faces of the rightmost in-path

Around a vertex `v` with rightmost outgoing edge `c` and rightmost incoming edge `r`:

* `ring_out_face_mono`: every outgoing edge `s` of `v` has `faceRightOf c ≤ faceRightOf s`
  (the outgoing darts, read counterclockwise from `c`, have increasing right faces);
* `ring_bottom`: `faceRightOf r = faceRightOf c`;
* `rightIn_faces_le`: along the rightmost in-path to a vertex whose rightmost outgoing edge has right
  face `≤ X`, every edge has right face `≤ X`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

variable {ζ : ℤ → Step}

section Local

variable (hO : OscZ ζ) (hV : VertexExh ζ)

include hO hV in
/-- Outgoing darts from the rightmost one: the right faces increase. -/
theorem ring_out_face_mono {j : ℤ} {σ : Bool} {c : ℤ} (hc : rightOutPlane ζ j σ = some c)
    {t : ℤ} (ht : (Quot.mk (Glue ζ) (t, false) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ)) :
    ∃ f g, faceRightOf ζ c = some f ∧ faceRightOf ζ t = some g ∧ f ≤ g := by
  obtain ⟨N, hN1, hN2, hN3, hN4, -, -⟩ := ring_full hO hV j σ
  have hcv : (Quot.mk (Glue ζ) (c, false) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ) := rightOutPlane_vtx hc
  have key : ∀ d, ReflTransGen N (c, false) d →
      d.2 = true ∨ (d.2 = false ∧ ∃ f g, faceRightOf ζ c = some f ∧ faceRightOf ζ d.1 = some g ∧ f ≤ g) := by
    intro d hd
    induction hd with
    | refl =>
      obtain ⟨f, hf⟩ := faceRightOf_exists hV c
      exact Or.inr ⟨rfl, f, f, hf, hf, le_rfl⟩
    | @tail b d' _ hbc ih =>
      obtain ⟨-, -, f, hf1, hf2⟩ := hN1 b d' hbc
      rcases ih with hb | ⟨hb, f0, g0, hf0, hg0, hle⟩
      · by_cases hd2 : d'.2 = true
        · exact Or.inl hd2
        · have hd2' : d'.2 = false := by simpa using hd2
          have := hN4 b d' hbc hb hd2'
          rw [hc] at this
          have hcd : c = d'.1 := Option.some.inj this
          obtain ⟨g, hg⟩ := faceRightOf_exists hV c
          refine Or.inr ⟨hd2', g, g, hg, ?_, le_rfl⟩
          rw [← hcd]; exact hg
      · by_cases hd2 : d'.2 = true
        · exact Or.inl hd2
        · have hd2' : d'.2 = false := by simpa using hd2
          obtain ⟨t0, b0⟩ := b
          obtain ⟨t1, b1⟩ := d'
          simp only at hb hd2'
          subst hb; subst hd2'
          -- `dartLeftFace (t0,false) = faceLeftOf t0`, `dartRightFace (t1,false) = faceRightOf t1`
          have hf1' : faceLeftOf ζ t0 = some f := hf1
          have hf2' : faceRightOf ζ t1 = some f := hf2
          obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO t0
          obtain ⟨h1, h2, -, -⟩ := time_dictionary hL hR
          rw [hL] at hf1'
          obtain rfl := Option.some.inj hf1'
          rw [hR] at hg0
          obtain rfl := Option.some.inj hg0
          exact Or.inr ⟨rfl, f0, jL, hf0, hf2', by omega⟩
  rcases key (t, false) (hN2 _ _ hcv ht) with h | ⟨-, h⟩
  · exact absurd h (by simp)
  · exact h

include hO hV in
/-- The face on the right of the rightmost incoming edge is the face on the right of the rightmost
outgoing edge. -/
theorem ring_bottom {j : ℤ} {σ : Bool} {c r : ℤ} (hc : rightOutPlane ζ j σ = some c)
    (hr : rightInPlane ζ j σ = some r) : faceRightOf ζ r = faceRightOf ζ c := by
  obtain ⟨N, hN1, -, -, hN4, hN5, -⟩ := ring_full hO hV j σ
  obtain ⟨d', hd', hd'2⟩ := hN5 r hr
  obtain ⟨-, -, f, hf1, hf2⟩ := hN1 _ _ hd'
  have hcd : rightOutPlane ζ j σ = some d'.1 := hN4 _ _ hd' rfl hd'2
  rw [hc] at hcd
  have := Option.some.inj hcd
  obtain ⟨t1, b1⟩ := d'
  simp only at hd'2 this
  subst hd'2
  have h1 : faceRightOf ζ r = some f := hf1
  have h2 : faceRightOf ζ t1 = some f := hf2
  rw [h1, this]; exact h2.symm

include hO hV in
/-- Right faces along the rightmost in-path. -/
theorem rightIn_faces_le : ∀ (k : ℕ) (p : ℤ × Bool) (X : ℤ),
    (∃ c g, rightOutPlane ζ p.1 p.2 = some c ∧ faceRightOf ζ c = some g ∧ g ≤ X) →
    ∀ t, rightInPathPlane ζ k p = some t → ∃ g, faceRightOf ζ t = some g ∧ g ≤ X := by
  intro k
  induction k with
  | zero =>
    intro p X ⟨c, g, hc, hg, hgX⟩ t ht
    have hb := ring_bottom hO hV hc ht
    exact ⟨g, hb.trans hg, hgX⟩
  | succ k ih =>
    intro p X ⟨c, g, hc, hg, hgX⟩ t ht
    simp only [rightInPathPlane] at ht
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp ht
    have hb := ring_bottom hO hV hc ht0
    obtain ⟨c', hc'⟩ := rightOutPlane_isSome hO hV t0 false
    obtain ⟨f, g', hf, hg', hle⟩ := ring_out_face_mono hO hV hc' (t := t0) rfl
    have : faceRightOf ζ t0 = some g := hb.trans hg
    rw [this] at hg'
    obtain rfl := Option.some.inj hg'
    exact ih (t0, false) g ⟨c', f, hc', hf, hle⟩ t ht1 |>.imp fun g'' h => ⟨h.1, h.2.trans hgX⟩

end Local

end BipolarBusemann

end
