module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaRing
public import BipolarBusemann.Internal.Section4.BetaIn

/-!
# Lemma 4.2: side-transport lemmas around a vertex (packet B2)

Let `P` be a set of edge times and `F` a set of faces closed under crossing the edges outside `P`
(`FClosed`; both `LeftFacesPlane ξ P` and `RightFacesPlane ξ P` are).  Using the rotation system of
`ring_exists`:

* `ring_const`: around a vertex with no edge of `P`, once one dart has its right face in `F`, every
  dart has both its faces in `F`;
* `ring_out`: if the leftmost outgoing edge `c` at `y` lies in `P` and is the only outgoing edge of
  `P` at `y`, and the face on the right of `c` is in `F`, then both faces of every outgoing edge at `y`
  are in `F` (the outgoing edges other than `c` lie on the right of `c`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- `F` is closed under crossing edges outside `P`. -/
def FClosed (ξ : ℤ → Step) (P : Set ℤ) (F : Set ℤ) : Prop :=
  ∀ t : ℤ, t ∉ P → ∀ f g : ℤ, faceLeftOf ξ t = some f → faceRightOf ξ t = some g →
    (f ∈ F ↔ g ∈ F)

theorem leftFaces_closed (ξ : ℤ → Step) (P : Set ℤ) : FClosed ξ P (LeftFacesPlane ξ P) :=
  fun _ ht _ _ hf hg => leftFaces_adj ht hf hg

theorem rightFaces_closed (ξ : ℤ → Step) (P : Set ℤ) : FClosed ξ P (RightFacesPlane ξ P) := by
  intro t ht f g hf hg
  have hadj : FaceAdjPlane ξ P f g := ⟨t, ht, hf, hg⟩
  constructor
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inl hadj)⟩
  · rintro ⟨t0, ht0, j0, hj0, hr⟩
    exact ⟨t0, ht0, j0, hj0, hr.tail (Or.inr hadj)⟩

theorem fclosed_dart {ξ : ℤ → Step} {P F : Set ℤ} (hF : FClosed ξ P F) {d : ℤ × Bool}
    (hd : d.1 ∉ P) {f g : ℤ} (hf : dartLeftFace ξ d = some f) (hg : dartRightFace ξ d = some g) :
    f ∈ F ↔ g ∈ F := by
  obtain ⟨t, b⟩ := d
  cases b
  · exact hF t hd f g hf hg
  · exact (hF t hd g f hg hf).symm

theorem ring_const {ξ : ℤ → Step} (hV : VertexExh ξ) {P F : Set ℤ} (hF : FClosed ξ P F)
    {j : ℤ} {σ : Bool} (hno : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) → d.1 ∉ P)
    {z : ℤ × Bool} (hz : Quot.mk (Glue ξ) z = Quot.mk (Glue ξ) (j, σ))
    (hzF : ∃ f, dartRightFace ξ z = some f ∧ f ∈ F) :
    ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
      (∃ f, dartRightFace ξ d = some f ∧ f ∈ F) ∧ (∃ f, dartLeftFace ξ d = some f ∧ f ∈ F) := by
  obtain ⟨N, hN1, hN2, -, -⟩ := ring_exists hV j σ
  have hB : ∀ d, ReflTransGen N z d → ∃ f, dartRightFace ξ d = some f ∧ f ∈ F := by
    intro d hd
    induction hd with
    | refl => exact hzF
    | tail hb hc' ih =>
      rename_i b c
      obtain ⟨hbv, -, f, hf1, hf2⟩ := hN1 b c hc'
      obtain ⟨g, hg, hgF⟩ := ih
      exact ⟨f, hf2, (fclosed_dart hF (hno b hbv) hf1 hg).mpr hgF⟩
  intro d hd
  obtain ⟨g, hg, hgF⟩ := hB d (hN2 _ _ hz hd)
  have hex : ∃ f, dartLeftFace ξ d = some f := by
    obtain ⟨t, b⟩ := d
    cases b
    · obtain ⟨f, hf⟩ := faceLeftOf_exists hV t; exact ⟨f, hf⟩
    · obtain ⟨f, hf⟩ := faceRightOf_exists hV t; exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hex
  exact ⟨⟨g, hg, hgF⟩, f, hf, (fclosed_dart hF (hno d hd) hf hg).mpr hgF⟩

theorem ring_out {ξ : ℤ → Step} (hV : VertexExh ξ) {P F : Set ℤ} (hF : FClosed ξ P F)
    {j : ℤ} {σ : Bool} {c : ℤ} (hc : leftOutPlane ξ j σ = some c)
    (huniq : ∀ t : ℤ, t ∈ P → Quot.mk (Glue ξ) (t, false) = Quot.mk (Glue ξ) (j, σ) → t = c)
    (hcF : ∃ f, faceRightOf ξ c = some f ∧ f ∈ F) {e : ℤ} (hec : e ≠ c)
    (he : Quot.mk (Glue ξ) (e, false) = Quot.mk (Glue ξ) (j, σ)) :
    (∃ f, faceRightOf ξ e = some f ∧ f ∈ F) ∧ (∃ f, faceLeftOf ξ e = some f ∧ f ∈ F) := by
  obtain ⟨N, hN1, hN2, -, hN3⟩ := ring_exists hV j σ
  have hcv : Quot.mk (Glue ξ) (c, false) = Quot.mk (Glue ξ) (j, σ) := leftOutPlane_vtx hc
  have A : ∀ d, ReflTransGen N d (c, false) → d.2 = false →
      Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
      ∃ f, dartRightFace ξ d = some f ∧ f ∈ F := by
    intro d hd
    induction hd using ReflTransGen.head_induction_on with
    | refl => intro _ _; exact hcF
    | head hstep hrest ih =>
      rename_i d d'
      intro hd2 hdv
      obtain ⟨t, b⟩ := d
      simp only at hd2
      subst hd2
      by_cases hd' : d'.2 = true
      · have := hN3 (t, false) d' hstep rfl hd'
        rw [hc] at this
        have hde : t = c := (Option.some.inj this).symm
        subst hde
        exact hcF
      · have hd'2 : d'.2 = false := by simpa using hd'
        obtain ⟨-, hd'v, f, hf1, hf2⟩ := hN1 _ d' hstep
        obtain ⟨g, hg, hgF⟩ := ih hd'2 hd'v
        rw [hf2] at hg
        have hff : f = g := Option.some.inj hg
        subst hff
        by_cases hdP : t ∈ P
        · have hdc : t = c := huniq t hdP hdv
          subst hdc
          exact hcF
        · obtain ⟨g', hg'⟩ := faceRightOf_exists hV t
          exact ⟨g', hg', (hF t hdP f g' hf1 hg').mp hgF⟩
  have hn := A (e, false) (hN2 _ _ he hcv) rfl he
  have heP : e ∉ P := fun h => hec (huniq e h he)
  obtain ⟨g, hg, hgF⟩ := hn
  obtain ⟨f, hf⟩ := faceLeftOf_exists hV e
  exact ⟨⟨g, hg, hgF⟩, f, hf, (hF e heP f g hf hg).mpr hgF⟩

end BipolarBusemann

end
