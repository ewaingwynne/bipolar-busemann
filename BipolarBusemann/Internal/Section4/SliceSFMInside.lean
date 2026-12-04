module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceSFMTail

/-!
# The finite model of the slice region (SFM), part 2: the region is the set of faces of colour `1`

* `SliceLate.inside_region` (**SFM ⊇**): in a late stage whose colouring vanishes on the common tail, every dart
  of colour `1` lies on a face of the region `Right(p) ∩ Left(q)`.  The property "colour `1` implies region" is
  preserved by the rotation, its inverse and the edge involution (the face changes across an edge off the two
  geodesics, or the dart is the reverse of a dart of the boundary walk and `slice_collar` applies), and the stage
  map is connected.
* `ae_slice_region_colour` (**SFM**, colour form): almost surely, in all late stages, a dart of the stage lies on
  a face of the region iff its colour is `1`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

namespace SliceLate

variable {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
  {hc : ℕ → ZMod 2}

/-- **SFM ⊇.** -/
theorem inside_region (L : SliceLate X ζ p q θ x x' K B hc)
    (htail : ∀ a, p (θ.1 + a) < (stageN ζ K).E.length →
      hc (2 * p (θ.1 + a)) = 0 ∧ hc (2 * p (θ.1 + a) + 1) = 0) :
    ∀ d < 2 * (stageN ζ K).E.length, hc d = 1 → ∃ f, faceIdOfDart (stageN ζ K) d = some f ∧
      f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
  have hs := good_stageN ζ K
  have W := L.walkCol
  have hz := L.zero
  set l := sliceWalk p q θ B with hl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hpq : ∀ b, p (θ.1 + b) = q (θ.2 + b) := fun b => by
    have := L.hθ b; rwa [Nat.add_comm b, Nat.add_comm b] at this
  have hnout : ∀ E, hc E = 1 → E ∉ (stageN ζ K).outerCycle := by
    intro E hE ho
    rw [L.F.outer0 E ho] at hE
    exact h10 hE.symm
  -- the reverse of a dart of the walk
  have collar : ∀ E, hc E = 1 → E ^^^ 1 ∈ l → ∃ f, faceIdOfDart (stageN ζ K) E = some f ∧
      f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
    intro E hE hmem
    have hnd : ∀ e ∈ l, e ^^^ 1 ∉ l := by
      intro e he he'
      have := W.deg_all he he' _ hmem
      rw [xor1_xor1] at this
      rw [hz _ this] at hE
      exact h10 hE.symm
    have := slice_collar L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F L.hLq0 hnd _ hmem
    rwa [xor1_xor1] at this
  -- edges off the boundary walk between faces of colour `1` are off the two geodesics
  have offgeo : ∀ E, E < 2 * (stageN ζ K).E.length → E ∉ l → E ^^^ 1 ∉ l → hc E = 1 →
      E / 2 ∉ Set.range p ∪ Set.range q := by
    intro E hElt h1 h2 h3
    have tailcase : ∀ a, E / 2 = p (θ.1 + a) → False := by
      intro a ha
      obtain ⟨t1, t2⟩ := htail a (by omega)
      rcases Nat.even_or_odd' E with ⟨c, hc' | hc'⟩
      · rw [hc', show c = p (θ.1 + a) by omega, t1] at h3; exact h10 h3.symm
      · rw [hc', show c = p (θ.1 + a) by omega, t2] at h3; exact h10 h3.symm
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · by_cases hat : a < θ.1
      · have hm : 2 * p a ∈ l := mem_sliceWalk.mpr (Or.inl ⟨a, hat, rfl⟩)
        rcases Nat.even_or_odd' E with ⟨c, hc' | hc'⟩
        · exact h1 (by rw [hc', show c = p a by omega]; exact hm)
        · exact h2 (by rw [hc', xor1_odd, show c = p a by omega]; exact hm)
      · exact tailcase (a - θ.1) (by rw [show θ.1 + (a - θ.1) = a by omega]; exact ha.symm)
    · by_cases hat : a < θ.2
      · have hm : 2 * q a + 1 ∈ l := mem_sliceWalk.mpr (Or.inr (Or.inl ⟨a, hat, rfl⟩))
        rcases Nat.even_or_odd' E with ⟨c, hc' | hc'⟩
        · exact h2 (by rw [hc', xor1_even, show c = q a by omega]; exact hm)
        · exact h1 (by rw [hc', show c = q a by omega]; exact hm)
      · refine tailcase (a - θ.2) ?_
        rw [hpq, show θ.2 + (a - θ.2) = a by omega]; exact ha.symm
  -- the faces on the two sides of such an edge are in the region together
  have adj : ∀ E, E < 2 * (stageN ζ K).E.length → E ∉ l → E ^^^ 1 ∉ l → hc E = 1 → ∀ f g,
      faceIdOfDart (stageN ζ K) E = some f → faceIdOfDart (stageN ζ K) (E ^^^ 1) = some g →
      (f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) ↔
        g ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
    intro E hElt h1 h2 h3 f g hf hg
    have hoff := offgeo E hElt h1 h2 h3
    have ha := sliceFaceSide_of_stage_dart hf
    have hb := sliceFaceSide_of_stage_dart hg
    rw [xor1_div] at hb
    have hP : E / 2 ∉ Set.range p := fun h => hoff (Or.inl h)
    have hQ : E / 2 ∉ Set.range q := fun h => hoff (Or.inr h)
    have key : ∀ a b, faceSideHalf ζ (E / 2) false = some a → faceSideHalf ζ (E / 2) true = some b →
        (a ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) ↔
          b ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
      intro a b hl' hr'
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨rightFacesHalf_closed h1' (Or.inl ⟨_, hP, hl', hr'⟩),
          leftFacesHalf_closed h2' (Or.inl ⟨_, hQ, hl', hr'⟩)⟩
      · rintro ⟨h1', h2'⟩
        exact ⟨rightFacesHalf_closed h1' (Or.inr ⟨_, hP, hl', hr'⟩),
          leftFacesHalf_closed h2' (Or.inr ⟨_, hQ, hl', hr'⟩)⟩
    rcases Nat.even_or_odd' E with ⟨c, hc' | hc'⟩
    · have e1 : decide (E % 2 = 1) = false := by rw [hc']; simp
      have e2 : decide ((E ^^^ 1) % 2 = 1) = true := by rw [hc', xor1_even]; simp
      rw [e1] at ha
      rw [e2] at hb
      exact key f g ha hb
    · have e1 : decide (E % 2 = 1) = true := by rw [hc']; simp
      have e2 : decide ((E ^^^ 1) % 2 = 1) = false := by rw [hc', xor1_odd]; simp
      rw [e1] at ha
      rw [e2] at hb
      exact (key g f hb ha).symm
  have cW0 : ∀ E, E < 2 * (stageN ζ K).E.length → E ∉ l → E ^^^ 1 ∉ l → sliceCW p q θ B E = 0 := by
    intro E hE h1 h2
    rw [W.cW_eq E hE, ite_eq_right h1, ite_eq_right h2, add_zero]
  -- the three kinds of steps
  have stepA : ∀ D : Fin (2 * (stageN ζ K).E.length),
      (hc D.1 = 1 → ∃ f, faceIdOfDart (stageN ζ K) D.1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) →
      hc (D.1 ^^^ 1) = 1 → ∃ f, faceIdOfDart (stageN ζ K) (D.1 ^^^ 1) = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
    intro D hD hE
    by_cases h1 : D.1 ∈ l
    · exact collar _ hE (by rw [xor1_xor1]; exact h1)
    by_cases h2 : D.1 ^^^ 1 ∈ l
    · rw [hz _ h2] at hE; exact absurd hE.symm h10
    have hfl := W.flipRule D.1 D.2
    rw [cW0 D.1 D.2 h1 h2, add_zero] at hfl
    have hD1 : hc D.1 = 1 := by rw [← hfl]; exact hE
    obtain ⟨f, hf, hfR⟩ := hD hD1
    obtain ⟨g, hg⟩ := faceId_of_not_outer (xor1_lt D.2) (hnout _ hE)
    exact ⟨g, hg, (adj D.1 D.2 h1 h2 hD1 f g hf hg).mp hfR⟩
  have stepR : ∀ D : Fin (2 * (stageN ζ K).E.length),
      (hc D.1 = 1 → ∃ f, faceIdOfDart (stageN ζ K) D.1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) →
      hc ((kmapCM (stageN ζ K) hs).rot D).1 = 1 →
      ∃ f, faceIdOfDart (stageN ζ K) ((kmapCM (stageN ζ K) hs).rot D).1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
    intro D hD hE
    set E := (kmapCM (stageN ζ K) hs).rot D with hEdef
    by_cases h1 : E.1 ∈ l
    · rw [hz _ h1] at hE; exact absurd hE.symm h10
    by_cases h2 : E.1 ^^^ 1 ∈ l
    · exact collar _ hE h2
    have hr := W.rotRule D
    rw [← hEdef, cW0 E.1 E.2 h1 h2, add_zero] at hr
    have hD1 : hc D.1 = 1 := by rw [← hr]; exact hE
    obtain ⟨f, hf, hfR⟩ := hD hD1
    have hx := faceId_rot_xor D (hnout _ hD1)
    rw [← hEdef, hf] at hx
    obtain ⟨g, hg⟩ := faceId_of_not_outer E.2 (hnout _ hE)
    exact ⟨g, hg, (adj E.1 E.2 h1 h2 hE g f hg hx).mpr hfR⟩
  have stepRinv : ∀ E : Fin (2 * (stageN ζ K).E.length),
      (hc ((kmapCM (stageN ζ K) hs).rot E).1 = 1 →
        ∃ f, faceIdOfDart (stageN ζ K) ((kmapCM (stageN ζ K) hs).rot E).1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) →
      hc E.1 = 1 → ∃ f, faceIdOfDart (stageN ζ K) E.1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
    intro E hD hE
    set D := (kmapCM (stageN ζ K) hs).rot E with hDdef
    by_cases h1 : E.1 ∈ l
    · rw [hz _ h1] at hE; exact absurd hE.symm h10
    by_cases h2 : E.1 ^^^ 1 ∈ l
    · exact collar _ hE h2
    obtain ⟨g, hg⟩ := faceId_of_not_outer E.2 (hnout _ hE)
    have hx := faceId_rot_xor E (hnout _ hE)
    rw [← hDdef, hg] at hx
    -- the colour of the reverse of `D`
    have hr := W.rotRule E
    rw [← hDdef] at hr
    have hfl := W.flipRule D.1 D.2
    have h2' : (2 : ZMod 2) = 0 := by decide
    have hDx : hc (D.1 ^^^ 1) = 1 := by
      rw [hfl, hr, hE]
      linear_combination (sliceCW p q θ B D.1) * h2'
    refine ⟨g, hg, ?_⟩
    by_cases h3 : D.1 ∈ l
    · obtain ⟨f', hf', hf'R⟩ := collar _ hDx (by rw [xor1_xor1]; exact h3)
      rw [Option.some.inj (hx.symm.trans hf')]; exact hf'R
    by_cases h4 : D.1 ^^^ 1 ∈ l
    · rw [hz _ h4] at hDx; exact absurd hDx.symm h10
    rw [cW0 D.1 D.2 h3 h4, add_zero] at hfl
    have hD1 : hc D.1 = 1 := by rw [← hfl]; exact hDx
    obtain ⟨f, hf, hfR⟩ := hD hD1
    exact (adj D.1 D.2 h3 h4 hD1 f g hf hx).mp hfR
  -- connectedness of the stage map
  have h0lt : 2 * p 0 < 2 * (stageN ζ K).E.length := by have := L.hpK 0 (Nat.zero_le _); omega
  have h0mem : 2 * p 0 ∈ l := mem_sliceWalk.mpr (Or.inl ⟨0, L.hpos, rfl⟩)
  intro d hd hd1
  have hconn := hs.isConnected ⟨2 * p 0, h0lt⟩ ⟨d, hd⟩
  have main : ∀ E : Fin (2 * (stageN ζ K).E.length),
      ReflTransGen (fun x y : Fin (2 * (stageN ζ K).E.length) =>
        y = (kmapCM (stageN ζ K) hs).rot x ∨ y = (kmapCM (stageN ζ K) hs).rot.symm x ∨
        y = (kmapCM (stageN ζ K) hs).edgeInv x ∨ y = (kmapCM (stageN ζ K) hs).edgeInv.symm x)
        ⟨2 * p 0, h0lt⟩ E →
      (hc E.1 = 1 → ∃ f, faceIdOfDart (stageN ζ K) E.1 = some f ∧
        f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
    intro E hE
    induction hE with
    | refl => intro h; rw [hz _ h0mem] at h; exact absurd h.symm h10
    | @tail D E _ hstep ih =>
      rcases hstep with rfl | rfl | rfl | rfl
      · exact stepR D ih
      · refine stepRinv _ ?_
        have : (kmapCM (stageN ζ K) hs).rot ((kmapCM (stageN ζ K) hs).rot.symm D) = D := by simp
        rw [this]; exact ih
      · exact stepA D ih
      · have : (kmapCM (stageN ζ K) hs).edgeInv.symm D = (kmapCM (stageN ζ K) hs).edgeInv D := by
          rw [Equiv.symm_apply_eq]
          exact ((kmapCM (stageN ζ K) hs).edgeInv_invol D).symm
        rw [this]; exact stepA D ih
  exact main ⟨d, hd⟩ hconn hd1

end SliceLate

/-- **SFM, colour form.**  Almost surely, for the slice between the q-most geodesics from `x_{k-1}` and `x_k`:
in all late stages there is a `SliceLate` frame whose colouring is `1` exactly on the darts of the faces of the
region `Right(p) ∩ Left(q)`. -/
theorem ae_slice_region_colour (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ x x' : ℕ, ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
        SliceLate X (shiftSeq ξ 0) p q θ x x' K B hc ∧
        ∀ d < 2 * (stageN (shiftSeq ξ 0) K).E.length,
          (hc d = 1 ↔ ∃ f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
            LeftFacesHalf (shiftSeq ξ 0) (Set.range q), faceIdOfDart (stageN (shiftSeq ξ 0) K) d = some f) := by
  filter_upwards [ae_sliceLate_tail W X left] with ξ hlate k p q θ hp hq hθ
  obtain ⟨x, x', hev⟩ := hlate k p q θ hp hq hθ
  refine ⟨x, x', ?_⟩
  filter_upwards [hev] with K hK
  obtain ⟨B, hc, L, -, -, htail⟩ := hK
  refine ⟨B, hc, L, fun d hd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨f, hf, hfR⟩ := L.inside_region htail d hd h
    exact ⟨f, hfR, hf⟩
  · obtain ⟨f, hfR, hf⟩ := h
    exact L.F.reg f hfR d hf

end BipolarBusemann.Internal.Section4

end
