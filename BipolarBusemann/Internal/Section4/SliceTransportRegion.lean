module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportColour
public import BipolarBusemann.Internal.Section4.SliceSFMInside

/-!
# Slice transport (packet TR), part 2: the region follows from the segments and the outer arc

Step (ii) of the rigidity route.  `RegionFinal ζ p q K` is the (unproved) statement that the stage-`K`
faces of the region are final: a dart of the stage lying on a face of the region has that face as its limit
face.  It always holds (`regionFinal_all`).

* `regionPart_iff_colour`: an edge bounds a face of the region iff one of its darts has colour `1`;
* `sliceDSet_transport`: if `f` is a radius-`R` `RestrPartIso` of two side restrictions which corresponds the
  segment edges `p[0, θ^-)`, `q[0, θ)` and the outer arc `B` (and their reverses) on the reach `R`, and maps the
  dart `2 p 0` to `2 p' 0`, then it corresponds the full slice edge sets on the reach `R`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter

/-- The stage-`K` faces of the region are final (the face of a stage dart on a region face is its limit
face).  Proved below (`regionFinal_all`): recorded faces persist. -/
def RegionFinal (ζ : ℕ → Step) (p q : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ d < 2 * (stageN ζ K).E.length,
    ∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
      faceIdOfDart (stageN ζ K) d = some f → faceSideHalf ζ (d / 2) (decide (d % 2 = 1)) = some f

/-- A recorded face of a dart persists in all later stages. -/
theorem sliceFaceId_persist (ζ : ℕ → Step) {K K' d f : ℕ} (hK : K ≤ K')
    (h : faceIdOfDart (stageN ζ K) d = some f) : faceIdOfDart (stageN ζ K') d = some f := by
  obtain ⟨c, hc⟩ := stage_faces_prefix ζ hK
  unfold faceIdOfDart at h ⊢
  cases hf : (stageN ζ K).faces.find? (fun rl => decide (d ∈ KState.faceCycle rl)) with
  | none => rw [hf] at h; simp at h
  | some rl =>
    rw [hf] at h
    rw [← hc, List.find?_append, hf]
    simpa using h

/-- **The faces of the stage are final**: `RegionFinal` holds for every stage (the face of a dart is persistent,
so it is the limit face). -/
theorem regionFinal_all (ζ : ℕ → Step) (p q : ℕ → ℕ) (K : ℕ) : RegionFinal ζ p q K := by
  intro d _ f _ h
  unfold faceSideHalf
  apply evLim_of_eventually
  rw [Filter.eventually_atTop]
  refine ⟨K, fun K' hK' => ?_⟩
  have : 2 * (d / 2) + (if decide (d % 2 = 1) = true then 1 else 0) = d := by
    by_cases h2 : d % 2 = 1 <;> simp [h2] <;> omega
  rw [this]
  exact sliceFaceId_persist ζ hK' h

/-- the edges of the segments `p[0, θ^-)` and `q[0, θ)` -/
def segSet (p q : ℕ → ℕ) (θ : ℕ × ℕ) (e : ℕ) : Prop :=
  (∃ t < θ.1, p t = e) ∨ (∃ t < θ.2, q t = e)

theorem mem_sliceDSet_iff {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {R : Set ℕ} {e : ℕ} :
    e ∈ sliceDSet ζ p q θ R ↔ segSet p q θ e ∨
      ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f := by
  simp only [sliceDSet, segSet, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- **An edge bounds a face of the region iff a dart of it has colour `1`.** -/
theorem regionPart_iff_colour {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (L : SliceLate X ζ p q θ x x' K B hc)
    (hcol : ∀ d < 2 * (stageN ζ K).E.length, (hc d = 1 ↔ ∃ f ∈ RightFacesHalf ζ (Set.range p) ∩
      LeftFacesHalf ζ (Set.range q), faceIdOfDart (stageN ζ K) d = some f))
    (hfin : RegionFinal ζ p q K) {d : ℕ} (hd : d < 2 * (stageN ζ K).E.length) :
    (∃ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
      faceSideHalf ζ (d / 2) false = some f ∨ faceSideHalf ζ (d / 2) true = some f) ↔
      (hc d = 1 ∨ hc (d ^^^ 1) = 1) := by
  have hd1 : d ^^^ 1 < 2 * (stageN ζ K).E.length := by
    have := xor1_lt hd; exact this
  constructor
  · rintro ⟨f, hf, hs⟩
    have key : ∀ σ : Bool, faceSideHalf ζ (d / 2) σ = some f →
        hc (2 * (d / 2) + if σ then 1 else 0) = 1 := by
      intro σ hσ
      have hlt : d / 2 < (stageN ζ K).E.length := by
        apply L.hD (d / 2)
        rw [mem_sliceDSet_iff]
        exact Or.inr ⟨f, hf, by cases σ <;> simp_all⟩
      have hid := L.HD f hf (d / 2) σ hσ
      exact (hcol _ (by cases σ <;> simp <;> omega)).2 ⟨f, hf, hid⟩
    rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
    · rcases hs with hs | hs
      · left
        have := key false hs
        rw [show 2 * c / 2 = c by omega] at this
        simpa using this
      · right
        have := key true hs
        rw [show 2 * c / 2 = c by omega] at this
        rw [xor1_even]; simpa using this
    · rcases hs with hs | hs
      · right
        have := key false hs
        rw [show (2 * c + 1) / 2 = c by omega] at this
        rw [xor1_odd]; simpa using this
      · left
        have := key true hs
        rw [show (2 * c + 1) / 2 = c by omega] at this
        simpa using this
  · have fin : ∀ d' < 2 * (stageN ζ K).E.length, hc d' = 1 →
        ∃ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
          faceSideHalf ζ (d' / 2) (decide (d' % 2 = 1)) = some f := by
      intro d' hd' h
      obtain ⟨f, hf, hid⟩ := (hcol d' hd').1 h
      exact ⟨f, hf, hfin d' hd' f hf hid⟩
    rintro (h | h)
    · obtain ⟨f, hf, hs⟩ := fin d hd h
      exact ⟨f, hf, by cases hb : decide (d % 2 = 1) <;> rw [hb] at hs <;> simp [hs]⟩
    · obtain ⟨f, hf, hs⟩ := fin _ hd1 h
      rw [show (d ^^^ 1) / 2 = d / 2 from xor1_div d] at hs
      exact ⟨f, hf, by cases hb : decide ((d ^^^ 1) % 2 = 1) <;> rw [hb] at hs <;> simp [hs]⟩

/-- **Transport of the slice edge set (step (ii) and (iii) of the rigidity route).**  Let `f` be a radius-`R`
`RestrPartIso` of the restrictions of two late stages to the sides `D0`, `D0'`.  Suppose `f` corresponds on the
reach `R` the segment edges, the outer arc `B` (and the reverses of its darts), and maps the dart `2 p 0` of
the reach to `2 p' 0`.  Then it corresponds the slice edge sets on the reach `R`. -/
theorem sliceDSet_transport {X : XDPKind} {ζ ζ' : ℕ → Step} {p q p' q' : ℕ → ℕ} {θ θ' : ℕ × ℕ}
    {x1 x1' x2 x2' K K' : ℕ} {B B' : List ℕ} {hc hc' : ℕ → ZMod 2}
    (L : SliceLate X ζ p q θ x1 x1' K B hc) (L' : SliceLate X ζ' p' q' θ' x2 x2' K' B' hc')
    (hcol : ∀ d < 2 * (stageN ζ K).E.length, (hc d = 1 ↔ ∃ f ∈ RightFacesHalf ζ (Set.range p) ∩
      LeftFacesHalf ζ (Set.range q), faceIdOfDart (stageN ζ K) d = some f))
    (hcol' : ∀ d < 2 * (stageN ζ' K').E.length, (hc' d = 1 ↔ ∃ f ∈ RightFacesHalf ζ' (Set.range p') ∩
      LeftFacesHalf ζ' (Set.range q'), faceIdOfDart (stageN ζ' K') d = some f))
    (hfin : RegionFinal ζ p q K) (hfin' : RegionFinal ζ' p' q' K')
    {D0 D0' : Set ℕ}
    (hE : sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ⊆ D0)
    (hE' : sliceDSet ζ' p' q' θ' (RightFacesHalf ζ' (Set.range p') ∩ LeftFacesHalf ζ' (Set.range q')) ⊆ D0')
    {ρ ρ' R : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R (stageN ζ K) (stageN ζ' K') D0 ∅ D0' ∅ ρ ρ' f)
    (hseg : ∀ d, SideReachId (stageN ζ K) D0 ∅ ρ R d → (segSet p q θ (d / 2) ↔ segSet p' q' θ' (f d / 2)))
    (hB : ∀ d, SideReachId (stageN ζ K) D0 ∅ ρ R d →
      ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B')))
    (hbase : SideReachId (stageN ζ K) D0 ∅ ρ R (2 * p 0) ∧ f (2 * p 0) = 2 * p' 0) :
    ∀ d, SideReachId (stageN ζ K) D0 ∅ ρ R d →
      (d / 2 ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ↔
        f d / 2 ∈ sliceDSet ζ' p' q' θ' (RightFacesHalf ζ' (Set.range p') ∩ LeftFacesHalf ζ' (Set.range q'))) := by
  classical
  obtain ⟨N, N', A, A', K0, K0', ι, hι, hfι⟩ := hf
  have W := L.walkCol
  have W' := L'.walkCol
  have hzero : ∀ z < 2 * (stageN ζ K).E.length, z / 2 ∉ D0 → sliceCW p q θ B z = 0 := by
    intro z _ hz
    have hseg0 : ¬ ((∃ t < θ.1, p t = z / 2) ∨ (∃ t < θ.2, q t = z / 2)) := fun h =>
      hz (hE (mem_sliceDSet_iff.2 (Or.inl h)))
    have hB0 : ∀ y ∈ B, y / 2 ≠ z / 2 := fun y hy hyz => hz (hyz ▸ hE (L.walk_mem_D y
      (mem_sliceWalk.2 (Or.inr (Or.inr hy)))))
    have h1 : z ∉ B := fun h => hB0 z h rfl
    have h2 : z ^^^ 1 ∉ B := fun h => hB0 _ h (xor1_div z)
    simp [sliceCW, hseg0, h1, h2]
  have hzero' : ∀ z < 2 * (stageN ζ' K').E.length, z / 2 ∉ D0' → sliceCW p' q' θ' B' z = 0 := by
    intro z _ hz
    have hseg0 : ¬ ((∃ t < θ'.1, p' t = z / 2) ∨ (∃ t < θ'.2, q' t = z / 2)) := fun h =>
      hz (hE' (mem_sliceDSet_iff.2 (Or.inl h)))
    have hB0 : ∀ y ∈ B', y / 2 ≠ z / 2 := fun y hy hyz => hz (hyz ▸ hE' (L'.walk_mem_D y
      (mem_sliceWalk.2 (Or.inr (Or.inr hy)))))
    have h1 : z ∉ B' := fun h => hB0 z h rfl
    have h2 : z ^^^ 1 ∉ B' := fun h => hB0 _ h (xor1_div z)
    simp [sliceCW, hseg0, h1, h2]
  -- reach membership in witness terms
  have hreach : ∀ x ∈ A.Reach R, SideReachId (stageN ζ K) D0 ∅ ρ R (K0.e x).1 :=
    fun x hx => (sideReachId_iff K0 R _).2 ⟨x, hx, rfl⟩
  have hfx : ∀ x ∈ A.Reach R, f (K0.e x).1 = (K0'.e (ι x)).1 := fun x hx => (hfι x (Or.inl hx)).symm
  have hW : ∀ x ∈ A.Reach R, sliceCW p q θ B (K0.e x).1 = sliceCW p' q' θ' B' (K0'.e (ι x)).1 := by
    intro x hx
    have h1 := hseg _ (hreach x hx)
    have h2 := hB _ (hreach x hx)
    rw [hfx x hx] at h1 h2
    simp only [segSet] at h1
    unfold sliceCW
    simp only [h1, h2.1, h2.2]
  -- the base dart and its colour
  obtain ⟨y0, hy0, hy0d⟩ := (sideReachId_iff K0 R _).1 hbase.1
  have hwalk : 2 * p 0 ∈ sliceWalk p q θ B := mem_sliceWalk.2 (Or.inl ⟨0, L.hpos, rfl⟩)
  have hwalk' : 2 * p' 0 ∈ sliceWalk p' q' θ' B' := mem_sliceWalk.2 (Or.inl ⟨0, L'.hpos, rfl⟩)
  have hbc : hc (K0.e y0).1 = hc' (K0'.e (ι y0)).1 := by
    rw [← hfx y0 hy0, hy0d, hbase.2, L.zero _ hwalk, L'.zero _ hwalk']
  have hcolour := colour_transport (good_stageN ζ K) (good_stageN ζ' K') K0 K0' hι W.rotRule W.flipRule
    hzero W'.rotRule W'.flipRule hzero' hW hy0 hbc
  intro d hd
  obtain ⟨x, hx, rfl⟩ := (sideReachId_iff K0 R d).1 hd
  have hxl : (K0.e x).1 < 2 * (stageN ζ K).E.length := (K0.e x).2.1
  have hxl' : (K0'.e (ι x)).1 < 2 * (stageN ζ' K').E.length := (K0'.e (ι x)).2.1
  rw [hfx x hx, mem_sliceDSet_iff, mem_sliceDSet_iff, regionPart_iff_colour L hcol hfin hxl,
    regionPart_iff_colour L' hcol' hfin' hxl']
  have e1 := hseg _ (hreach x hx)
  rw [hfx x hx] at e1
  have e2 : hc ((K0.e x).1 ^^^ 1) = hc' ((K0'.e (ι x)).1 ^^^ 1) := by
    rw [W.flipRule _ hxl, W'.flipRule _ hxl', hcolour x hx, hW x hx]
  rw [e1, e2, hcolour x hx]

end BipolarBusemann.Internal.Section4

end
