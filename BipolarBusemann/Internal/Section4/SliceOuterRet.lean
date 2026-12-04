module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterCollar
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadRestr

/-!
# Slice structure (packet SS), round 3: the first-return rotation along the boundary walk; clause (c)

`SliceLate`: the facts about a late stage `K` used below (a frame, the vertex facts of the two geodesics, the
recorded faces of the region, present segments, the link to the left of `q` when `θ = 0`).

* `slice_walk_mem_D`: every dart of the boundary walk is a dart of the slice edge set.
* `slice_first_return`: for consecutive darts `d`, `d'` of the boundary walk, the first return of the rotation
  from `d'` to the darts of the slice is the reverse of `d` (the sector on the left of the walk has colour `0`,
  the faces of the region have colour `1`).
* `slice_missingOuter` (**clause (c) of `SliceRestrData`**): the missing darts of the slice lie on the face of
  the root dart in the restriction.
-/

@[expose] public section

noncomputable section

open scoped Classical
open DirectedDistances.PlanarMap

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.CutGlue Relation BipolarBusemann.Internal.Quadrant MeasureTheory

/-- The facts about a late stage `K` used by the outer-face analysis of the slice. -/
structure SliceLate (X : XDPKind) (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (x x' K : ℕ) (B : List ℕ)
    (hc : ℕ → ZMod 2) : Prop where
  hp : IsInfGeodesic X ζ x p
  hq : IsInfGeodesic X ζ x' q
  hθ : ∀ t, p (t + θ.1) = q (t + θ.2)
  hpos : 1 ≤ θ.1
  hd1 : ∀ s t, s < θ.1 → p s ≠ q t
  hV1 : ∀ s t, s < θ.1 → t < θ.2 → edgeEnd ζ (p s) false ≠ edgeEnd ζ (q t) false
  hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length
  hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length
  F : SliceFrame ζ p q θ x x' K B hc
  hBx : ∀ d ∈ B, d ^^^ 1 ∉ B
  hLq0 : θ.2 = 0 → ∀ f, faceIdOfDart (stageN ζ K) (2 * p (θ.1 - 1) + 1) = some f →
    f ∈ LeftFacesHalf ζ (Set.range q)
  HD : ∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q), ∀ e σ,
    faceSideHalf ζ e σ = some f → faceIdOfDart (stageN ζ K) (2 * e + if σ then 1 else 0) = some f
  HPp : ∀ t < θ.1, ((stageN ζ K).edge (p t)).missing = false
  HPq : ∀ t < θ.2, ((stageN ζ K).edge (q t)).missing = false
  hD : ∀ e ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)),
    e < (stageN ζ K).E.length

namespace SliceLate

variable {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
  {hc : ℕ → ZMod 2}

theorem walkCol (L : SliceLate X ζ p q θ x x' K B hc) :
    WalkCol (stageN ζ K) (good_stageN ζ K) hc (sliceCW p q θ B) (sliceWalk p q θ B) :=
  slice_walkCol L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F

theorem zero (L : SliceLate X ζ p q θ x x' K B hc) : ∀ d ∈ sliceWalk p q θ B, hc d = 0 :=
  sliceWalk_zero L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F

/-- **Every dart of the boundary walk is a dart of the slice edge set.** -/
theorem walk_mem_D (L : SliceLate X ζ p q θ x x' K B hc) :
    ∀ d ∈ sliceWalk p q θ B, d / 2 ∈ sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
  have W := L.walkCol
  have seg : ∀ d, ((∃ t < θ.1, d = 2 * p t) ∨ (∃ t < θ.2, d = 2 * q t + 1)) →
      d / 2 ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
    rintro d (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl ⟨t, ht, by omega⟩)
    · exact Or.inl (Or.inr ⟨t, ht, by omega⟩)
  intro d hd
  rcases mem_sliceWalk.mp hd with h | h | hb
  · exact seg d (Or.inl h)
  · exact seg d (Or.inr h)
  · by_cases hdeg : ∃ e ∈ sliceWalk p q θ B, e ^^^ 1 ∈ sliceWalk p q θ B
    · obtain ⟨e, he, he'⟩ := hdeg
      have hd' := W.deg_all he he' d hd
      rcases mem_sliceWalk.mp hd' with h | h | hb'
      · have := seg _ (Or.inl h); rwa [xor1_div] at this
      · have := seg _ (Or.inr h); rwa [xor1_div] at this
      · exact absurd hb' (L.hBx d hb)
    · have hnd : ∀ e ∈ sliceWalk p q θ B, e ^^^ 1 ∉ sliceWalk p q θ B := fun e he he' =>
        hdeg ⟨e, he, he'⟩
      obtain ⟨f, hf, hfR⟩ := slice_collar L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F L.hLq0 hnd d hd
      have := sliceFaceSide_of_stage_dart hf
      rw [xor1_div] at this
      refine Or.inr ⟨f, hfR, ?_⟩
      cases hσ : decide ((d ^^^ 1) % 2 = 1)
      · rw [hσ] at this; exact Or.inl this
      · rw [hσ] at this; exact Or.inr this

/-- **The first return of the rotation along the boundary walk.** -/
theorem walk_first_return (L : SliceLate X ζ p q θ x x' K B hc) {i : ℕ}
    (hi : i < (sliceWalk p q θ B).length) :
    ∃ m, 0 < m ∧
      (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ m)
        ⟨(sliceWalk p q θ B)[(i + 1) % (sliceWalk p q θ B).length]'(Nat.mod_lt _ (by omega)),
          L.walkCol.lt _ (List.getElem_mem _)⟩).1 = (sliceWalk p q θ B)[i] ^^^ 1 ∧
      ∀ j, 0 < j → j < m →
        (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j)
          ⟨(sliceWalk p q θ B)[(i + 1) % (sliceWalk p q θ B).length]'(Nat.mod_lt _ (by omega)),
            L.walkCol.lt _ (List.getElem_mem _)⟩).1 / 2 ∉ sliceDSet ζ p q θ
              (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := by
  have W := L.walkCol
  obtain ⟨m, hm, hret, hsec, -⟩ := W.junction hi
  refine ⟨m, hm, hret, fun j hj hjm hmem => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsec j hj hjm _ rfl
  set E := (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j)
    ⟨(sliceWalk p q θ B)[(i + 1) % (sliceWalk p q θ B).length]'(Nat.mod_lt _ (by omega)),
      L.walkCol.lt _ (List.getElem_mem _)⟩) with hE
  have hz := L.zero _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega : 0 < (sliceWalk p q θ B).length)))
  rw [hz] at h3 h4
  rcases hmem with (⟨t, ht, hpt⟩ | ⟨t, ht, hqt⟩) | ⟨f, hf, hside⟩
  · have hm' : 2 * p t ∈ sliceWalk p q θ B := mem_sliceWalk.mpr (Or.inl ⟨t, ht, rfl⟩)
    rcases Nat.even_or_odd' E.1 with ⟨c, hc' | hc'⟩
    · exact h1 (by rw [hc', show c = p t by omega]; exact hm')
    · exact h2 (by rw [hc', xor1_odd, show c = p t by omega]; exact hm')
  · have hm' : 2 * q t + 1 ∈ sliceWalk p q θ B := mem_sliceWalk.mpr (Or.inr (Or.inl ⟨t, ht, rfl⟩))
    rcases Nat.even_or_odd' E.1 with ⟨c, hc' | hc'⟩
    · exact h2 (by rw [hc', xor1_even, show c = q t by omega]; exact hm')
    · exact h1 (by rw [hc', show c = q t by omega]; exact hm')
  · have key : ∀ σ : Bool, faceSideHalf ζ (E.1 / 2) σ = some f → False := by
      intro σ hσ
      have h5 := L.F.reg f hf _ (L.HD f hf _ σ hσ)
      rcases Nat.even_or_odd' E.1 with ⟨c, hc' | hc'⟩
      · cases σ
        · rw [hc', show 2 * c / 2 = c by omega] at h5
          simp only [Bool.false_eq_true, ite_false, add_zero] at h5
          rw [hc', h5] at h3; exact absurd h3 (by decide)
        · rw [hc', show 2 * c / 2 = c by omega] at h5
          simp only [ite_true] at h5
          rw [hc', xor1_even, h5] at h4; exact absurd h4 (by decide)
      · cases σ
        · rw [hc', show (2 * c + 1) / 2 = c by omega] at h5
          simp only [Bool.false_eq_true, ite_false, add_zero] at h5
          rw [hc', xor1_odd, h5] at h4; exact absurd h4 (by decide)
        · rw [hc', show (2 * c + 1) / 2 = c by omega] at h5
          simp only [ite_true] at h5
          rw [hc', h5] at h3; exact absurd h3 (by decide)
    rcases hside with h | h
    · exact key false h
    · exact key true h

end SliceLate

theorem sameCycle_of_shift {α : Type*} (π : Equiv.Perm α) (g : ℕ → α) (h : ∀ i, π (g i) = g (i + 1)) :
    ∀ n, π.SameCycle (g 0) (g n) := by
  intro n
  have : (π ^ n) (g 0) = g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
  exact ⟨(n : ℤ), by simpa using this⟩

theorem mem_of_sameCycle_shift {α : Type*} [Finite α] (π : Equiv.Perm α) (g : ℕ → α)
    (h : ∀ i, π (g i) = g (i + 1)) {y : α} (hy : π.SameCycle (g 0) y) : ∃ n, y = g n := by
  obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [← hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]

namespace SliceLate

variable {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
  {hc : ℕ → ZMod 2}

theorem walk_pos (L : SliceLate X ζ p q θ x x' K B hc) : 0 < (sliceWalk p q θ B).length :=
  List.length_pos_of_mem (mem_sliceWalk.mpr (Or.inl ⟨0, L.hpos, rfl⟩))

/-- The darts of the boundary walk, as darts of the slice in the stage, indexed cyclically. -/
def walkDart (L : SliceLate X ζ p q θ x x' K B hc) (i : ℕ) :
    dartSet (stageN ζ K) (sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))) :=
  ⟨⟨(sliceWalk p q θ B)[i % (sliceWalk p q θ B).length]'(Nat.mod_lt _ L.walk_pos),
    L.walkCol.lt _ (List.getElem_mem _)⟩, L.walk_mem_D _ (List.getElem_mem _)⟩

theorem walkDart_val (L : SliceLate X ζ p q θ x x' K B hc) (i : ℕ) :
    (L.walkDart i).1.1 = (sliceWalk p q θ B)[i % (sliceWalk p q θ B).length]'(Nat.mod_lt _ L.walk_pos) :=
  rfl

/-- First return of the stage rotation from the dart `i + 1` of the walk: the reverse of the dart `i`. -/
theorem walkDart_ret (L : SliceLate X ζ p q θ x x' K B hc) (i : ℕ) :
    ∃ m, 0 < m ∧
      (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ m) (L.walkDart (i + 1)).1).1 =
        (L.walkDart i).1.1 ^^^ 1 ∧
      ∀ j, 0 < j → j < m →
        (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j) (L.walkDart (i + 1)).1) ∉
          dartSet (stageN ζ K) (sliceDSet ζ p q θ
            (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))) := by
  obtain ⟨m, hm, hret, hfree⟩ := L.walk_first_return (i := i % (sliceWalk p q θ B).length)
    (Nat.mod_lt _ L.walk_pos)
  have e : (L.walkDart (i + 1)).1 =
      ⟨(sliceWalk p q θ B)[(i % (sliceWalk p q θ B).length + 1) % (sliceWalk p q θ B).length]'(Nat.mod_lt _ L.walk_pos),
        L.walkCol.lt _ (List.getElem_mem _)⟩ := by
    apply Fin.ext
    rw [walkDart_val]
    exact WalkCol.getElem_idx_congr (Nat.mod_add_mod i _ 1).symm (Nat.mod_lt _ L.walk_pos)
  rw [e]
  exact ⟨m, hm, hret, fun j hj hjm => hfree j hj hjm⟩

/-- **The face permutation of the restriction moves along the boundary walk.** -/
theorem restrictFaceS_walkDart (L : SliceLate X ζ p q θ x x' K B hc) (i : ℕ) :
    restrictFaceS (kmap (stageN ζ K) (good_stageN ζ K)) _
      (dartSet_edgeInv (good_stageN ζ K) _) (L.walkDart i) = L.walkDart (i + 1) := by
  obtain ⟨m, hm, hret, hfree⟩ := L.walkDart_ret i
  set M := kmap (stageN ζ K) (good_stageN ζ K) with hM
  set S := dartSet (stageN ζ K) (sliceDSet ζ p q θ
    (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))) with hS
  have hSinv := dartSet_edgeInv (good_stageN ζ K) (sliceDSet ζ p q θ
    (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)))
  obtain ⟨h0, h1, h2⟩ := retTime_spec M.rot S (L.walkDart (i + 1)).2
  have hpow : ∀ j, M.rot^[j] (L.walkDart (i + 1)).1 =
      ((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j) (L.walkDart (i + 1)).1 := by
    intro j; rw [Equiv.Perm.iterate_eq_pow]; rfl
  have hmS : ((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ m) (L.walkDart (i + 1)).1 ∈ S := by
    show (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ m) (L.walkDart (i + 1)).1).1 / 2 ∈
      sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))
    rw [hret, xor1_div]; exact (L.walkDart i).2
  have hrt : retTime M.rot S (L.walkDart (i + 1)).1 = m := by
    rcases lt_trichotomy (retTime M.rot S (L.walkDart (i + 1)).1) m with h | h | h
    · exact absurd (by rw [← hpow]; exact h1) (hfree _ h0 h)
    · exact h
    · exact absurd (by rw [hpow]; exact hmS) (h2 m hm h)
  have key : retPerm M.rot S (L.walkDart (i + 1)) = restrictAlpha M S hSinv (L.walkDart i) := by
    apply Subtype.ext
    rw [retPerm_apply, restrictAlpha_val]
    show M.rot^[retTime M.rot S (L.walkDart (i + 1)).1] (L.walkDart (i + 1)).1 = _
    rw [hrt, hpow]
    exact Fin.ext hret
  show (retPerm M.rot S)⁻¹ (restrictAlpha M S hSinv (L.walkDart i)) = _
  rw [← key]; simp

/-- **Clause (c) of `SliceRestrData`.**  In a late stage the missing darts of the slice lie on the face of the
root dart in the restriction. -/
theorem missingOuter (L : SliceLate X ζ p q θ x x' K B hc)
    (h0 : 2 * p 0 < 2 * (stageN ζ K).E.length)
    (hm0 : (⟨2 * p 0, h0⟩ : Fin (2 * (stageN ζ K).E.length)) ∈ dartSet (stageN ζ K) (sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)))) :
    MissingOuterS (kmap (stageN ζ K) (good_stageN ζ K)) (dartSet (stageN ζ K) (sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))))
      (dartSet_edgeInv (good_stageN ζ K) _) ⟨2 * p 0, h0⟩ hm0 := by
  have hs := good_stageN ζ K
  have W := L.walkCol
  have hcyc := sameCycle_of_shift _ L.walkDart L.restrictFaceS_walkDart
  have hg0 : L.walkDart 0 = ⟨⟨2 * p 0, h0⟩, hm0⟩ := by
    apply Subtype.ext; apply Fin.ext
    rw [walkDart_val, WalkCol.getElem_idx_congr (Nat.zero_mod _) (Nat.mod_lt _ L.walk_pos)]
    exact sliceWalk_zero_eq L.hpos L.walk_pos
  rw [hg0] at hcyc
  have honwalk : ∀ (d : Fin (2 * (stageN ζ K).E.length)) (hd : d ∈ dartSet (stageN ζ K) (sliceDSet ζ p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)))), d.1 ∈ sliceWalk p q θ B →
      (restrictFaceS (kmap (stageN ζ K) hs) _ (dartSet_edgeInv hs _)).SameCycle
        ⟨⟨2 * p 0, h0⟩, hm0⟩ ⟨d, hd⟩ := by
    intro d hd hmem
    obtain ⟨n, hn, hnd⟩ := List.mem_iff_getElem.mp hmem
    have : L.walkDart n = ⟨d, hd⟩ := by
      apply Subtype.ext; apply Fin.ext
      rw [walkDart_val, WalkCol.getElem_idx_congr (Nat.mod_eq_of_lt hn) (Nat.mod_lt _ L.walk_pos)]
      exact hnd
    rw [← this]; exact hcyc n
  intro d hd hmiss
  -- a missing dart of the slice is a dart of the walk, or the reverse of one
  have hmiss' : ((stageN ζ K).edge (d.1 / 2)).missing = true := (missing_iff d.2).mp hmiss
  have hcases : d.1 ∈ sliceWalk p q θ B ∨ d.1 ^^^ 1 ∈ sliceWalk p q θ B := by
    have hdD : d.1 / 2 ∈ sliceDSet ζ p q θ
        (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) := hd
    rcases hdD with (⟨t, ht, hpt⟩ | ⟨t, ht, hqt⟩) | ⟨f, hf, hside⟩
    · rw [← hpt, L.HPp t ht] at hmiss'; exact absurd hmiss' (by simp)
    · rw [← hqt, L.HPq t ht] at hmiss'; exact absurd hmiss' (by simp)
    · have key : ∀ σ : Bool, faceSideHalf ζ (d.1 / 2) σ = some f →
          d.1 ∈ sliceWalk p q θ B ∨ d.1 ^^^ 1 ∈ sliceWalk p q θ B := by
        intro σ hσ
        have hfid := L.HD f hf _ σ hσ
        set δ := 2 * (d.1 / 2) + (if σ then 1 else 0) with hδ
        have hδlt : δ < 2 * (stageN ζ K).E.length := (faceId_dart hs hfid).1
        have hδno := (faceId_dart hs hfid).2
        have hδ1 := L.F.reg f hf _ hfid
        have hδhalf : δ / 2 = d.1 / 2 := by
          rw [hδ]; cases σ
          · simp
          · simp; omega
        have hout : δ ^^^ 1 ∈ (stageN ζ K).outerCycle := by
          rcases miss_mem_outer hs hδlt (by rw [hδhalf]; exact hmiss') with h | h
          · exact absurd h hδno
          · exact h
        have h3 := W.flipRule δ hδlt
        rw [L.F.outer0 _ hout, hδ1, W.cW_eq δ hδlt] at h3
        have hmem : δ ∈ sliceWalk p q θ B ∨ δ ^^^ 1 ∈ sliceWalk p q θ B := by
          by_contra hcon
          rw [ite_eq_right (fun h => hcon (Or.inl h)), ite_eq_right (fun h => hcon (Or.inr h))] at h3
          exact absurd h3 (by decide)
        have hdδ : d.1 = δ ∨ d.1 = δ ^^^ 1 := by
          rcases Nat.even_or_odd' d.1 with ⟨c, hc' | hc'⟩ <;> cases σ <;>
            simp only [hδ, hc', Bool.false_eq_true, ite_false, ite_true, add_zero] <;>
            first
              | (left; omega)
              | (right; rw [show 2 * ((2 * c) / 2) + 1 = 2 * c + 1 by omega, xor1_odd])
              | (right; rw [show 2 * ((2 * c + 1) / 2) = 2 * c by omega, xor1_even])
        rcases hdδ with h | h
        · rw [h]; exact hmem
        · rw [h, xor1_xor1]; exact hmem.symm
      rcases hside with h | h
      · exact key false h
      · exact key true h
  rcases hcases with h | h
  · exact Or.inl (honwalk d hd h)
  · exact Or.inr (honwalk _ _ h)

end SliceLate

end BipolarBusemann.Internal.Section4

end
