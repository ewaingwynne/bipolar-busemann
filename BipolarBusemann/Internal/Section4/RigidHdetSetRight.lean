module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetFace
public import BipolarBusemann.Internal.Section4.RigidHdetSetQuad
public import BipolarBusemann.Internal.Section4.RigidHdetSetStub

/-!
# `BallDet` set identifications, part 4: the right side at `τ_k`, `k ≤ 0` (packet BD-S, clause 3)

Setting of `CompareBase`: `ẑ = Zhat (shiftSeq ξ n)`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `n = τ_k`, `k ≤ 0`
(a west time: `UL (M_{0,n}) = [λ_n]`).

* `rightFaces_old_or_hat`: every right face of `ι ∘ q` in `M_{0,∞}` is an old face or the image of a right face
  of `q` in `M(ẑ)`.
* `oldFace_mem_rightFaces`: every old face is a right face of `ι ∘ q`.
* `sideEdges_right_old_hat_of`: **conditional helper** (hypothesis: the west-time structure `hW`, proved in
  `west_UL`).  The identification (S3)
  `SideEdgesHalf ζ₀ (ι '' range q) false = {e | e < |E(M_{0,n})|} ∪ ι '' SideEdgesHalf ẑ (range q) false`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

/-- Crossing an edge off `P` stays in the right faces of `P`. -/
theorem rightFaces_cross {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} (he : e ∉ P) {a b : ℕ} (s : Bool)
    (ha : faceSideHalf ζ e s = some a) (hb : faceSideHalf ζ e (!s) = some b)
    (hR : a ∈ RightFacesHalf ζ P) : b ∈ RightFacesHalf ζ P := by
  obtain ⟨e0, he0, f0, hf0, hr⟩ := hR
  refine ⟨e0, he0, f0, hf0, ?_⟩
  cases s
  · exact hr.tail (Or.inl ⟨e, he, ha, by simpa using hb⟩)
  · exact hr.tail (Or.inr ⟨e, he, by simpa using hb, ha⟩)

/-- The right faces of `P` are closed under crossing from the other side too (any pair of adjacent faces). -/
theorem rightFaces_cross' {ζ : ℕ → Step} {P : Set ℕ} {e : ℕ} (he : e ∉ P) {a b : ℕ} (s : Bool)
    (ha : faceSideHalf ζ e s = some a) (hb : faceSideHalf ζ e (!s) = some b)
    (hR : b ∈ RightFacesHalf ζ P) : a ∈ RightFacesHalf ζ P := by
  have hs : (!(!s)) = s := Bool.not_not s
  exact rightFaces_cross he (!s) hb (by rw [hs]; exact ha) hR

theorem lamId_zero_eq (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, KState.active]

/-- The first edge of `M(ζ)` has no face on its right. -/
theorem faceSide_true_zero (ζ : ℕ → Step) : faceSideHalf ζ (lamId ζ 0) true = none := by
  cases h : faceSideHalf ζ (lamId ζ 0) true with
  | none => rfl
  | some f =>
    exfalso
    obtain ⟨t, x, y, hz, -, hmem⟩ := faceSide_origin ζ h
    simp only [ite_true] at hmem
    have h1 := (newFace_cr hz hmem).2
    have h2 : 0 < (stageN ζ t).E.length := by
      have := KState.lamId_lt ζ t
      omega
    rw [lamId_zero_eq] at h1
    omega

/-- `ι` maps the first edge of `M(ẑ)` to the active edge `λ_n`. -/
theorem hatEdgeId_zero (ξ : ℤ → Step) (n : ℕ) :
    hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) 0) = lamId (shiftSeq ξ 0) n := by
  rw [hatEdgeId_lam]
  simp [jdict]

/-- A face of `M(ẑ)` is not the image of an old face. -/
theorem hat_face_not_old {i F : ℕ} {σ : Bool}
    (h : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) σ = some F) :
    ¬ OldFace (shiftSeq ξ 0) n (hatEdgeId ξ n F) := by
  rintro ⟨t, ht, x, y, hz, hF⟩
  obtain ⟨t', x', y', hz', hF', -⟩ := faceSide_origin _ h
  rw [hF', hatEdgeId_lam] at hF
  have h1 := KState.lamId_inj _ hF
  have h2 : 0 < jdict (shiftSeq ξ (n : ℤ)) (t' + 1) := by
    simp [jdict]
  omega

section Clause3

variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hq in
theorem hat_range_active : ∀ p ∈ Set.range q, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) p := by
  rintro p ⟨i, rfl⟩; exact (hq.2.1 i).1

include hc hg hq in
/-- The right face of `λ_n` is a right face of `ι ∘ q`. -/
theorem lamN_rightFace_mem {f : ℕ} (hf : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) n) true = some f) :
    f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
  by_cases hP : lamId (shiftSeq ξ 0) n ∈ hatEdgeId ξ n '' Set.range q
  · exact ⟨_, hP, f, hf, ReflTransGen.refl⟩
  · have hz0 : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) 0) := ⟨0, rfl⟩
    have hn0 : lamId (Zhat (shiftSeq ξ (n : ℤ))) 0 ∉ Set.range q := fun h =>
      hP ⟨_, h, hatEdgeId_zero ξ n⟩
    obtain ⟨ĝ, hĝ, hĝR⟩ := quad_ext_right_leftFace hg X hq hz0 hn0 (faceSide_true_zero _)
    have h1 := faceSide_hat_to_half0 hc hĝ
    rw [hatEdgeId_zero] at h1
    have h2 := rightFaces_image hc hg hq hĝR
    exact rightFaces_cross hP false h1 (by simpa using hf) h2

include hc hg hq in
/-- **Every old face is a right face of `ι ∘ q`** (forward chain along the left faces of the edges `λ_{t+1}`). -/
theorem oldFace_mem_rightFaces
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n]) {f : ℕ}
    (hf : OldFace (shiftSeq ξ 0) n f) :
    f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
  obtain ⟨t, ht, x, y, hz, rfl⟩ := hf
  suffices H : ∀ m, ∀ t, n - t = m → t < n → ∀ x y, (shiftSeq ξ 0) t = Step.face x y →
      lamId (shiftSeq ξ 0) (t + 1) ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) from
    H _ t rfl ht x y hz
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm ht x y hz
    have hr : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (t + 1)) true =
        some (lamId (shiftSeq ξ 0) (t + 1)) :=
      faceSide_newFace _ hz (right := true) (by simpa using (lam_mem_UL hz).2)
    rcases ul_forward (shiftSeq ξ 0) (lam_mem_UL hz).1 n (by omega) with h | ⟨t', h1, h2, x', y', hz', hmem⟩
    · rw [hW] at h
      have h' : lamId (shiftSeq ξ 0) (t + 1) = lamId (shiftSeq ξ 0) n := by simpa using h
      rw [h'] at hr ⊢
      exact lamN_rightFace_mem hc hg hq hr
    · have hl : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (t + 1)) false =
          some (lamId (shiftSeq ξ 0) (t' + 1)) :=
        faceSide_newFace _ hz' (right := false) (by simpa using hmem)
      have hold := ih (n - t') (by omega) t' rfl h2 x' y' hz'
      have hnP : lamId (shiftSeq ξ 0) (t + 1) ∉ hatEdgeId ξ n '' Set.range q := by
        rintro ⟨p, hp, hpe⟩
        obtain ⟨i, rfl⟩ := hat_range_active hq p hp
        rw [hatEdgeId_lam] at hpe
        have := KState.lamId_inj _ hpe
        omega
      exact rightFaces_cross hnP false hl (by simpa using hr) hold

include hc hg hq in
/-- One crossing step of the closure of the right faces: the face across an edge off `ι ∘ q` from an old face or
from the image of a right face of `q` is again such a face. -/
theorem closure_step_right
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    {e : ℕ} (he : e ∉ hatEdgeId ξ n '' Set.range q) {b c : ℕ} (s : Bool)
    (hb : faceSideHalf (shiftSeq ξ 0) e s = some b) (hc' : faceSideHalf (shiftSeq ξ 0) e (!s) = some c)
    (hC : OldFace (shiftSeq ξ 0) n b ∨ ∃ bh ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      b = hatEdgeId ξ n bh) :
    OldFace (shiftSeq ξ 0) n c ∨ ∃ ĉ ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      c = hatEdgeId ξ n ĉ := by
  have hz0 : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) 0) := ⟨0, rfl⟩
  -- the left face of `λ_n` when `λ_n ∉ P`
  have hlamN : ∀ {c' : ℕ}, e = lamId (shiftSeq ξ 0) n →
      faceSideHalf (shiftSeq ξ 0) e false = some c' →
      ∃ ĉ ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q), c' = hatEdgeId ξ n ĉ := by
    intro c' hen hcl
    have hn0 : lamId (Zhat (shiftSeq ξ (n : ℤ))) 0 ∉ Set.range q := fun h =>
      he ⟨_, h, (hatEdgeId_zero ξ n).trans hen.symm⟩
    obtain ⟨ĝ, hĝ, hĝR⟩ := quad_ext_right_leftFace hg X hq hz0 hn0 (faceSide_true_zero _)
    have h1 := faceSide_hat_to_half0 hc hĝ
    rw [hatEdgeId_zero, ← hen] at h1
    exact ⟨ĝ, hĝR, Option.some.inj (hcl.symm.trans h1)⟩
  rcases hC with hold | ⟨bh, hbh, rfl⟩
  · -- `b` is an old face
    obtain ⟨t0, ht0, x0, y0, hz0', hbb⟩ := hold
    obtain ⟨t, x, y, hz, hbt, hmem⟩ := faceSide_origin _ hb
    have htt : t = t0 := by
      have := KState.lamId_inj _ (hbt.symm.trans hbb)
      omega
    subst htt
    have hlt : e < (stageN (shiftSeq ξ 0) n).E.length := by
      refine lt_of_lt_of_le (face_edges_lt hz ?_) (stageN_E_mono _ (by omega))
      cases s
      · exact Or.inl (by simpa using hmem)
      · exact Or.inr (by simpa using hmem)
    obtain ⟨t1, x1, y1, hz1, hcc, hmem1⟩ := faceSide_origin _ hc'
    by_cases ht1 : t1 < n
    · exact Or.inl ⟨t1, ht1, x1, y1, hz1, hcc⟩
    · right
      have hn1 : n ≤ t1 := not_lt.mp ht1
      have hmono := stageN_E_mono (shiftSeq ξ 0) hn1
      cases s with
      | false =>
        simp only [Bool.not_false, ite_true] at hmem1
        have := (newFace_cr hz1 hmem1).2
        omega
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hmem1
        -- `e` is a consumed edge of `UL`
        have hUL : e ∈ (stageN (shiftSeq ξ 0) t1).UL := by
          simp only [newFace, List.mem_append, List.mem_map, List.mem_range] at hmem1
          rcases hmem1 with ⟨a, -, rfl⟩ | h
          · omega
          · exact List.mem_of_mem_drop h
        have hcl : faceSideHalf (shiftSeq ξ 0) e false = some c := by simpa using hc'
        rcases (old_ul_or_ur (shiftSeq ξ 0) n hlt t1 hn1).1 hUL with h | h
        · rw [hW] at h
          exact hlamN (by simpa using h) hcl
        · obtain ⟨i, hêe⟩ := stub_hat hc h hUL hn1
          have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i ∉ Set.range q := fun hh => he ⟨_, hh, hêe⟩
          have hrn : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true =
              none := by
            cases hh : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) true with
            | none => rfl
            | some ĥ =>
              exfalso
              have h2 := faceSide_hat_to_half0 hc hh
              rw [hêe] at h2
              have h3 : b = hatEdgeId ξ n ĥ := Option.some.inj (hb.symm.trans h2)
              exact hat_face_not_old hh (h3 ▸ ⟨t, ht0, x0, y0, hz0', hbb⟩)
          obtain ⟨ĝ, hĝ, hĝR⟩ := quad_ext_right_leftFace hg X hq ⟨i, rfl⟩ hên hrn
          have h1 := faceSide_hat_to_half0 hc hĝ
          rw [hêe] at h1
          exact ⟨ĝ, hĝR, Option.some.inj (hcl.symm.trans h1)⟩
  · -- `b` is the image of a right face of `q`
    obtain ⟨e0, s0, hs0⟩ := rightFaces_side hbh
    obtain ⟨ê, hêa, rfl, hês⟩ := bdLeak_face_image hc hg hs0 hb
    have hên : ê ∉ Set.range q := fun h => he ⟨ê, h, rfl⟩
    obtain ⟨i, rfl⟩ := hêa
    cases hs' : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) (!s) with
    | some ĝ =>
      have h1 := faceSide_hat_to_half0 hc hs'
      refine Or.inr ⟨ĝ, rightFaces_cross hên s hês hs' hbh, ?_⟩
      exact Option.some.inj (hc'.symm.trans h1)
    | none =>
      cases s with
      | false =>
        left
        have h1 : faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i)) true =
            some c := by simpa using hc'
        rcases faceSide_right_half0_dich hc h1 with h | ⟨g, hg', -⟩
        · exact h
        · simp at hs'; rw [hs'] at hg'; exact absurd hg' (by simp)
      | true =>
        exfalso
        obtain ⟨g, hg'⟩ := rightFace_not_left_boundary hg X hq hên hbh hês
        simp only [Bool.not_true] at hs'
        rw [hs'] at hg'
        exact absurd hg' (by simp)

/-- The edges on the boundary of an old face are old edges. -/
theorem old_face_edge_lt {ζ : ℕ → Step} {n f e : ℕ} {s : Bool} (hold : OldFace ζ n f)
    (hs : faceSideHalf ζ e s = some f) : e < (stageN ζ n).E.length := by
  obtain ⟨t0, ht0, x0, y0, hz0', hbb⟩ := hold
  obtain ⟨t, x, y, hz, hbt, hmem⟩ := faceSide_origin _ hs
  have htt : t = t0 := by
    have := KState.lamId_inj _ (hbt.symm.trans hbb)
    omega
  subst htt
  refine lt_of_lt_of_le (face_edges_lt hz ?_) (stageN_E_mono _ (by omega))
  cases s
  · exact Or.inl (by simpa using hmem)
  · exact Or.inr (by simpa using hmem)

include hc hg hq in
/-- **Right faces of `ι ∘ q` in `M_{0,∞}` at a west time.** -/
theorem rightFaces_old_or_hat
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    {f : ℕ}
    (hf : f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)) :
    OldFace (shiftSeq ξ 0) n f ∨ ∃ fh ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      f = hatEdgeId ξ n fh := by
  obtain ⟨e0, ⟨p, hp, rfl⟩, f0, hf0, hr⟩ := hf
  obtain ⟨i, rfl⟩ := hat_range_active hq p hp
  have hseed : OldFace (shiftSeq ξ 0) n f0 ∨ ∃ fh ∈ RightFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      f0 = hatEdgeId ξ n fh := by
    rcases faceSide_right_half0_dich hc hf0 with h | ⟨g, hg', rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨g, ⟨_, hp, g, hg', ReflTransGen.refl⟩, rfl⟩
  induction hr with
  | refl => exact hseed
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨e, hn, h1, h2⟩ | ⟨e, hn, h1, h2⟩
    · exact closure_step_right hc hg hq hW hn false h1 (by simpa using h2) ih
    · exact closure_step_right hc hg hq hW hn true h2 (by simpa using h1) ih

include hc hg hq in
/-- **(S3), conditional on the west-time structure `hW`.**  The closed right side of
`ι ∘ q` in `M_{0,∞}` at a west time `n = τ_k`, `k ≤ 0`, is the old block `M_{0,n}` together with the image of the
closed right side of `q` in `M(ẑ)`. -/
theorem sideEdges_right_old_hat_of
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
 :
    SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) false =
      {e | e < (stageN (shiftSeq ξ 0) n).E.length} ∪
        hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) false := by
  ext e
  rw [mem_sideEdgesHalf_false]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨f, hf, hs⟩)
    · exact Or.inr ⟨p, mem_sideEdgesHalf_false.2 (Or.inl hp), rfl⟩
    · rcases rightFaces_old_or_hat hc hg hq hW hf with hold | ⟨fh, hfh, rfl⟩
      · left
        rcases hs with hs | hs
        · exact old_face_edge_lt hold hs
        · exact old_face_edge_lt hold hs
      · right
        obtain ⟨e0, s0, hs0⟩ := rightFaces_side hfh
        rcases hs with hs | hs
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_false.2 (Or.inr ⟨fh, hfh, Or.inl hes⟩), rfl⟩
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_false.2 (Or.inr ⟨fh, hfh, Or.inr hes⟩), rfl⟩
  · rintro (hlt | ⟨eh, heh, rfl⟩)
    · rcases ulOrFace _ n e hlt with h | ⟨t, ht, x, y, hz, hmem⟩
      · rw [hW] at h
        have hen : e = lamId (shiftSeq ξ 0) n := by simpa using h
        by_cases hP : e ∈ hatEdgeId ξ n '' Set.range q
        · exact Or.inl hP
        · right
          have hz0 : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) 0) :=
            ⟨0, rfl⟩
          have hn0 : lamId (Zhat (shiftSeq ξ (n : ℤ))) 0 ∉ Set.range q := fun hh =>
            hP ⟨_, hh, (hatEdgeId_zero ξ n).trans hen.symm⟩
          obtain ⟨gh, hgh, hghR⟩ := quad_ext_right_leftFace hg X hq hz0 hn0 (faceSide_true_zero _)
          have h1 := faceSide_hat_to_half0 hc hgh
          rw [hatEdgeId_zero, ← hen] at h1
          exact ⟨hatEdgeId ξ n gh, rightFaces_image hc hg hq hghR, Or.inl h1⟩
      · right
        have hold : OldFace (shiftSeq ξ 0) n (lamId (shiftSeq ξ 0) (t + 1)) := ⟨t, ht, x, y, hz, rfl⟩
        refine ⟨_, oldFace_mem_rightFaces hc hg hq hW hold, ?_⟩
        rcases hmem with hmem | hmem
        · exact Or.inl (faceSide_newFace _ hz (right := false) (by simpa using hmem))
        · exact Or.inr (faceSide_newFace _ hz (right := true) (by simpa using hmem))
    · rcases mem_sideEdgesHalf_false.1 heh with hp | ⟨f, hf, hs⟩
      · exact Or.inl ⟨eh, hp, rfl⟩
      · refine Or.inr ⟨hatEdgeId ξ n f, rightFaces_image hc hg hq hf, ?_⟩
        rcases hs with hs | hs
        · exact Or.inl (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)
        · exact Or.inr (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)

end Clause3

end BipolarBusemann.Internal.Section4

end
