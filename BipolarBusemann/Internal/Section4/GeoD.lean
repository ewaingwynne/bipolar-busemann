module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoVtx
public import BipolarBusemann.Internal.Transport.MirrorSets

/-!
# GEO-D: faces between two in-paths

* `in_block`: let `r` be the rightmost incoming edge at a vertex `v`, lying on `P`.  If `F` is closed
  under crossing edges off `P` and contains the left faces of `P`, then the left face of every
  incoming edge `a` at `v` is in `F`, and so is its right face when `a ∉ P`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

variable {ζ : ℤ → Step}

section InBlock

variable (hO : OscZ ζ) (hV : VertexExh ζ)

include hO hV in
theorem in_block {P F : Set ℤ} (hF : FClosed ζ P F)
    (hseed : ∀ t ∈ P, ∀ f, faceLeftOf ζ t = some f → f ∈ F) {j : ℤ} {σ : Bool} {r : ℤ}
    (hr : rightInPlane ζ j σ = some r) (hrP : r ∈ P) :
    ∀ a : ℤ, (Quot.mk (Glue ζ) (a, true) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ) →
      (∃ f, faceLeftOf ζ a = some f ∧ f ∈ F) ∧
        (a ∉ P → ∃ f, faceRightOf ζ a = some f ∧ f ∈ F) := by
  obtain ⟨N, hN1, hN2, -, hN4, hN5, hN6⟩ := ring_full hO hV j σ
  have hrv : (Quot.mk (Glue ζ) (r, true) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ) := rightInPlane_vtx hr
  have base : (∃ f, faceLeftOf ζ r = some f ∧ f ∈ F) ∧
      (r ∉ P → ∃ f, faceRightOf ζ r = some f ∧ f ∈ F) := by
    obtain ⟨f, hf⟩ := faceLeftOf_exists hV r
    exact ⟨⟨f, hf, hseed r hrP f hf⟩, fun h => absurd hrP h⟩
  have key : ∀ d : ℤ × Bool, ReflTransGen N d (r, true) → d.2 = true →
      (Quot.mk (Glue ζ) d : Vtx ζ) = Quot.mk (Glue ζ) (j, σ) →
      (∃ f, faceLeftOf ζ d.1 = some f ∧ f ∈ F) ∧
        (d.1 ∉ P → ∃ f, faceRightOf ζ d.1 = some f ∧ f ∈ F) := by
    intro d hd
    induction hd using ReflTransGen.head_induction_on with
    | refl => intro _ _; exact base
    | head hac hcr ih =>
      rename_i a c
      intro ha2 hav
      obtain ⟨-, hcv, f, hf1, hf2⟩ := hN1 a c hac
      by_cases hc2 : c.2 = true
      · obtain ⟨⟨f', hf', hf'F⟩, -⟩ := ih hc2 hcv
        obtain ⟨a1, b1⟩ := a
        obtain ⟨c1, d1⟩ := c
        simp only at ha2 hc2
        subst ha2; subst hc2
        have e1 : faceRightOf ζ a1 = some f := hf1
        have e2 : faceLeftOf ζ c1 = some f := hf2
        rw [hf'] at e2
        obtain rfl := Option.some.inj e2
        obtain ⟨fL, hfL⟩ := faceLeftOf_exists hV a1
        by_cases haP : a1 ∈ P
        · exact ⟨⟨fL, hfL, hseed a1 haP fL hfL⟩, fun h => absurd haP h⟩
        · refine ⟨⟨fL, hfL, ?_⟩, fun _ => ⟨_, e1, hf'F⟩⟩
          exact (hF a1 haP fL _ hfL e1).mpr hf'F
      · have hc2' : c.2 = false := by simpa using hc2
        obtain ⟨d', hd', hd'2⟩ := hN5 r hr
        have e1 := hN4 a c hac ha2 hc2'
        have e2 := hN4 (r, true) d' hd' rfl hd'2
        rw [e1] at e2
        have e3 : c = d' := Prod.ext (Option.some.inj e2) (hc2'.trans hd'2.symm)
        rw [← e3] at hd'
        have : a = (r, true) := hN6 a (r, true) c hac hd'
        subst this
        exact base
  intro a ha
  exact key (a, true) (hN2 _ _ ha hrv) rfl ha

end InBlock

section Compare

variable (hO : OscZ ζ) (hV : VertexExh ζ) (hA : PAcyclic ζ) (m : ℤ)
  (hexR : ∀ j : ℤ, ∃ r, rightInPlane ζ j false = some r)

/-- The path `ι(β_n^L) ∪ ι(β_n)`: the rightmost in-path to `[m, false]` and the rightmost path from it. -/
abbrev GeoP (ζ : ℤ → Step) (m : ℤ) : Set ℤ := betaRLSet ζ m ∪ betaRVSet ζ m

include hexR in
/-- The next edge of the rightmost in-path. -/
theorem rin_next {n : ℕ} {p : ℤ} (h : rightInPathPlane ζ n (m, false) = some p) :
    ∃ r, rightInPlane ζ p false = some r ∧ r ∈ GeoP ζ m := by
  obtain ⟨r, hr⟩ := hexR p
  refine ⟨r, hr, Or.inl ⟨Nat.succPNat (n + 1), ?_⟩⟩
  have e : ((Nat.succPNat (n + 1) : ℕ+) : ℕ) - 1 = n + 1 := by simp
  rw [e, rightInPath_succ_right n _ p h, hr]

include hexR in
/-- A vertex which is an endpoint of an edge of `GeoP` is either a vertex with a rightmost incoming
edge on `GeoP`, or reachable from `[m, false]`. -/
theorem end_rep {w : Vtx ζ} (hw : ∃ t ∈ GeoP ζ m, ∃ σ' : Bool, (Quot.mk (Glue ζ) (t, σ') : Vtx ζ) = w) :
    (∃ (j : ℤ) (σ : Bool) (r : ℤ), (Quot.mk (Glue ζ) (j, σ) : Vtx ζ) = w ∧
      rightInPlane ζ j σ = some r ∧ r ∈ GeoP ζ m) ∨
    ReflTransGen (PStep ζ) (Quot.mk (Glue ζ) (m, false)) w := by
  obtain ⟨t, ht, σ', rfl⟩ := hw
  rcases ht with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (k : ℕ) - 1 = n := ⟨_, rfl⟩
    rw [hn] at hk
    cases σ' with
    | false =>
      obtain ⟨r, hr, hrP⟩ := rin_next m hexR hk
      exact ⟨t, false, r, rfl, hr, hrP⟩
    | true =>
      cases n with
      | zero =>
        refine ⟨m, false, t, (rightInPath_zero_head _ _ hk).symm, hk, Or.inl ⟨1, ?_⟩⟩
        simpa using hk
      | succ n =>
        obtain ⟨p0, hp0, hv⟩ := rightInPath_head n _ t hk
        obtain ⟨r, hr, hrP⟩ := rin_next m hexR hp0
        exact ⟨p0, false, r, hv.symm, hr, hrP⟩
  · right
    obtain ⟨h1, h2⟩ := rightPath_reach ((k : ℕ) - 1) (m, false) t hk
    cases σ'
    · exact h1
    · exact h2

include hO hV hA hexR in
/-- One step of the comparison: an incoming edge at a vertex which has an outgoing edge with its right
face in `F`, or which has its rightmost incoming edge on `GeoP`. -/
theorem step_in {j : ℤ} {σ : Bool} {a e : ℤ}
    (ha : (Quot.mk (Glue ζ) (a, true) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ))
    (he : (Quot.mk (Glue ζ) (e, false) : Vtx ζ) = Quot.mk (Glue ζ) (j, σ))
    (heF : e ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ e = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m))
    (hcyc : TransGen (PStep ζ) (Quot.mk (Glue ζ) (j, σ)) (Quot.mk (Glue ζ) (m, false))) :
    a ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ a = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m) := by
  have hF : FClosed ζ (GeoP ζ m) (LeftFacesPlane ζ (GeoP ζ m)) := leftFaces_closed ζ _
  have hseed : ∀ t ∈ GeoP ζ m, ∀ f, faceLeftOf ζ t = some f → f ∈ LeftFacesPlane ζ (GeoP ζ m) :=
    fun t ht f hf => leftFace_seed ht hf
  by_cases hend : ∃ t ∈ GeoP ζ m, ∃ σ' : Bool,
      (Quot.mk (Glue ζ) (t, σ') : Vtx ζ) = Quot.mk (Glue ζ) (j, σ)
  · rcases end_rep m hexR hend with ⟨j', σ'', r, hv, hr, hrP⟩ | hreach
    · by_cases haP : a ∈ GeoP ζ m
      · exact Or.inl haP
      · right
        exact (in_block hO hV hF hseed hr hrP a (ha.trans hv.symm)).2 haP
    · exfalso
      exact hA _ (hcyc.trans_left hreach)
  · right
    rcases heF with heP | ⟨f, hf, hfF⟩
    · exact absurd ⟨e, heP, false, he⟩ hend
    · have hno : ∀ d : ℤ × Bool, (Quot.mk (Glue ζ) d : Vtx ζ) = Quot.mk (Glue ζ) (j, σ) →
          d.1 ∉ GeoP ζ m := fun d hd hdP => hend ⟨d.1, hdP, d.2, hd⟩
      have := ring_const hV hF hno (z := (e, false)) he ⟨f, hf, hfF⟩ (a, true) ha
      obtain ⟨f', hf', hf'F⟩ := this.2
      exact ⟨f', hf', hf'F⟩


include hO hV hA hexR in
/-- The leftmost in-path starting at the dart `(e, false)` stays in `GeoP` or in the left faces of
`GeoP` (as seen from the right faces of its edges). -/
theorem leftIn_path_cmp : ∀ (n : ℕ) (e : ℤ),
    (e ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ e = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m)) →
    TransGen (PStep ζ) (Quot.mk (Glue ζ) (e, false)) (Quot.mk (Glue ζ) (m, false)) →
    ∀ t, leftInPathPlane ζ n (e, false) = some t →
      t ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ t = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m) := by
  intro n
  induction n with
  | zero =>
    intro e he hcyc t ht
    have hv := leftInPlane_vtx ht
    exact step_in hO hV hA m hexR hv rfl he hcyc
  | succ n ih =>
    intro e he hcyc t ht
    simp only [leftInPathPlane] at ht
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp ht
    have hv := leftInPlane_vtx ht0
    have h0 := step_in hO hV hA m hexR hv rfl he hcyc
    have hcyc' : TransGen (PStep ζ) (Quot.mk (Glue ζ) (t0, false)) (Quot.mk (Glue ζ) (m, false)) := by
      refine TransGen.head ⟨t0, rfl, hv⟩ ?_
      exact hcyc
    exact ih t0 h0 hcyc' t ht1

include hO hV hA hexR in
/-- **The left faces comparison.**  Every edge `t` of `{0} ∪ β_0^L` lies on `GeoP` or has its right face
among the left faces of `GeoP`. -/
theorem left_in_cmp (hglue : (Quot.mk (Glue ζ) (m, false) : Vtx ζ) = Quot.mk (Glue ζ) (0, true))
    {t : ℤ} (ht : t = 0 ∨ ∃ k : ℕ+, betaL ζ 0 k = some t) :
    t ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ t = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m) := by
  have hF : FClosed ζ (GeoP ζ m) (LeftFacesPlane ζ (GeoP ζ m)) := leftFaces_closed ζ _
  have hseed : ∀ t ∈ GeoP ζ m, ∀ f, faceLeftOf ζ t = some f → f ∈ LeftFacesPlane ζ (GeoP ζ m) :=
    fun t ht f hf => leftFace_seed ht hf
  obtain ⟨r, hr⟩ := hexR m
  have hrP : r ∈ GeoP ζ m := Or.inl ⟨1, hr⟩
  have hcyc0 : TransGen (PStep ζ) (Quot.mk (Glue ζ) ((0 : ℤ), false)) (Quot.mk (Glue ζ) (m, false)) :=
    TransGen.single ⟨0, rfl, hglue.symm⟩
  have h0 : (0 : ℤ) ∈ GeoP ζ m ∨ ∃ f, faceRightOf ζ 0 = some f ∧ f ∈ LeftFacesPlane ζ (GeoP ζ m) := by
    by_cases h0P : (0 : ℤ) ∈ GeoP ζ m
    · exact Or.inl h0P
    · right
      exact (in_block hO hV hF hseed hr hrP 0 hglue.symm).2 h0P
  rcases ht with rfl | ⟨k, hk⟩
  · exact h0
  · exact leftIn_path_cmp hO hV hA m hexR ((k : ℕ) - 1) 0 h0 hcyc0 t hk

end Compare

end BipolarBusemann

end
