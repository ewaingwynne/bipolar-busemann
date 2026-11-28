module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRestrBasic

/-!
# Slice structure (packet SS): clause (d) of `SliceRestrData`, connectedness of the restriction

* `restrictCM_connected`: a restriction `restrictCM M S` is connected as soon as any two darts of `S` are joined
  by steps "same vertex of `M`" and "reverse dart" (the rotation of the restriction is the first return, whose
  cycles are the traces of the cycles of `M.rot`, `rcm_sameCycle_iff`).
* `stage_restrict_connected`: the stage form, from the connectedness of the edge set through shared vertices.
* `face_edges_adj`: the boundary edges of a face of `M_{0,∞}` are connected through shared vertices (the face
  cycle of the recorded face is a closed walk).
* `slice_edges_connected`: the edge set of the slice is connected: the two segments meet at the coalescence
  vertex (`θ^- ≥ 1`); a face `f` of the region is joined to a seed on the right of `p` by a chain off `p`, and
  after its last crossing of the second segment the chain stays in the region (the faces are left of `q`
  because `f` is); if it never crosses the second segment, the seed edge is an edge of the first segment by J1.
* `slice_restrict_connected`, `ae_slice_restrict_connected`: clause (d), at every stage containing the slice.
-/

@[expose] public section

noncomputable section

open scoped Classical
open DirectedDistances.PlanarMap

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.CutGlue Relation BipolarBusemann.Internal.Quadrant MeasureTheory

/-- **Connectedness of a restriction.**  If any two darts of `S` are joined by steps "same vertex of `M`" and
"reverse dart", the restriction of `M` to `S` is connected. -/
theorem restrictCM_connected {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (S : Set (Fin N))
    (hS : ∀ x ∈ S, M.edgeInv x ∈ S)
    (h : ∀ a b : S, ReflTransGen (fun x y : S => M.rot.SameCycle x.1 y.1 ∨ y.1 = M.edgeInv x.1) a b) :
    (restrictCM M S hS).IsConnected := by
  have hF : FirstRetCM M.toCombinatorialMap (restrictCM M S hS) (restrictEmb S) := by
    intro d
    have hx : restrictEmb S d ∈ S := ((restrictNum S).symm d).2
    obtain ⟨h0, h1, h2⟩ := retTime_spec M.rot S hx
    refine ⟨retTime M.rot S (restrictEmb S d), h0, ?_, ?_⟩
    · simp [restrictCM, restrictEmb_apply, retMap]
    · intro j hj hjk hmem
      exact h2 j hj hjk ((Set.ext_iff.mp (range_restrictEmb S) _).mp hmem)
  have hpow : ∀ (n : ℕ) (x : Fin (restrictSize S)), ReflTransGen
      (fun x y : Fin (restrictSize S) => y = (restrictCM M S hS).rot x ∨ y = (restrictCM M S hS).rot.symm x ∨
        y = (restrictCM M S hS).edgeInv x ∨ y = (restrictCM M S hS).edgeInv.symm x) x
      (((restrictCM M S hS).rot ^ n) x) := by
    intro n x
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih => exact ih.tail (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))
  have key : ∀ a b : S, (M.rot.SameCycle a.1 b.1 ∨ b.1 = M.edgeInv a.1) → ReflTransGen
      (fun x y : Fin (restrictSize S) => y = (restrictCM M S hS).rot x ∨ y = (restrictCM M S hS).rot.symm x ∨
        y = (restrictCM M S hS).edgeInv x ∨ y = (restrictCM M S hS).edgeInv.symm x)
      (restrictNum S a) (restrictNum S b) := by
    rintro a b (hab | hab)
    · have h1 : (restrictCM M S hS).rot.SameCycle (restrictNum S a) (restrictNum S b) := by
        rw [rcm_sameCycle_iff hF]
        simpa [restrictEmb_apply] using hab
      obtain ⟨n, hn⟩ := h1.exists_nat_pow_eq
      rw [← hn]; exact hpow n _
    · refine ReflTransGen.single (Or.inr (Or.inr (Or.inl ?_)))
      have : b = restrictAlpha M S hS a := Subtype.ext hab
      rw [this]
      simp [restrictCM, Equiv.permCongr_apply]
  intro d e
  have hd : d = restrictNum S ((restrictNum S).symm d) := by simp
  have he : e = restrictNum S ((restrictNum S).symm e) := by simp
  rw [hd, he]
  generalize (restrictNum S).symm d = a
  generalize (restrictNum S).symm e = b
  induction h a b with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (key _ _ hstep)

theorem rtg_symm_of_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

theorem rtg_mono_of {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : ReflTransGen r a b) : ReflTransGen p a b := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- **Connectedness of the restriction of a stage to an edge set**, from the connectedness of the edge set
through shared vertices. -/
theorem stage_restrict_connected {s : KState} (hs : Good s) (D : Set ℕ) (hD : ∀ e ∈ D, e < s.E.length)
    {e₀ : ℕ} (he₀ : e₀ ∈ D)
    (hconn : ∀ e ∈ D, ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧
      ∃ d d', d / 2 = a ∧ d' / 2 = b ∧ s.vt d = s.vt d') e₀ e) :
    (restrictCM (kmap s hs) (dartSet s D) (dartSet_edgeInv hs _)).IsConnected := by
  apply restrictCM_connected
  set rel : dartSet s D → dartSet s D → Prop :=
    fun x y => (kmap s hs).rot.SameCycle x.1 y.1 ∨ y.1 = (kmap s hs).edgeInv x.1 with hrel
  have hsymm : ∀ a b, rel a b → rel b a := by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · refine Or.inr ?_
      rw [h, (kmap s hs).edgeInv_invol]
  have hsame : ∀ x y : dartSet s D, x.1.1 / 2 = y.1.1 / 2 → ReflTransGen rel x y := by
    intro x y hxy
    by_cases hxy' : x.1.1 = y.1.1
    · have : x = y := Subtype.ext (Fin.ext hxy')
      rw [this]
    · refine ReflTransGen.single (Or.inr (Fin.ext ?_))
      show y.1.1 = x.1.1 ^^^ 1
      rcases Nat.even_or_odd' x.1.1 with ⟨k, hk | hk⟩
      · rw [hk, xor1_even]; omega
      · rw [hk, xor1_odd]; omega
  have hlt0 : 2 * e₀ < 2 * s.E.length := by have := hD e₀ he₀; omega
  have hmem0 : (⟨2 * e₀, hlt0⟩ : Fin (2 * s.E.length)) ∈ dartSet s D := by
    show 2 * e₀ / 2 ∈ D
    rw [show 2 * e₀ / 2 = e₀ by omega]; exact he₀
  have key : ∀ e, ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧
      ∃ d d', d / 2 = a ∧ d' / 2 = b ∧ s.vt d = s.vt d') e₀ e →
      ∀ a : dartSet s D, a.1.1 / 2 = e → ReflTransGen rel ⟨⟨2 * e₀, hlt0⟩, hmem0⟩ a := by
    intro e he
    induction he with
    | refl =>
      intro a ha
      exact hsame _ _ (by show 2 * e₀ / 2 = _; rw [ha]; omega)
    | @tail b c _ hstep ih =>
      intro a ha
      obtain ⟨hbD, hcD, d, d', hdb, hdc, hv⟩ := hstep
      have hdlt : d < 2 * s.E.length := by have := hD b hbD; omega
      have hd'lt : d' < 2 * s.E.length := by have := hD c hcD; omega
      have hdm : (⟨d, hdlt⟩ : Fin (2 * s.E.length)) ∈ dartSet s D := by show d / 2 ∈ D; rw [hdb]; exact hbD
      have hd'm : (⟨d', hd'lt⟩ : Fin (2 * s.E.length)) ∈ dartSet s D := by
        show d' / 2 ∈ D; rw [hdc]; exact hcD
      have h1 := ih ⟨⟨d, hdlt⟩, hdm⟩ hdb
      have h2 : rel ⟨⟨d, hdlt⟩, hdm⟩ ⟨⟨d', hd'lt⟩, hd'm⟩ :=
        Or.inl ((Good.vt_eq_iff hs (x := ⟨d, hdlt⟩) (y := ⟨d', hd'lt⟩)).mp hv)
      exact (h1.tail h2).trans (hsame _ _ (by show d' / 2 = _; rw [hdc, ha]))
  intro a b
  have ha := key _ (hconn _ a.2) a rfl
  have hb := key _ (hconn _ b.2) b rfl
  exact (rtg_symm_of_symm hsymm ha).trans hb

/-! ### The edges of a face are connected through shared vertices -/

/-- Two boundary edges of the face `f` of `M_{0,∞}` that share a vertex. -/
def FaceEdgeAdj (ζ : ℕ → Step) (f a b : ℕ) : Prop :=
  (∃ τ, faceSideHalf ζ a τ = some f) ∧ (∃ τ, faceSideHalf ζ b τ = some f) ∧
    ∃ σ σ' v, edgeEnd ζ a σ = some v ∧ edgeEnd ζ b σ' = some v

theorem FaceEdgeAdj.symm {ζ : ℕ → Step} {f a b : ℕ} (h : FaceEdgeAdj ζ f a b) : FaceEdgeAdj ζ f b a := by
  obtain ⟨h1, h2, σ, σ', v, h3, h4⟩ := h
  exact ⟨h2, h1, σ', σ, v, h4, h3⟩

theorem list_rtg_of_consecutive (l : List ℕ) (r : ℕ → ℕ → Prop)
    (hr : ∀ i (hi : i + 1 < l.length), r l[i] l[i + 1]) :
    ∀ n i (hj : i + n < l.length), ReflTransGen r (l[i]'(by omega)) l[i + n] := by
  intro n
  induction n with
  | zero => intro i hj; exact ReflTransGen.refl
  | succ n ih =>
    intro i hj
    exact (ih i (by omega)).tail (hr (i + n) (by omega))

theorem newFace_dart_info {ζ : ℕ → Step} {t x y d : ℕ} (hz : ζ t = Step.face x y)
    (hd : d ∈ faceCycle (newFace (stageN ζ t) x y)) :
    (∃ τ, faceSideHalf ζ (d / 2) τ = some (lamId ζ (t + 1))) ∧
      (∃ σ, edgeEnd ζ (d / 2) σ = some ((stageN ζ (t + 1)).vt d)) ∧
      (∃ σ, edgeEnd ζ (d / 2) σ = some ((stageN ζ (t + 1)).en d)) := by
  have hlt := (good_stageN ζ (t + 1)).inv.wf.face_lt (newFace_mem hz)
  rcases mem_faceCycle.mp hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · have hal : a < (stageN ζ (t + 1)).E.length := hlt a (List.mem_append_left _ ha)
    rw [show 2 * a / 2 = a by omega]
    refine ⟨⟨false, faceSide_newFace ζ hz (by simpa using ha)⟩, ⟨false, ?_⟩, ⟨true, ?_⟩⟩
    · rw [vt_fwd]; exact edgeEnd_tail_eq ζ hal
    · rw [en_fwd]; exact edgeEnd_head_eq ζ hal
  · have hbl : b < (stageN ζ (t + 1)).E.length := hlt b (List.mem_append_right _ hb)
    rw [show (2 * b + 1) / 2 = b by omega]
    refine ⟨⟨true, faceSide_newFace ζ hz (by simpa using hb)⟩, ⟨true, ?_⟩, ⟨false, ?_⟩⟩
    · rw [vt_bwd]; exact edgeEnd_head_eq ζ hbl
    · rw [en_bwd]; exact edgeEnd_tail_eq ζ hbl

/-- **The boundary edges of a face are connected through shared vertices.** -/
theorem face_edges_adj {ζ : ℕ → Step} {f e e' : ℕ} {σ σ' : Bool} (h : faceSideHalf ζ e σ = some f)
    (h' : faceSideHalf ζ e' σ' = some f) : ReflTransGen (FaceEdgeAdj ζ f) e e' := by
  obtain ⟨t, x, y, hz, rfl, hmem⟩ := faceSide_origin ζ h
  obtain ⟨t', x', y', hz', hF', hmem'⟩ := faceSide_origin ζ h'
  have htt : t' = t := by have := lamId_inj ζ hF'; omega
  subst htt
  rw [hz] at hz'
  obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
  set l := faceCycle (newFace (stageN ζ t') x y) with hl
  have hd : (2 * e + if σ then 1 else 0) ∈ l := by
    rw [hl, mem_faceCycle]
    cases σ
    · exact Or.inl ⟨e, by simpa using hmem, by simp⟩
    · exact Or.inr ⟨e, by simpa using hmem, by simp⟩
  have hd' : (2 * e' + if σ' then 1 else 0) ∈ l := by
    rw [hl, mem_faceCycle]
    cases σ'
    · exact Or.inl ⟨e', by simpa using hmem', by simp⟩
    · exact Or.inr ⟨e', by simpa using hmem', by simp⟩
  obtain ⟨a, hwalk⟩ := (good_stageN ζ (t' + 1)).closed l
    (KState.faceCycle_mem_cycles (newFace_mem hz))
  have hcons : ∀ i (hi : i + 1 < (l.map (· / 2)).length),
      FaceEdgeAdj ζ (lamId ζ (t' + 1)) (l.map (· / 2))[i] (l.map (· / 2))[i + 1] := by
    intro i hi
    have hi' : i + 1 < l.length := by simpa using hi
    obtain ⟨h1, -, σ₁, h3⟩ := newFace_dart_info hz (List.getElem_mem (show i < l.length by omega))
    obtain ⟨h1', ⟨σ₂, h2'⟩, -⟩ := newFace_dart_info hz (List.getElem_mem hi')
    have hstep := hwalk.step i hi'
    simp only [List.getElem_map]
    exact ⟨h1, h1', σ₁, σ₂, _, h3, by rw [h2', hstep]⟩
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hd'
  have hei : (l.map (· / 2))[i]'(by simpa using hi) = e := by
    simp only [List.getElem_map, hie]; cases σ
    · simp
    · simp; omega
  have hej : (l.map (· / 2))[j]'(by simpa using hj) = e' := by
    simp only [List.getElem_map, hje]; cases σ'
    · simp
    · simp; omega
  rcases Nat.le_total i j with hij | hij
  · have := list_rtg_of_consecutive (l.map (· / 2)) _ hcons (j - i) i (by simpa using (by omega : i + (j - i) < l.length))
    simp only [show i + (j - i) = j by omega] at this
    rw [hei, hej] at this
    exact this
  · have := list_rtg_of_consecutive (l.map (· / 2)) _ hcons (i - j) j (by simpa using (by omega : j + (i - j) < l.length))
    simp only [show j + (i - j) = i by omega] at this
    rw [hei, hej] at this
    exact rtg_symm_of_symm (fun _ _ hh => hh.symm) this

/-! ### The edge set of the slice is connected -/

/-- Two edges of `D` that share a vertex of `M_{0,∞}`. -/
def SliceAdj (ζ : ℕ → Step) (D : Set ℕ) (a b : ℕ) : Prop :=
  a ∈ D ∧ b ∈ D ∧ ∃ σ σ' v, edgeEnd ζ a σ = some v ∧ edgeEnd ζ b σ' = some v

/-- **The edge set of the slice is connected through shared vertices**: the two segments meet at the
coalescence vertex, the boundary of a face is connected, and every face of the region is joined to a segment by
a chain of region faces (the part of a chain from a seed after its last crossing of the second segment). -/
theorem slice_edges_connected {X : XDPKind} {ζ : ℕ → Step} {x x' : ℕ} {p q : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hJ : RightFacesHalf ζ (Set.range q) ∩ LeftFacesHalf ζ (Set.range q) = ∅) :
    ∀ e ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)),
      ReflTransGen (SliceAdj ζ (sliceDSet ζ p q θ
        (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)))) (p 0) e := by
  set R := RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) with hR
  set D := sliceDSet ζ p q θ R with hD
  have hpD : ∀ t < θ.1, p t ∈ D := fun t ht => Or.inl (Or.inl ⟨t, ht, rfl⟩)
  have hqD : ∀ t < θ.2, q t ∈ D := fun t ht => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  have hfD : ∀ f ∈ R, ∀ e τ, faceSideHalf ζ e τ = some f → e ∈ D := by
    intro f hf e τ he
    refine Or.inr ⟨f, hf, ?_⟩
    cases τ
    · exact Or.inl he
    · exact Or.inr he
  have hpv : ∀ t, ∃ v, edgeEnd ζ (p t) true = some v := fun t => by
    obtain ⟨-, v, -, hv, -⟩ := hp.2.2 t t le_rfl; exact ⟨v, hv⟩
  have hqv : ∀ t, ∃ v, edgeEnd ζ (q t) true = some v := fun t => by
    obtain ⟨-, v, -, hv, -⟩ := hq.2.2 t t le_rfl; exact ⟨v, hv⟩
  have h1 : ∀ t < θ.1, ReflTransGen (SliceAdj ζ D) (p 0) (p t) := by
    intro t ht
    induction t with
    | zero => exact ReflTransGen.refl
    | succ t ih =>
      obtain ⟨v, hv⟩ := hpv t
      exact (ih (by omega)).tail ⟨hpD t (by omega), hpD _ ht, true, false, v, hv, by rw [← (hp.2.1 t).2]; exact hv⟩
  have h2 : ∀ n t, t + n + 1 = θ.2 → ReflTransGen (SliceAdj ζ D) (p 0) (q t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      obtain ⟨v, hv⟩ := hpv (θ.1 - 1)
      refine (h1 (θ.1 - 1) (by omega)).tail ⟨hpD _ (by omega), hqD t (by omega), true, true, v, hv, ?_⟩
      have e1 := (hp.2.1 (θ.1 - 1)).2
      have e2 := (hq.2.1 t).2
      have e3 := hθ 0
      rw [show θ.1 - 1 + 1 = 0 + θ.1 by omega] at e1
      rw [show t + 1 = 0 + θ.2 by omega] at e2
      rw [e2, ← e3, ← e1]; exact hv
    | succ n ih =>
      intro t ht
      obtain ⟨v, hv⟩ := hqv t
      exact (ih (t + 1) (by omega)).tail ⟨hqD _ (by omega), hqD t (by omega), false, true, v,
        by rw [← (hq.2.1 t).2]; exact hv, hv⟩
  have h2' : ∀ t < θ.2, ReflTransGen (SliceAdj ζ D) (p 0) (q t) := fun t ht =>
    h2 (θ.2 - 1 - t) t (by omega)
  have hmono : ∀ f ∈ R, ∀ a b, FaceEdgeAdj ζ f a b → SliceAdj ζ D a b := by
    rintro f hf a b ⟨⟨τ, ha⟩, ⟨τ', hb⟩, hv⟩
    exact ⟨hfD f hf a τ ha, hfD f hf b τ' hb, hv⟩
  -- the faces of the region
  have h3 : ∀ f ∈ R, ∃ e0 τ, faceSideHalf ζ e0 τ = some f ∧ ReflTransGen (SliceAdj ζ D) (p 0) e0 := by
    rintro f ⟨⟨e₁, ⟨s₁, rfl⟩, f₁, hf₁, hr₁⟩, hfL⟩
    have claim : ∀ c, ReflTransGen (fun x y => FaceAdjHalf ζ (Set.range p) x y ∨
        FaceAdjHalf ζ (Set.range p) y x) f₁ c → c ∈ LeftFacesHalf ζ (Set.range q) →
        ∃ e0 τ, faceSideHalf ζ e0 τ = some c ∧ ReflTransGen (SliceAdj ζ D) (p 0) e0 := by
      intro c hc
      induction hc with
      | refl =>
        intro hL
        by_cases hs : s₁ < θ.1
        · exact ⟨p s₁, true, hf₁, h1 s₁ hs⟩
        · exfalso
          have e1 := hθ (s₁ - θ.1)
          rw [show s₁ - θ.1 + θ.1 = s₁ by omega] at e1
          have : f₁ ∈ RightFacesHalf ζ (Set.range q) ∩ LeftFacesHalf ζ (Set.range q) :=
            ⟨⟨q (s₁ - θ.1 + θ.2), ⟨_, rfl⟩, f₁, by rw [← e1]; exact hf₁, ReflTransGen.refl⟩, hL⟩
          rw [hJ] at this
          exact this
      | @tail b c hab hstep ih =>
        intro hL
        have key : ∀ e τ, e ∉ Set.range p → faceSideHalf ζ e τ = some c →
            faceSideHalf ζ e (!τ) = some b →
            (FaceAdjHalf ζ (Set.range q) c b ∨ FaceAdjHalf ζ (Set.range q) b c ∨ e ∈ Set.range q) →
            ∃ e0 τ, faceSideHalf ζ e0 τ = some c ∧ ReflTransGen (SliceAdj ζ D) (p 0) e0 := by
          intro e τ hep hc' hb' hadj
          by_cases heq : e ∈ Set.range q
          · obtain ⟨t, rfl⟩ := heq
            have ht : t < θ.2 := by
              by_contra hh
              apply hep
              have e1 := hθ (t - θ.2)
              rw [show t - θ.2 + θ.2 = t by omega] at e1
              exact ⟨_, e1⟩
            exact ⟨q t, τ, hc', h2' t ht⟩
          · have hbL : b ∈ LeftFacesHalf ζ (Set.range q) := by
              obtain ⟨e₂, he₂, f₂, hf₂, hr₂⟩ := hL
              refine ⟨e₂, he₂, f₂, hf₂, hr₂.tail ?_⟩
              rcases hadj with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h heq
            obtain ⟨e0, τ0, he0, hrt⟩ := ih hbL
            have hbR : b ∈ R := ⟨⟨p s₁, ⟨_, rfl⟩, f₁, hf₁, hab⟩, hbL⟩
            have hface := face_edges_adj he0 hb'
            exact ⟨e, τ, hc', hrt.trans (rtg_mono_of (hmono b hbR) hface)⟩
        rcases hstep with ⟨e, hep, hl, hr⟩ | ⟨e, hep, hl, hr⟩
        · -- left face `b`, right face `c`
          refine key e true hep hr hl ?_
          by_cases heq : e ∈ Set.range q
          · exact Or.inr (Or.inr heq)
          · exact Or.inr (Or.inl ⟨e, heq, hl, hr⟩)
        · -- left face `c`, right face `b`
          refine key e false hep hl hr ?_
          by_cases heq : e ∈ Set.range q
          · exact Or.inr (Or.inr heq)
          · exact Or.inl ⟨e, heq, hl, hr⟩
    exact claim f hr₁ hfL
  rintro e ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨f, hf, he⟩)
  · exact h1 t ht
  · exact h2' t ht
  · obtain ⟨e0, τ0, he0, hrt⟩ := h3 f hf
    rcases he with he | he
    · exact hrt.trans (rtg_mono_of (hmono f hf) (face_edges_adj he0 he))
    · exact hrt.trans (rtg_mono_of (hmono f hf) (face_edges_adj he0 he))

/-- **Clause (d) of `SliceRestrData`**: the restriction of any stage containing the edge set of the slice is
connected. -/
theorem slice_restrict_connected {X : XDPKind} {ζ : ℕ → Step} {x x' : ℕ} {p q : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hJ : RightFacesHalf ζ (Set.range q) ∩ LeftFacesHalf ζ (Set.range q) = ∅) (k₀ : ℕ)
    (hD : ∀ e ∈ sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)),
      e < (stageN ζ k₀).E.length) :
    (restrictCM (kmap (stageN ζ k₀) (good_stageN ζ k₀)) (dartSet (stageN ζ k₀)
      (sliceDSet ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q))))
      (dartSet_edgeInv (good_stageN ζ k₀) _)).IsConnected := by
  refine stage_restrict_connected (good_stageN ζ k₀) _ hD (e₀ := p 0)
    (Or.inl (Or.inl ⟨0, by omega, rfl⟩)) (fun e he => ?_)
  refine rtg_mono_of ?_ (slice_edges_connected hp hq hθ hpos hJ e he)
  rintro a b ⟨ha, hb, σ, σ', v, h1, h2⟩
  refine ⟨ha, hb, 2 * a + (if σ then 1 else 0), 2 * b + (if σ' then 1 else 0), ?_, ?_, ?_⟩
  · cases σ <;> simp <;> omega
  · cases σ' <;> simp <;> omega
  · have hva : (stageN ζ k₀).vt (2 * a + (if σ then 1 else 0)) = v := by
      cases σ
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [vt_fwd]; exact Option.some.inj ((edgeEnd_tail_eq ζ (hD a ha)).symm.trans h1)
      · simp only [ite_true]
        rw [vt_bwd]; exact Option.some.inj ((edgeEnd_head_eq ζ (hD a ha)).symm.trans h1)
    have hvb : (stageN ζ k₀).vt (2 * b + (if σ' then 1 else 0)) = v := by
      cases σ'
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [vt_fwd]; exact Option.some.inj ((edgeEnd_tail_eq ζ (hD b hb)).symm.trans h2)
      · simp only [ite_true]
        rw [vt_bwd]; exact Option.some.inj ((edgeEnd_head_eq ζ (hD b hb)).symm.trans h2)
    rw [hva, hvb]

/-- **Clause (d) of `SliceRestrData`, almost surely.** -/
theorem ae_slice_restrict_connected (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∀ (k₀ : ℕ)
      (_ : ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
        LeftFacesHalf (shiftSeq ξ 0) (Set.range q)), e < (stageN (shiftSeq ξ 0) k₀).E.length),
      (restrictCM (kmap (stageN (shiftSeq ξ 0) k₀) (good_stageN (shiftSeq ξ 0) k₀))
        (dartSet (stageN (shiftSeq ξ 0) k₀) (sliceDSet (shiftSeq ξ 0) p q θ
          (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q))))
        (dartSet_edgeInv (good_stageN (shiftSeq ξ 0) k₀) _)).IsConnected := by
  filter_upwards [ae_root_mem_sliceDSet W X left, ae_rightFaces_inter_leftFaces_empty W X left]
    with ξ hroot hJ k p q θ hp hq hθ k₀ hD
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  exact slice_restrict_connected hpq.1 hqq.1 (coalescence_spec hθ).1 (hroot k p q θ hp hq hθ).1
    (hJ k q hq) k₀ hD

end BipolarBusemann.Internal.Section4

end
