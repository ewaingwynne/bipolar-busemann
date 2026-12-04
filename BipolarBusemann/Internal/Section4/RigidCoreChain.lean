module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportFinal
public import BipolarBusemann.Internal.Section4.BallDetGlueSpec

/-!
# Rigidity core (packet RIGID-CORE), part 1: transport of first-return chains

Dart-level tools for the transport of the outer-face walk of a side restriction along a
`RestrPartIso`:

* `ksub_stageNext_inj`: the first return of a restriction is injective;
* `SideHasOut s D c`: the vertex of the dart `c` carries a present forward dart of `D` (an
  intrinsic notion of the
  restriction: the rotation orbit of `c` contains an even non-missing dart);
  `sideHasOut_transport`: it is
  preserved, in both directions, by a `RestrSpec`;
* `chain_transport_idx`: two chains of a deterministic step relation that start at corresponding
  darts, whose
  steps are transported by `f`, and whose last elements are the only marked ones, correspond
  under `f`;
* `ArcR`, `ArcL`: the stage facts of an arc `B` of the outer face of the side restriction,
  walked backwards
  (right side) or forwards (left side) from an anchor dart; `arcR_transport`, `arcL_transport`:
  two arcs with
  corresponding anchors correspond, `B' = B.map f`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.LocalLimit.Ball

/-- The first return of a restriction is injective. -/
theorem ksub_stageNext_inj {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A)
    {y y' z : ℕ} (hy : y < 2 * s.E.length ∧ y / 2 ∈ D) (hy' : y' < 2 * s.E.length ∧ y' / 2 ∈ D)
    (h : StageNext s D y z) (h' : StageNext s D y' z) : y = y' := by
  have e1 : (K.e (K.e.symm ⟨y, hy⟩)).1 = y := by simp
  have e2 : (K.e (K.e.symm ⟨y', hy'⟩)).1 = y' := by simp
  have h1 := K.stageNext (K.e.symm ⟨y, hy⟩)
  have h2 := K.stageNext (K.e.symm ⟨y', hy'⟩)
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (K.e (A.rot (K.e.symm ⟨y, hy⟩))).1 = (K.e (A.rot (K.e.symm ⟨y', hy'⟩))).1 :=
    (h1.unique h).trans (h2.unique h').symm
  have h4 := A.rot.injective (K.e.injective (Subtype.ext h3))
  have h5 := congrArg (fun u => (K.e u).1) h4
  simp only [e1, e2] at h5
  exact h5

/-- The vertex of the dart `c` carries a present forward dart of the restriction to `D`. -/
def SideHasOut (s : KState) (D : Set ℕ) (c : ℕ) : Prop :=
  ∃ y, Relation.ReflTransGen (StageNext s D) c y ∧ y % 2 = 0 ∧
    ¬ ((s.E[y / 2]?.map ERec.missing) = some true)

theorem sideReachId_rtg {s : KState} {D X : Set ℕ} {ρ j c y : ℕ} (hc : SideReachId s D X ρ j c)
    (h : Relation.ReflTransGen (StageNext s D) c y) : SideReachId s D X ρ j y := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact ih.next hstep

/-- **`SideHasOut` is preserved by a partial isomorphism**, in both directions. -/
theorem sideHasOut_transport {R : ℕ} {s s' : KState} {D D' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {c : ℕ} (hc : SideReachId s D ∅ ρ R c) :
    SideHasOut s D c ↔ SideHasOut s' D' (f c) := by
  constructor
  · rintro ⟨y, hy, hpar, hmiss⟩
    have hyR := sideReachId_rtg hc hy
    refine ⟨f y, ?_, ?_, ?_⟩
    · clear hpar hmiss hyR
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | tail h1 hstep ih =>
        exact ih.tail (hf.next _ (sideReachId_rtg hc h1) _ hstep)
    · rw [hf.par y hyR (by simpa using hmiss)]; exact hpar
    · have := hf.miss y hyR
      simp only [Set.mem_empty_iff_false, false_or] at this
      rw [this]; exact hmiss
  · rintro ⟨y', hy', hpar, hmiss⟩
    have key : ∃ y, Relation.ReflTransGen (StageNext s D) c y ∧ f y = y' := by
      clear hpar hmiss
      induction hy' with
      | refl => exact ⟨c, Relation.ReflTransGen.refl, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨y, hy, rfl⟩ := ih
        have hyR := sideReachId_rtg hc hy
        obtain ⟨z, hz⟩ := hyR.exists_next
        exact ⟨z, hy.tail hz, (hf.next _ hyR _ hz).unique hstep⟩
    obtain ⟨y, hy, rfl⟩ := key
    have hyR := sideReachId_rtg hc hy
    have hm := hf.miss y hyR
    simp only [Set.mem_empty_iff_false, false_or] at hm
    have hmiss' : ¬ ((s.E[y / 2]?.map ERec.missing) = some true) := fun h => hmiss (hm.2 h)
    refine ⟨y, hy, ?_, hmiss'⟩
    rw [← hf.par y hyR (by simpa using hmiss')]; exact hpar

/-- **Transport of a chain.**  Two chains `a, L[0], L[1], …` and `f a, L'[0], L'[1], …` of step
relations `S`,
`S'` (the second one deterministic), such that `f` carries the steps of the first to steps of
the second and
the marked elements of each list are exactly the last ones, correspond: `L' = L.map f`. -/
theorem chain_transport_idx {S S' : ℕ → ℕ → Prop} {Mk Mk' : ℕ → Prop} {f : ℕ → ℕ}
    (hdet : ∀ x y y', S' x y → S' x y' → y = y') {a : ℕ} {L L' : List ℕ}
    (h0 : ∀ h : 0 < L.length, S a L[0]) (hstep : ∀ i (h : i + 1 < L.length), S L[i] L[i + 1])
    (h0' : ∀ h : 0 < L'.length, S' (f a) L'[0])
    (hstep' : ∀ i (h : i + 1 < L'.length), S' L'[i] L'[i + 1])
    (htr : ∀ x y, (x = a ∨ x ∈ L) → y ∈ L → S x y → S' (f x) (f y))
    (hmk : ∀ x ∈ L, Mk x ↔ Mk' (f x)) (hL : L ≠ []) (hL' : L' ≠ [])
    (hlast : ∀ i (h : i < L.length), Mk L[i] ↔ i + 1 = L.length)
    (hlast' : ∀ i (h : i < L'.length), Mk' L'[i] ↔ i + 1 = L'.length) : L' = L.map f := by
  have key : ∀ i (h : i < L.length) (h' : i < L'.length), L'[i] = f L[i] := by
    intro i
    induction i with
    | zero =>
      intro h h'
      exact hdet _ _ _ (h0' h') (htr _ _ (Or.inl rfl) (List.getElem_mem h) (h0 h))
    | succ i ih =>
      intro h h'
      have e := ih (by omega) (by omega)
      have h1 := hstep' i h'
      rw [e] at h1
      exact hdet _ _ _ h1 (htr _ _ (Or.inr (List.getElem_mem _)) (List.getElem_mem h) (hstep i h))
  have hn : 0 < L.length := List.length_pos_iff.mpr hL
  have hn' : 0 < L'.length := List.length_pos_iff.mpr hL'
  have hlen : L'.length = L.length := by
    rcases lt_trichotomy L.length L'.length with hlt | heq | hgt
    · have h1 : Mk L[L.length - 1] := (hlast _ (by omega)).2 (by omega)
      have h2 := (hmk _ (List.getElem_mem _)).1 h1
      rw [← key (L.length - 1) (by omega) (by omega)] at h2
      have := (hlast' _ (by omega)).1 h2
      omega
    · exact heq.symm
    · have h1 : Mk' L'[L'.length - 1] := (hlast' _ (by omega)).2 (by omega)
      rw [key (L'.length - 1) (by omega) (by omega)] at h1
      have h2 := (hmk _ (List.getElem_mem _)).2 h1
      have := (hlast _ (by omega)).1 h2
      omega
  refine List.ext_getElem (by simpa using hlen) fun i h1 h2 => ?_
  rw [List.getElem_map]
  exact key i (by simpa using h2) h1

/-- The stage facts of an arc `B` of the outer face of the restriction to `D` (right side):
walking the outer
face backwards from the anchor `a` one meets the darts of `B` in reverse order, and the first
dart of `B` is the
only one whose start carries a present forward dart of `D`. -/
structure ArcR (s : KState) (D : Set ℕ) (a : ℕ) (B : List ℕ) : Prop where
  ne : B ≠ []
  anchor : StageNext s D a (B.getLast ne ^^^ 1)
  step : ∀ i (h : i + 1 < B.length), StageNext s D B[i + 1] (B[i] ^^^ 1)
  out : ∀ i (h : i < B.length), SideHasOut s D B[i] ↔ i = 0

/-- The stage facts of an arc `B` of the outer face of the restriction to `D` (left side):
walking the outer
face forwards from the anchor `a` one meets the darts of `B` in order, and the last dart of `B`
is the only one
whose end carries a present forward dart of `D`. -/
structure ArcL (s : KState) (D : Set ℕ) (a : ℕ) (B : List ℕ) : Prop where
  ne : B ≠ []
  mem : ∀ b ∈ B, b < 2 * s.E.length ∧ b / 2 ∈ D
  anchor : StageNext s D (B.head ne) (a ^^^ 1)
  step : ∀ i (h : i + 1 < B.length), StageNext s D B[i + 1] (B[i] ^^^ 1)
  out : ∀ i (h : i < B.length), SideHasOut s D (B[i] ^^^ 1) ↔ i + 1 = B.length

theorem xor1_inj {a b : ℕ} (h : a ^^^ 1 = b ^^^ 1) : a = b := by
  have := congrArg (· ^^^ 1) h
  simpa [xor1_xor1] using this

/-- **Transport of an arc, right side.** -/
theorem arcR_transport {R : ℕ} {s s' : KState} {D D' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {a : ℕ} {B B' : List ℕ} (hA : ArcR s D a B)
    (hA' : ArcR s' D' (f a) B') (haR : SideReachId s D ∅ ρ R a)
    (hBR : ∀ b ∈ B, SideReachId s D ∅ ρ R b) : B' = B.map f := by
  have hrev : B'.reverse = B.reverse.map f := by
    refine chain_transport_idx (S := fun x y => StageNext s D x (y ^^^ 1))
      (S' := fun x y => StageNext s' D' x (y ^^^ 1)) (Mk := SideHasOut s D)
      (Mk' := SideHasOut s' D') (a := a)
      (fun x y y' h h' => xor1_inj (h.unique h')) ?_ ?_ ?_ ?_ ?_ ?_ (by simpa using hA.ne)
      (by simpa using hA'.ne) ?_ ?_
    · intro h
      have := hA.anchor
      rw [List.getLast_eq_getElem] at this
      rw [List.getElem_reverse]
      simpa using this
    · intro i h
      have hl : i + 1 < B.length := by simpa using h
      have := hA.step (B.length - 1 - (i + 1)) (by omega)
      rw [List.getElem_reverse, List.getElem_reverse]
      convert this using 2
      · simp only [List.length_reverse] at h ⊢; omega
    · intro h
      have := hA'.anchor
      rw [List.getLast_eq_getElem] at this
      rw [List.getElem_reverse]
      simpa using this
    · intro i h
      have hl : i + 1 < B'.length := by simpa using h
      have := hA'.step (B'.length - 1 - (i + 1)) (by omega)
      rw [List.getElem_reverse, List.getElem_reverse]
      convert this using 2
      · simp only [List.length_reverse] at h ⊢; omega
    · intro x y hx hy hS
      have hxR : SideReachId s D ∅ ρ R x := by
        rcases hx with rfl | hx
        · exact haR
        · exact hBR x (List.mem_reverse.mp hx)
      have hyR := hBR y (List.mem_reverse.mp hy)
      have := hf.next x hxR _ hS
      have e : f (y ^^^ 1) = f y ^^^ 1 := hf.inv y hyR
      rw [e] at this
      exact this
    · intro x hx
      exact sideHasOut_transport hf (hBR x (List.mem_reverse.mp hx))
    · intro i h
      have hl : i < B.length := by simpa using h
      rw [List.getElem_reverse, hA.out]
      simp only [List.length_reverse]; omega
    · intro i h
      have hl : i < B'.length := by simpa using h
      rw [List.getElem_reverse, hA'.out]
      simp only [List.length_reverse]; omega
  have := congrArg List.reverse hrev
  simpa [List.map_reverse] using this

/-- **Transport of an arc, left side.** -/
theorem arcL_transport {R : ℕ} {s s' : KState} {D D' : Set ℕ} {ρ ρ' N' : ℕ} {f : ℕ → ℕ} {A' :
RFMap N'}
    (K' : KSub s' D' ∅ ρ' A')
    (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {a : ℕ} {B B' : List ℕ} (hA : ArcL s D a B)
    (hA' : ArcL s' D' (f a) B') (haR : SideReachId s D ∅ ρ R a)
    (hBR : ∀ b ∈ B, SideReachId s D ∅ ρ R b ∧ SideReachId s D ∅ ρ R (b ^^^ 1)) : B' = B.map f := by
  refine chain_transport_idx
    (S := fun x y => (y < 2 * s.E.length ∧ y / 2 ∈ D) ∧ StageNext s D y (x ^^^ 1))
    (S' := fun x y => (y < 2 * s'.E.length ∧ y / 2 ∈ D') ∧ StageNext s' D' y (x ^^^ 1))
    (Mk := fun x => SideHasOut s D (x ^^^ 1)) (Mk' := fun x => SideHasOut s' D' (x ^^^ 1))
    (a := a) (fun x y y' h h' => ksub_stageNext_inj K' h.1 h'.1 h.2 h'.2) ?_ ?_ ?_ ?_ ?_ ?_
    hA.ne hA'.ne
    hA.out hA'.out
  · intro h
    have := hA.anchor
    rw [List.head_eq_getElem] at this
    exact ⟨hA.mem _ (List.getElem_mem _), this⟩
  · intro i h
    exact ⟨hA.mem _ (List.getElem_mem _), hA.step i h⟩
  · intro h
    have := hA'.anchor
    rw [List.head_eq_getElem] at this
    exact ⟨hA'.mem _ (List.getElem_mem _), this⟩
  · intro i h
    exact ⟨hA'.mem _ (List.getElem_mem _), hA'.step i h⟩
  · intro x y hx hy hS
    have hxR : SideReachId s D ∅ ρ R x := by
      rcases hx with rfl | hx
      · exact haR
      · exact (hBR x hx).1
    have hyR := (hBR y hy).1
    refine ⟨hf.mem y hyR, ?_⟩
    have := hf.next y hyR _ hS.2
    rw [hf.inv x hxR] at this
    exact this
  · intro x hx
    have := sideHasOut_transport hf (hBR x hx).2
    rw [hf.inv x (hBR x hx).1] at this
    exact this

end BipolarBusemann.Internal.Section4

end
