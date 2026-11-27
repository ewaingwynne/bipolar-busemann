module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodFamily
public import BipolarBusemann.Internal.CutGlue.SeamGeodSeam

/-!
# Directed paths from a vertex `x`, extended by a path from the source (packet G3, part 2)

For a bipolar map `M`, a vertex `x` and a directed path `Lx` from the source `s` to `x`, the family
`ExtFam Lx F` of paths `Lx ++ g`, `g ∈ F`, is a `SpliceFamily` when `F` is either the set of all
directed paths from `x` to the sink (`PathsTo`) or the set of XDP geodesics from `x` to the sink
(`GeodTo`).  This is the "extension trick" of the design note: the forced prefix `Lx` makes the
source-sink machinery of `CutGlue` applicable to paths starting at `x`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-! ### Directed paths in an acyclic map are simple -/

theorem isSimplePath_of_dartPath (hB : IsBipolar M) {P : List (Fin N)} (hP : IsDartPath M P) :
    IsSimplePath M P := by
  have hm := hB.noMissing
  set g : MapVertex M → ℕ := fun v =>
    Set.ncard {w | w = v ∨ Relation.TransGen M.directedStep w v} with hg
  have hfin : ∀ v, {w : MapVertex M | w = v ∨ Relation.TransGen M.directedStep w v}.Finite :=
    fun v => Set.toFinite _
  have hstep : ∀ u v, M.directedStep u v → g u < g v := by
    intro u v huv
    apply Set.ncard_lt_ncard _ (hfin v)
    refine ⟨?_, fun hsub => ?_⟩
    · intro w hw
      rcases hw with rfl | hw
      · exact Or.inr (Relation.TransGen.single huv)
      · exact Or.inr (Relation.TransGen.tail hw huv)
    · have hv : v ∈ {w : MapVertex M | w = v ∨ Relation.TransGen M.directedStep w v} := Or.inl rfl
      rcases hsub hv with h | h
      · subst h
        exact hB.acyclic v (Relation.TransGen.single huv)
      · exact hB.acyclic v (Relation.TransGen.tail h huv)
  have hlt : ∀ a ∈ P, (fun v => (((g v : ℕ) : ℕ∞) : WithBot ℕ∞)) (dartTailVertex M a) <
      (fun v => (((g v : ℕ) : ℕ∞) : WithBot ℕ∞)) (dartHeadVertex M a) := by
    intro a ha
    have := hstep _ _ (FaceShape.step_of_tail hm (hP.1 a ha).2)
    beta_reduce
    exact_mod_cast this
  have hch := vsList_chain_lt (f := fun v => (((g v : ℕ) : ℕ∞) : WithBot ℕ∞)) hP.2 hlt
  have hp := List.isChain_iff_pairwise.mp hch
  exact ⟨hP, List.Nodup.of_map _ hp.nodup⟩

theorem isSimplePath_of_dartPathFromTo (hB : IsBipolar M) {s t : MapVertex M} {P : List (Fin N)}
    (hP : IsDartPathFromTo M s t P) : IsSimplePath M P :=
  isSimplePath_of_dartPath hB hP.1

theorem isSSPath_of_dartPathFromTo (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {P : List (Fin N)} (hP : IsDartPathFromTo M s t P) : IsSSPath M P :=
  ⟨s, t, hs, ht, hP, isSimplePath_of_dartPathFromTo hB hP⟩

/-! ### The families -/

/-- All directed dart paths from `x` to `t`. -/
def PathsTo (M : DirectedMapWithMissing (Fin N)) (x t : MapVertex M) : Set (List (Fin N)) :=
  {g | IsDartPathFromTo M x t g}

/-- The XDP geodesics from `x` to `t`: directed dart paths of length `X.dist x t`. -/
def GeodTo (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (x t : MapVertex M) :
    Set (List (Fin N)) :=
  {g | IsDartGeodesic M X x t g}

/-- The paths `Lx ++ g` with `g ∈ F`. -/
def ExtFam (Lx : List (Fin N)) (F : Set (List (Fin N))) : Set (List (Fin N)) :=
  {P | ∃ g ∈ F, P = Lx ++ g}

/-- A family of directed paths from `x` to `t`, finite and closed under splicing at a common
vertex. -/
structure FromFam (M : DirectedMapWithMissing (Fin N)) (x t : MapVertex M)
    (F : Set (List (Fin N))) : Prop where
  finite : F.Finite
  path : ∀ g ∈ F, IsDartPathFromTo M x t g
  splice : ∀ {a B a' B' : List (Fin N)} {p q : Fin N}, a ++ p :: B ∈ F → a' ++ q :: B' ∈ F →
    dartTailVertex M p = dartTailVertex M q → a ++ q :: B' ∈ F

theorem pathsTo_finite (hB : IsBipolar M) (x t : MapVertex M) : (PathsTo M x t).Finite := by
  refine (List.finite_length_le (Fin N) N).subset fun g hg => ?_
  have := IsSimplePath.nodup (isSimplePath_of_dartPathFromTo hB hg)
  simpa using this.length_le_card

theorem fromFam_pathsTo (hB : IsBipolar M) (x t : MapVertex M) : FromFam M x t (PathsTo M x t) where
  finite := pathsTo_finite hB x t
  path _ h := h
  splice := by
    intro a B a' B' p q hP hQ htail
    have h1 := (isDartPathFromTo_append_iff x t a (p :: B)).mp hP
    have h2 := (isDartPathFromTo_append_iff x t a' (q :: B')).mp hQ
    obtain ⟨v, hv1, hv2⟩ := h1
    obtain ⟨v', hv1', hv2'⟩ := h2
    have e1 : v = dartTailVertex M p := (hv2.2.1 p (by simp)).symm
    have e2 : v' = dartTailVertex M q := (hv2'.2.1 q (by simp)).symm
    refine (isDartPathFromTo_append_iff x t a (q :: B')).mpr ⟨v, hv1, ?_⟩
    rw [e1, htail, ← e2]
    exact hv2'

/-- Prefix/suffix split of a geodesic between arbitrary vertices. -/
theorem dartGeodesic_split {X : XDPKind} {s t : MapVertex M} {A C : List (Fin N)}
    (hg : IsDartGeodesic M X s t (A ++ C)) :
    ∃ v, IsDartGeodesic M X s v A ∧ IsDartGeodesic M X v t C := by
  obtain ⟨hp, hd⟩ := hg
  have hp' := hp
  rw [isDartPathFromTo_append_iff] at hp'
  obtain ⟨v, h1, h2⟩ := hp'
  obtain ⟨p1, hp1⟩ := exists_path_of_dartPath _ _ _ h1
  obtain ⟨p2, hp2⟩ := exists_path_of_dartPath _ _ _ h2
  have hext : ExtremalPath X (p1.comp p2) := by
    rw [← dist_eq_iff_extremal, Quiver.Path.length_comp, hp1, hp2, ← List.length_append]
    exact hd
  obtain ⟨e1, e2⟩ := extremalPath_comp X hext
  exact ⟨v, ⟨h1, by rw [← hp1]; exact (dist_eq_iff_extremal X p1).mpr e1⟩,
    ⟨h2, by rw [← hp2]; exact (dist_eq_iff_extremal X p2).mpr e2⟩⟩

theorem geodTo_finite (hB : IsBipolar M) (X : XDPKind) (x t : MapVertex M) :
    (GeodTo M X x t).Finite :=
  (pathsTo_finite hB x t).subset fun _ hg => hg.1

/-- The distance from `x` to the tail of the `i`-th dart of a geodesic is `i`. -/
theorem geodTo_dist_tail {X : XDPKind} {x t : MapVertex M} {a B : List (Fin N)} {p : Fin N}
    (hg : a ++ p :: B ∈ GeodTo M X x t) :
    X.dist x (dartTailVertex M p) = (((a.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨v, h1, h2⟩ := dartGeodesic_split hg
  have : v = dartTailVertex M p := (h2.1.2.1 p (by simp)).symm
  subst this
  exact h1.2

theorem fromFam_geodTo (hB : IsBipolar M) (X : XDPKind) (x t : MapVertex M) :
    FromFam M x t (GeodTo M X x t) where
  finite := geodTo_finite hB X x t
  path _ h := h.1
  splice := by
    intro a B a' B' p q hP hQ htail
    have hlen : a.length = a'.length := by
      have h1 := geodTo_dist_tail hP
      have h2 := geodTo_dist_tail hQ
      rw [htail] at h1
      exact dnat_inj (h1.symm.trans h2)
    obtain ⟨v, h1, h2⟩ := dartGeodesic_split hP
    obtain ⟨v', h1', h2'⟩ := dartGeodesic_split hQ
    have e1 : v = dartTailVertex M p := (h2.1.2.1 p (by simp)).symm
    have e2 : v' = dartTailVertex M q := (h2'.1.2.1 q (by simp)).symm
    have hvv : v = v' := by rw [e1, e2, htail]
    subst hvv
    refine ⟨(isDartPathFromTo_append_iff x t a (q :: B')).mpr ⟨v, h1.1, h2'.1⟩, ?_⟩
    rw [hQ.2, List.length_append, List.length_append, hlen]

/-! ### The extended family is a splice family -/

theorem tail_inj_of_ssPath (hB : IsBipolar M) {Q : List (Fin N)} (hQ : IsSSPath M Q) {p q : Fin N}
    (hp : p ∈ Q) (hq : q ∈ Q) (h : dartTailVertex M p = dartTailVertex M q) : p = q := by
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup hB hQ
  exact hC.tail_inj hp hq h

theorem decomp_ext {Lx g A B : List (Fin N)} {p : Fin N} (h : Lx ++ g = A ++ p :: B)
    (hp : p ∉ Lx) : ∃ a, A = Lx ++ a ∧ g = a ++ p :: B := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1, h2⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons d c'' =>
      exfalso
      have hd : p = d := (List.cons.inj h2).1
      apply hp
      rw [hd, h1]
      simp

theorem spliceFamily_ext (hB : IsBipolar M) {s x t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) {Lx : List (Fin N)} (hLx : IsDartPathFromTo M s x Lx)
    {F : Set (List (Fin N))} (hF : FromFam M x t F) : SpliceFamily M (ExtFam Lx F) where
  finite := by
    have : ExtFam Lx F = (fun g => Lx ++ g) '' F := by
      ext P; simp [ExtFam, eq_comm]
    rw [this]; exact hF.finite.image _
  ssPath := by
    rintro P ⟨g, hg, rfl⟩
    exact isSSPath_of_dartPathFromTo hB hs ht
      ((isDartPathFromTo_append_iff s t Lx g).mpr ⟨x, hLx, hF.path g hg⟩)
  splice := by
    intro A B A' B' p q hP hQ htail
    obtain ⟨g, hg, hPe⟩ := hP
    obtain ⟨g', hg', hQe⟩ := hQ
    have hQss : IsSSPath M (Lx ++ g') :=
      isSSPath_of_dartPathFromTo hB hs ht
        ((isDartPathFromTo_append_iff s t Lx g').mpr ⟨x, hLx, hF.path g' hg'⟩)
    by_cases hqL : q ∈ Lx
    · left; rw [hPe]; simp [hqL]
    obtain ⟨a', hA', hg'e⟩ := decomp_ext hQe.symm hqL
    by_cases hpL : p ∈ Lx
    · left
      have hpQ : p ∈ Lx ++ g' := by simp [hpL]
      have hqQ : q ∈ Lx ++ g' := by rw [← hQe]; simp
      have := tail_inj_of_ssPath hB hQss hpQ hqQ htail
      rw [← this]; simp
    obtain ⟨a, hA, hge⟩ := decomp_ext hPe.symm hpL
    right
    refine ⟨a ++ q :: B', hF.splice (by rw [← hge]; exact hg) (by rw [← hg'e]; exact hg') htail, ?_⟩
    rw [hA]; simp

end FinGeod

end BipolarBusemann

end
