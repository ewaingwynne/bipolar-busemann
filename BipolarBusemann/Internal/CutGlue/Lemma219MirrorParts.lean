/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.Lemma219MirrorSide
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Frozen.Geodesic.IsLeftPart
public import BipolarBusemann.Frozen.Geodesic.IsRightPart
public import BipolarBusemann.Frozen.Geodesic.IsLeftPartOfRightmost
public import BipolarBusemann.Frozen.Geodesic.IsRightPartOfRightmost
public import BipolarBusemann.Frozen.Geodesic.leftPart_opt
public import BipolarBusemann.Frozen.Geodesic.rightPart_opt
public import BipolarBusemann.Frozen.Geodesic.leftPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.rightPartOfRightmost_opt
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Frozen.Maps.MAll

/-!
# The mirror exchanges the parts of the leftmost and rightmost geodesics (packet CG12, part 3)

* `isRestriction_mirror`: the mirror of a restriction is a restriction of the mirror;
* `mirrorAll : MAll → MAll`, an involution;
* `PartOf`: the common shape of the four part predicates `IsLeftPart`, `IsRightPart`,
  `IsLeftPartOfRightmost`, `IsRightPartOfRightmost`; `partOf_mirror_iff`;
* `leftPartOfRightmost?_mirrorClass`, `rightPartOfRightmost?_mirrorClass`, `geodLen?_mirrorClass`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ}

theorem isRestriction_mirror {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    {ι : Fin N' ↪ Fin N} (h : IsRestriction M M' ι) : IsRestriction M.mirror M'.mirror ι := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, h3, h4⟩
  intro d
  obtain ⟨k, hk, hkeq, hmin⟩ := h2 (M'.rot⁻¹ d)
  have hd : M'.rot (M'.rot⁻¹ d) = d := by simp
  rw [hd] at hkeq
  rw [Equiv.Perm.iterate_eq_pow] at hkeq
  refine ⟨k, hk, ?_, ?_⟩
  · change (⇑(M.rot⁻¹))^[k] (ι d) = ι (M'.rot⁻¹ d)
    rw [Equiv.Perm.iterate_eq_pow, inv_pow, ← hkeq]
    simp
  · intro j hj hjk hmem
    change (⇑(M.rot⁻¹))^[j] (ι d) ∈ Set.range ι at hmem
    rw [Equiv.Perm.iterate_eq_pow, inv_pow, ← hkeq] at hmem
    obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
    rw [pow_add] at hmem
    simp only [Equiv.Perm.mul_apply] at hmem
    have h0 : ((M.rot ^ j)⁻¹) ((M.rot ^ j) ((M.rot ^ t) (ι (M'.rot⁻¹ d)))) =
        (M.rot ^ t) (ι (M'.rot⁻¹ d)) := by simp
    rw [h0] at hmem
    exact hmin t (by omega) (by omega) (by rw [Equiv.Perm.iterate_eq_pow]; exact hmem)

/-- The mirror of an element of `MAll`: `M_{n,ℓ,r} ↦ M_{n,r,ℓ}`. -/
def mirrorAll (x : MAll) : MAll := ⟨x.1, x.2.2.1, x.2.1, Mirror.mirrorClass x.2.2.2⟩

theorem mirrorAll_mirrorAll (x : MAll) : mirrorAll (mirrorAll x) = x := by
  obtain ⟨n, l, r, c⟩ := x
  show (⟨n, l, r, Mirror.mirrorClass (Mirror.mirrorClass c)⟩ : MAll) = _
  rw [Mirror.mirrorClass_mirrorClass]

/-- The shape common to `IsLeftPart` (`geo = leftmost`, `side = true`, `mark = true`), `IsRightPart`
(`leftmost`, `false`, `false`), `IsLeftPartOfRightmost` and `IsRightPartOfRightmost`. -/
def PartOf (geo : ∀ N : ℕ, DirectedMapWithMissing (Fin N) → List (Fin N) → Prop) (side mark : Bool)
    {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) : Prop :=
  ∃ P, geo (2 * n) M.1 P ∧
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin (2 * n)),
      IsRestriction M.1 M' ι ∧ Set.range ι = SideDarts M.1 P side ∧
      (∀ d ∈ P, ∃ d', ι d' = (if mark then M.1.edgeInv d else d) ∧ M'.IsOuter d') ∧
      ∃ M'' : Rep x.1 x.2.1 x.2.2.1, x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧
        Nonempty (DIso M''.1 M')

theorem partOf_mirror_fwd {geoA geoB : ∀ N : ℕ, DirectedMapWithMissing (Fin N) → List (Fin N) → Prop}
    (hgeo : ∀ N (M : DirectedMapWithMissing (Fin N)) P, geoA N M P ↔ geoB N M.mirror P)
    (side mark : Bool) {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) (h : PartOf geoA side mark M x) :
    PartOf geoB (!side) (!mark) (Mirror.mirrorRep M) (mirrorAll x) := by
  obtain ⟨P, hP, N', M', ι, hR, hrange, hmark, M'', hx, ⟨hd⟩⟩ := h
  refine ⟨P, (hgeo _ _ _).mp hP, N', M'.mirror, ι, isRestriction_mirror hR, ?_, ?_,
    Mirror.mirrorRep M'', ?_, ⟨Mirror.dIso_mirror hd⟩⟩
  · change Set.range ι = SideDarts M.1.mirror P (!side)
    rw [sideDarts_mirror, Bool.not_not]; exact hrange
  · intro d hdP
    obtain ⟨d₀, hd₀, hout⟩ := hmark d hdP
    refine ⟨M'.edgeInv d₀, ?_, ?_⟩
    · rw [hR.1]
      cases mark
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hd₀ ⊢
        rw [hd₀]; rfl
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hd₀ ⊢
        rw [hd₀]; exact M.1.toCombinatorialMap.edgeInv_invol d
    · rw [Mirror.mirror_isOuter_iff]
      change M'.IsOuter (M'.edgeInv (M'.edgeInv d₀))
      rw [M'.toCombinatorialMap.edgeInv_invol]; exact hout
  · change Mirror.mirrorClass x.2.2.2 = Quotient.mk _ (Mirror.mirrorRep M'')
    rw [hx]; rfl

theorem partOf_mirror_iff {geoA geoB : ∀ N : ℕ, DirectedMapWithMissing (Fin N) → List (Fin N) → Prop}
    (hgeo : ∀ N (M : DirectedMapWithMissing (Fin N)) P, geoA N M P ↔ geoB N M.mirror P)
    (side mark : Bool) {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) :
    PartOf geoA side mark M x ↔ PartOf geoB (!side) (!mark) (Mirror.mirrorRep M) (mirrorAll x) := by
  refine ⟨partOf_mirror_fwd hgeo side mark M x, fun h => ?_⟩
  have hgeo' : ∀ N (M : DirectedMapWithMissing (Fin N)) P, geoB N M P ↔ geoA N M.mirror P := by
    intro N M P
    rw [hgeo, DirectedMapWithMissing.mirror_mirror]
  have := partOf_mirror_fwd hgeo' (!side) (!mark) (Mirror.mirrorRep M) (mirrorAll x) h
  simpa [Mirror.mirrorRep_mirrorRep, mirrorAll_mirrorAll] using this

theorem dite_some_choose_congr (Q₁ Q₂ : MAll → Prop) (hQ : ∀ x, Q₁ x ↔ Q₂ (mirrorAll x)) :
    (if h : ∃! x, Q₁ x then some h.choose else none) =
      (if h : ∃! y, Q₂ y then some h.choose else none).map mirrorAll := by
  have key : ∀ (R₁ R₂ : MAll → Prop), (∀ x, R₁ x ↔ R₂ (mirrorAll x)) → (∃! y, R₂ y) → ∃! x, R₁ x := by
    intro R₁ R₂ hR ⟨y, hy, huniq⟩
    refine ⟨mirrorAll y, (hR _).mpr (by rwa [mirrorAll_mirrorAll]), fun x hx => ?_⟩
    have := huniq _ ((hR x).mp hx)
    rw [← this, mirrorAll_mirrorAll]
  by_cases h₂ : ∃! y, Q₂ y
  · have h₁ : ∃! x, Q₁ x := key Q₁ Q₂ hQ h₂
    rw [dif_pos h₁, dif_pos h₂]
    simp only [Option.map_some, Option.some.injEq]
    have h2s := h₂.choose_spec
    refine h₁.unique h₁.choose_spec.1 ?_
    refine (hQ _).mpr ?_
    rw [mirrorAll_mirrorAll]
    exact h2s.1
  · have h₁ : ¬ ∃! x, Q₁ x := fun h => h₂ (by
      obtain ⟨x, hx, hu⟩ := h
      refine ⟨mirrorAll x, (hQ x).mp hx, fun y hy => ?_⟩
      have := hu (mirrorAll y) ((hQ _).mpr (by rwa [mirrorAll_mirrorAll]))
      rw [← this, mirrorAll_mirrorAll])
    rw [dif_neg h₁, dif_neg h₂]
    rfl

theorem dite_some_choose_congr' (Q₁ Q₂ : ℕ → Prop) (hQ : ∀ x, Q₁ x ↔ Q₂ x) :
    (if h : ∃! x, Q₁ x then some h.choose else none) = (if h : ∃! y, Q₂ y then some h.choose else none) := by
  have : Q₁ = Q₂ := funext fun x => propext (hQ x)
  subst this
  rfl

variable {n ℓ r : ℕ}

theorem isLeftPart_iff_partOf (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    IsLeftPart X M x ↔ PartOf (fun _ M P => IsLeftmostGeodesic M X P) true true M x := Iff.rfl

theorem isRightPart_iff_partOf (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    IsRightPart X M x ↔ PartOf (fun _ M P => IsLeftmostGeodesic M X P) false false M x := Iff.rfl

theorem isLeftPartOfRightmost_iff_partOf (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    IsLeftPartOfRightmost X M x ↔ PartOf (fun _ M P => IsRightmostGeodesic M X P) true true M x :=
  Iff.rfl

theorem isRightPartOfRightmost_iff_partOf (X : XDPKind) (M : Rep n ℓ r) (x : MAll) :
    IsRightPartOfRightmost X M x ↔ PartOf (fun _ M P => IsRightmostGeodesic M X P) false false M x :=
  Iff.rfl

theorem isRightmost_iff_mirror (X : XDPKind) :
    ∀ N (M : DirectedMapWithMissing (Fin N)) P, IsRightmostGeodesic M X P ↔
      IsLeftmostGeodesic M.mirror X P :=
  fun _ M P => (isLeftmostGeodesic_mirror X M P).symm

theorem isLeftmost_iff_mirror (X : XDPKind) :
    ∀ N (M : DirectedMapWithMissing (Fin N)) P, IsLeftmostGeodesic M X P ↔
      IsRightmostGeodesic M.mirror X P :=
  fun _ M P => (isRightmostGeodesic_mirror X M P).symm

theorem leftPartOfRightmost?_mirrorClass (X : XDPKind) (c : Mnlr n ℓ r) :
    leftPartOfRightmost? X (Mirror.mirrorClass c) = (rightPart? X c).map mirrorAll := by
  unfold leftPartOfRightmost? rightPart?
  refine dite_some_choose_congr _ _ fun x => ?_
  constructor
  · rintro ⟨M₁, hM₁, hx⟩
    refine ⟨Mirror.mirrorRep M₁, ?_, ?_⟩
    · rw [← Mirror.mirrorClass_mk, hM₁, Mirror.mirrorClass_mirrorClass]
    · exact (isRightPart_iff_partOf X _ _).mpr (by
        have := (partOf_mirror_iff (geoA := fun _ M P => IsRightmostGeodesic M X P)
          (geoB := fun _ M P => IsLeftmostGeodesic M X P) (isRightmost_iff_mirror X) true true M₁ x).mp
          ((isLeftPartOfRightmost_iff_partOf X M₁ x).mp hx)
        exact this)
  · rintro ⟨M, hM, hx⟩
    refine ⟨Mirror.mirrorRep M, by rw [← Mirror.mirrorClass_mk, hM], ?_⟩
    have := (partOf_mirror_iff (geoA := fun _ M P => IsLeftmostGeodesic M X P)
      (geoB := fun _ M P => IsRightmostGeodesic M X P) (isLeftmost_iff_mirror X) false false M _).mp
      ((isRightPart_iff_partOf X M _).mp hx)
    rw [isLeftPartOfRightmost_iff_partOf]
    simpa [mirrorAll_mirrorAll] using this

theorem rightPartOfRightmost?_mirrorClass (X : XDPKind) (c : Mnlr n ℓ r) :
    rightPartOfRightmost? X (Mirror.mirrorClass c) = (leftPart? X c).map mirrorAll := by
  unfold rightPartOfRightmost? leftPart?
  refine dite_some_choose_congr _ _ fun x => ?_
  constructor
  · rintro ⟨M₁, hM₁, hx⟩
    refine ⟨Mirror.mirrorRep M₁, ?_, ?_⟩
    · rw [← Mirror.mirrorClass_mk, hM₁, Mirror.mirrorClass_mirrorClass]
    · exact (isLeftPart_iff_partOf X _ _).mpr (by
        have := (partOf_mirror_iff (geoA := fun _ M P => IsRightmostGeodesic M X P)
          (geoB := fun _ M P => IsLeftmostGeodesic M X P) (isRightmost_iff_mirror X) false false M₁ x).mp
          ((isRightPartOfRightmost_iff_partOf X M₁ x).mp hx)
        exact this)
  · rintro ⟨M, hM, hx⟩
    refine ⟨Mirror.mirrorRep M, by rw [← Mirror.mirrorClass_mk, hM], ?_⟩
    have := (partOf_mirror_iff (geoA := fun _ M P => IsLeftmostGeodesic M X P)
      (geoB := fun _ M P => IsRightmostGeodesic M X P) (isLeftmost_iff_mirror X) true true M _).mp
      ((isLeftPart_iff_partOf X M _).mp hx)
    rw [isRightPartOfRightmost_iff_partOf]
    simpa [mirrorAll_mirrorAll] using this

theorem geodLen?_mirrorClass (X : XDPKind) (c : Mnlr n ℓ r) :
    geodLen? X (Mirror.mirrorClass c) = geodLen? X c := by
  unfold geodLen?
  refine dite_some_choose_congr' _ _ fun m => ?_
  constructor
  · rintro ⟨M₁, hM₁, P, hP, hl⟩
    refine ⟨Mirror.mirrorRep M₁, ?_, P, (isXDPGeodesic_mirror X M₁.1 P).mpr hP, hl⟩
    rw [← Mirror.mirrorClass_mk, hM₁, Mirror.mirrorClass_mirrorClass]
  · rintro ⟨M, hM, P, hP, hl⟩
    refine ⟨Mirror.mirrorRep M, by rw [← Mirror.mirrorClass_mk, hM], P,
      (isXDPGeodesic_mirror X M.1 P).mpr hP, hl⟩

end CutGlue

end BipolarBusemann

end
