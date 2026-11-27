/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseGlueCut
public import BipolarBusemann.Internal.CutGlue.SeamCongr
public import BipolarBusemann.Internal.CutGlue.PartsSome

/-!
# Injectivity of the parts map (packet CG9b, part 2)

* `glue_cut_class`: if `A` and `B` are representatives of the left and right parts of a representative
  `M`, then `M` is isomorphic to `glueRep A B`;
* `parts_injective`: two classes of `M_{n,ℓ,r}` with the same left part, right part and geodesic length
  are equal.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {n ℓ r : ℕ}

/-- Injectivity of the constructor of `MAll` in the class component, for fixed `n ℓ r`. -/
theorem mall_mk_inj {q q' : Mnlr n ℓ r} (e : (⟨n, ℓ, r, q⟩ : MAll) = ⟨n, ℓ, r, q'⟩) : q = q' :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2)).2

/-- **CG9 (b), representative level.** If `A` and `B` represent the left and right parts of `M`,
then `glueRep A B` is isomorphic to `M`. -/
theorem glue_cut_class (X : XDPKind) {nA nB h : ℕ} (M : Rep n ℓ r) (A : Rep nA ℓ h)
    (B : Rep nB h r)
    (hxA : IsLeftPart X M ⟨nA, ℓ, h, Quotient.mk (isoSetoid nA ℓ h) A⟩)
    (hxB : IsRightPart X M ⟨nB, h, r, Quotient.mk (isoSetoid nB h r) B⟩) :
    Nonempty (DIso (glueRep A B).1 M.1) := by
  obtain ⟨P, hL, N', M', ι₁, hR₁, hr₁, hm₁, M3, hq3, ⟨hd3⟩⟩ := hxA
  obtain ⟨P', hL', N'', M'', ι₂, hR₂, hr₂, hm₂, M4, hq4, ⟨hd4⟩⟩ := hxB
  have hPP : P = P' := leftmost_unique M.2.1 hL hL'
  subst hPP
  have hq3' : Quotient.mk (isoSetoid nA ℓ h) A = Quotient.mk (isoSetoid nA ℓ h) M3 := hq3
  have hq4' : Quotient.mk (isoSetoid nB h r) B = Quotient.mk (isoSetoid nB h r) M4 := hq4
  obtain ⟨hdA⟩ := Quotient.exact hq3'
  obtain ⟨hdB⟩ := Quotient.exact hq4'
  have hSS := isSSPath_of_leftmost M.2.1 hL
  have hs1 := cutLeft_spec M.2.1 hSS hR₁ hr₁ hm₁
  have hs2 := cutRight_spec M.2.1 hSS hR₂ hr₂ hm₂
  obtain ⟨C, -⟩ := exists_cfg hs1.1 hs2.1 (hs1.2.2.trans hs2.2.1.symm)
  obtain ⟨hI⟩ := (glueCfg A B).glueIso (dtrans (hdA : DIso A.1 M3.1) hd3)
    (dtrans (hdB : DIso B.1 M4.1) hd4) (glueEquiv A B) C (Fintype.equivFin C.Dart)
  obtain ⟨hG⟩ := glue_cut_diso M.2.1 hL hR₁ hr₁ hm₁ hR₂ hr₂ hm₂ C (Fintype.equivFin C.Dart)
  exact ⟨dtrans hI hG⟩

/-- **CG9 (b), class level.** The parts map is injective on classes with the same geodesic length:
two classes with equal left part, right part and geodesic length are equal. -/
theorem parts_injective (X : XDPKind) (c₁ c₂ : Mnlr n ℓ r)
    (hl : leftPart? X c₁ = leftPart? X c₂) (hr : rightPart? X c₁ = rightPart? X c₂)
    (hg : geodLen? X c₁ = geodLen? X c₂) : c₁ = c₂ := by
  induction c₁ using Quotient.inductionOn with
  | _ M₁ =>
  induction c₂ using Quotient.inductionOn with
  | _ M₂ =>
  obtain ⟨h₁, hg₁, ⟨nA₁, A₁, hl₁, -⟩, ⟨nB₁, B₁, hr₁, -⟩⟩ := parts_spec X
    (Quotient.mk (isoSetoid n ℓ r) M₁)
  obtain ⟨h₂, hg₂, ⟨nA₂, A₂, hl₂, -⟩, ⟨nB₂, B₂, hr₂, -⟩⟩ := parts_spec X
    (Quotient.mk (isoSetoid n ℓ r) M₂)
  have hh : h₁ = h₂ := by
    rw [hg₁, hg₂] at hg
    exact Option.some.inj hg
  subst hh
  have hlA : (⟨nA₁, ℓ, h₁, Quotient.mk (isoSetoid nA₁ ℓ h₁) A₁⟩ : MAll) =
      ⟨nA₂, ℓ, h₁, Quotient.mk (isoSetoid nA₂ ℓ h₁) A₂⟩ :=
    Option.some.inj (hl₁.symm.trans (hl.trans hl₂))
  have hrB : (⟨nB₁, h₁, r, Quotient.mk (isoSetoid nB₁ h₁ r) B₁⟩ : MAll) =
      ⟨nB₂, h₁, r, Quotient.mk (isoSetoid nB₂ h₁ r) B₂⟩ :=
    Option.some.inj (hr₁.symm.trans (hr.trans hr₂))
  obtain rfl : nA₁ = nA₂ := congrArg Sigma.fst hlA
  obtain rfl : nB₁ = nB₂ := congrArg Sigma.fst hrB
  have hqA : Quotient.mk (isoSetoid nA₁ ℓ h₁) A₁ = Quotient.mk (isoSetoid nA₁ ℓ h₁) A₂ := by
    exact mall_mk_inj hlA
  have hqB : Quotient.mk (isoSetoid nB₁ h₁ r) B₁ = Quotient.mk (isoSetoid nB₁ h₁ r) B₂ := by
    exact mall_mk_inj hrB
  obtain ⟨hdA⟩ := Quotient.exact hqA
  obtain ⟨hdB⟩ := Quotient.exact hqB
  obtain ⟨g₁⟩ := glue_cut_class X M₁ A₁ B₁ ((leftPart?_eq_some_iff X M₁ _).mp hl₁).1
    ((rightPart?_eq_some_iff X M₁ _).mp hr₁).1
  obtain ⟨g₂⟩ := glue_cut_class X M₂ A₂ B₂ ((leftPart?_eq_some_iff X M₂ _).mp hl₂).1
    ((rightPart?_eq_some_iff X M₂ _).mp hr₂).1
  obtain ⟨gg⟩ := glue_congr (hdA : DIso A₁.1 A₂.1) (hdB : DIso B₁.1 B₂.1)
  exact Quotient.sound ⟨dtrans (dsymm g₁) (dtrans gg g₂)⟩

end CutGlue

end BipolarBusemann

end
