/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.InverseGlueCutParts
public import BipolarBusemann.Internal.CutGlue.InverseCutGlue
public import BipolarBusemann.Internal.CutGlue.WeightRep
public import BipolarBusemann.Frozen.Maps.MLR
public import BipolarBusemann.Frozen.Maps.MAll
public import BipolarBusemann.Frozen.Maps.weight

/-!
# The class-level gluing map `Phi` (packet CG10, part 4)

For `ℓ, h, r : ℕ` and `X : XDPKind`:

* `MLCls X ℓ h`: the pairs `(n, c)` with `c : Mnlr n ℓ h` a class having a representative whose
  right boundary is its unique XDP geodesic (the set `M^L_{ℓ,h}` of the paper);
* `MRCls X h r`: the pairs `(n, c)` with `c : Mnlr n h r` a class having a representative whose left
  boundary is an XDP geodesic;
* `glueCls`: the glue on classes, `PhiMap X a b : MLR ℓ r` the class of the glue of `(a, b)`.

Results: `PhiMap` is injective (`PhiMap_injective`), its range is the set of classes `m` with
`geodLen? X m.2 = some h` (`PhiMap_range`), and `leftPart?`, `rightPart?`, `geodLen?` of
`PhiMap X a b` are `a`, `b`, `h` (`leftPart?_PhiMap`, `rightPart?_PhiMap`, `geodLen?_PhiMap`).  The
weights satisfy (2.21) (`weight_PhiMap`).
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal NNReal

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

/-- A class of `M_{n,ℓ,h}` whose right boundary is the unique XDP geodesic of a representative. -/
def IsMLCls (X : XDPKind) {n ℓ h : ℕ} (c : Mnlr n ℓ h) : Prop :=
  ∃ A : Rep n ℓ h, Quotient.mk (isoSetoid n ℓ h) A = c ∧ IsMLRep X A.1

/-- A class of `M_{n,h,r}` whose left boundary is an XDP geodesic of a representative. -/
def IsMRCls (X : XDPKind) {n h r : ℕ} (c : Mnlr n h r) : Prop :=
  ∃ B : Rep n h r, Quotient.mk (isoSetoid n h r) B = c ∧ IsMRRep X B.1

/-- The set `M^L_{ℓ,h}`: classes of all sizes with the right boundary the unique geodesic. -/
def MLCls (X : XDPKind) (ℓ h : ℕ) : Type := {a : Σ n : ℕ, Mnlr n ℓ h // IsMLCls X a.2}

/-- The set `M^R_{h,r}`: classes of all sizes with the left boundary a geodesic. -/
def MRCls (X : XDPKind) (h r : ℕ) : Type := {b : Σ n : ℕ, Mnlr n h r // IsMRCls X b.2}

variable {X : XDPKind} {ℓ h r : ℕ}

/-- The class of `M^L` as an element of `MAll`. -/
def MLCls.toMAll (a : MLCls X ℓ h) : MAll := ⟨a.1.1, ℓ, h, a.1.2⟩

/-- The class of `M^R` as an element of `MAll`. -/
def MRCls.toMAll (b : MRCls X h r) : MAll := ⟨b.1.1, h, r, b.1.2⟩

/-- The glue on classes. -/
def glueCls {nA nB : ℕ} : Mnlr nA ℓ h → Mnlr nB h r → Mnlr (nA + nB - h) ℓ r :=
  Quotient.map₂ (fun A B => glueRep A B) (fun _ _ hA _ _ hB => by
    obtain ⟨hA⟩ := hA
    obtain ⟨hB⟩ := hB
    exact glue_congr hA hB)

theorem glueCls_mk {nA nB : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) :
    glueCls (Quotient.mk (isoSetoid nA ℓ h) A) (Quotient.mk (isoSetoid nB h r) B) =
      Quotient.mk (isoSetoid (nA + nB - h) ℓ r) (glueRep A B) := rfl

/-- The gluing map `Phi : M^L × M^R → M_{ℓ,r}`. -/
def PhiMap (a : MLCls X ℓ h) (b : MRCls X h r) : MLR ℓ r :=
  ⟨a.1.1 + b.1.1 - h, glueCls a.1.2 b.1.2⟩

/-- The reduction of `PhiMap` on representatives. -/
theorem PhiMap_mk {nA nB : ℕ} (A : Rep nA ℓ h) (B : Rep nB h r) (hA : IsMLRep X A.1)
    (hB : IsMRRep X B.1) :
    PhiMap (X := X) ⟨⟨nA, Quotient.mk (isoSetoid nA ℓ h) A⟩, A, rfl, hA⟩
        ⟨⟨nB, Quotient.mk (isoSetoid nB h r) B⟩, B, rfl, hB⟩ =
      ⟨nA + nB - h, Quotient.mk (isoSetoid (nA + nB - h) ℓ r) (glueRep A B)⟩ := rfl

theorem MLCls.exists_rep (a : MLCls X ℓ h) :
    ∃ (nA : ℕ) (A : Rep nA ℓ h) (hA : IsMLRep X A.1),
      a = ⟨⟨nA, Quotient.mk (isoSetoid nA ℓ h) A⟩, A, rfl, hA⟩ := by
  obtain ⟨⟨n, c⟩, hc⟩ := a
  obtain ⟨A, hq, hA⟩ := hc
  refine ⟨n, A, hA, Subtype.ext (Sigma.ext rfl (heq_of_eq hq.symm))⟩

theorem MRCls.exists_rep (b : MRCls X h r) :
    ∃ (nB : ℕ) (B : Rep nB h r) (hB : IsMRRep X B.1),
      b = ⟨⟨nB, Quotient.mk (isoSetoid nB h r) B⟩, B, rfl, hB⟩ := by
  obtain ⟨⟨n, c⟩, hc⟩ := b
  obtain ⟨B, hq, hB⟩ := hc
  refine ⟨n, B, hB, Subtype.ext (Sigma.ext rfl (heq_of_eq hq.symm))⟩

theorem leftPart?_PhiMap (a : MLCls X ℓ h) (b : MRCls X h r) :
    leftPart? X (PhiMap a b).2 = some a.toMAll := by
  obtain ⟨nA, A, hA, rfl⟩ := a.exists_rep
  obtain ⟨nB, B, hB, rfl⟩ := b.exists_rep
  exact leftPart_glueRep X A B hA hB

theorem rightPart?_PhiMap (a : MLCls X ℓ h) (b : MRCls X h r) :
    rightPart? X (PhiMap a b).2 = some b.toMAll := by
  obtain ⟨nA, A, hA, rfl⟩ := a.exists_rep
  obtain ⟨nB, B, hB, rfl⟩ := b.exists_rep
  exact rightPart_glueRep X A B hA hB

theorem geodLen?_PhiMap (a : MLCls X ℓ h) (b : MRCls X h r) :
    geodLen? X (PhiMap a b).2 = some h := by
  obtain ⟨nA, A, hA, rfl⟩ := a.exists_rep
  obtain ⟨nB, B, hB, rfl⟩ := b.exists_rep
  exact geodLen_glueRep X A B hA hB

theorem MLCls.toMAll_injective : Function.Injective (MLCls.toMAll (X := X) (ℓ := ℓ) (h := h)) := by
  rintro ⟨⟨n, c⟩, hc⟩ ⟨⟨n', c'⟩, hc'⟩ e
  have hn : n = n' := congrArg Sigma.fst e
  subst hn
  have : c = c' := mall_mk_inj e
  subst this
  rfl

theorem MRCls.toMAll_injective : Function.Injective (MRCls.toMAll (X := X) (r := r) (h := h)) := by
  rintro ⟨⟨n, c⟩, hc⟩ ⟨⟨n', c'⟩, hc'⟩ e
  have hn : n = n' := congrArg Sigma.fst e
  subst hn
  have : c = c' := mall_mk_inj e
  subst this
  rfl

theorem PhiMap_injective : Function.Injective (fun p : MLCls X ℓ h × MRCls X h r => PhiMap p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  have e' : PhiMap a b = PhiMap a' b' := e
  have h1 : a = a' := by
    apply MLCls.toMAll_injective
    have := congrArg (fun m : MLR ℓ r => leftPart? X m.2) e'
    simp only [leftPart?_PhiMap, Option.some.injEq] at this
    exact this
  have h2 : b = b' := by
    apply MRCls.toMAll_injective
    have := congrArg (fun m : MLR ℓ r => rightPart? X m.2) e'
    simp only [rightPart?_PhiMap, Option.some.injEq] at this
    exact this
  rw [h1, h2]

/-- Every class with geodesic length `h` is a glue. -/
theorem exists_PhiMap (m : MLR ℓ r) (hm : geodLen? X m.2 = some h) :
    ∃ (a : MLCls X ℓ h) (b : MRCls X h r), PhiMap a b = m := by
  obtain ⟨n, c⟩ := m
  obtain ⟨h', hg, ⟨nA, A, hlA, hA⟩, ⟨nB, B, hrB, hB⟩⟩ := parts_spec X c
  simp only at hm
  rw [hm] at hg
  obtain rfl : h = h' := Option.some.inj hg
  induction c using Quotient.inductionOn with
  | _ M =>
  obtain ⟨hI⟩ := glue_cut_class X M A B ((leftPart?_eq_some_iff X M _).mp hlA).1
    ((rightPart?_eq_some_iff X M _).mp hrB).1
  have hcard : nA + nB - h = n := by
    have := Fintype.card_congr hI.e
    simp at this
    omega
  subst hcard
  refine ⟨⟨⟨nA, Quotient.mk _ A⟩, A, rfl, hA⟩, ⟨⟨nB, Quotient.mk _ B⟩, B, rfl, hB⟩, ?_⟩
  exact congrArg (fun q => (⟨nA + nB - h, q⟩ : MLR ℓ r)) (Quotient.sound ⟨hI⟩)

theorem PhiMap_range (m : MLR ℓ r) :
    geodLen? X m.2 = some h ↔ ∃ (a : MLCls X ℓ h) (b : MRCls X h r), PhiMap a b = m := by
  constructor
  · exact exists_PhiMap m
  · rintro ⟨a, b, rfl⟩
    exact geodLen?_PhiMap a b

/-- **(2.21), class level.** -/
theorem weight_PhiMap (W : Weights) (a : MLCls X ℓ h) (b : MRCls X h r) :
    W.c ^ h * (W.c ^ (PhiMap a b).1 * (weight W.ω (PhiMap a b).2 : ℝ≥0∞)) =
      (W.c ^ a.1.1 * (weight W.ω a.1.2 : ℝ≥0∞)) * (W.c ^ b.1.1 * (weight W.ω b.1.2 : ℝ≥0∞)) := by
  obtain ⟨nA, A, hA, rfl⟩ := a.exists_rep
  obtain ⟨nB, B, hB, rfl⟩ := b.exists_rep
  exact weightRep_glue_identity W A B

end CutGlue

end BipolarBusemann

end
