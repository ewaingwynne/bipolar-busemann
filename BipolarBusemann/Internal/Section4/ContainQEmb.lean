module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlane
public import BipolarBusemann.Internal.Section4.QEmb

/-!
# Bridging the half-plane dictionary and `QEmb` (packet B6a)

`HalfToPlaneAt ξ n` (BH1) is injective only on the used vertex ids of `HalfPlane (shiftSeq ξ n)`, whereas
`QEmb` needs injectivity everywhere.  Unused ids are isolated, so we pass through the subtype `UsedHP ζ`
of used ids (a quiver with the arrows of `HalfPlane ζ`):

* `usedHPEmbHalf ζ : QEmb (UsedHP ζ) (HalfPlane ζ)`, the inclusion;
* `halfToPlaneQEmb h : QEmb (UsedHP (shiftSeq ξ n)) (PlaneSubV ξ {t | n ≤ t})`.

Consequently distances, `fin?`, `IsBusemann`, `Admissible` and `BusemannExists` are the same in the
half-plane quiver `HalfPlane (shiftSeq ξ n)` (for families of used ids) and in the plane quiver
`PlaneSubV ξ {t | n ≤ t}`.  Every carrier is named explicitly (ERRATA R6).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver

/-- The used vertex ids of the half-plane quiver `HalfPlane ζ`. -/
def UsedHP (ζ : ℕ → Step) : Type := {v : HalfPlane ζ // IsUsedId ζ v}

/-- The quiver of used ids: the arrows of `HalfPlane ζ` between them. -/
instance instQuiverUsedHP (ζ : ℕ → Step) : Quiver (UsedHP ζ) :=
  ⟨fun a b => @Quiver.Hom (HalfPlane ζ) (instQuiverHalfPlane ζ) a.1 b.1⟩

/-- The inclusion of the used ids into the half-plane quiver. -/
def usedHPEmbHalf (ζ : ℕ → Step) : QEmb (UsedHP ζ) (HalfPlane ζ) where
  f := Subtype.val
  inj := Subtype.val_injective
  hom _ _ := Equiv.refl _
  surj_inc w := by
    rintro ⟨x, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
    · exact ⟨⟨w, (used_of_arrow e).1⟩, rfl⟩
    · exact ⟨⟨w, (used_of_arrow e).2⟩, rfl⟩

/-- The quiver embedding of the used ids into the plane quiver of the times `≥ n`. -/
def halfToPlaneQEmb {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n) :
    QEmb (UsedHP (shiftSeq ξ n)) (PlaneSubV ξ {t | n ≤ t}) where
  f a := h.f a.1
  inj a b hab := Subtype.ext (h.injOn a.2 b.2 hab)
  hom a b := h.hom a.1 b.1 a.2 b.2
  surj_inc := by
    intro w hw
    obtain ⟨x, hx⟩ := hw
    have key : ∀ (j : ℤ) (σ : Bool) (_ : n ≤ j),
        (Quot.mk (Glue ξ) (j, σ) : Vtx ξ) = w → w ∈ Set.range fun a : UsedHP (shiftSeq ξ n) => h.f a.1 := by
      intro j σ hjn hj
      have hj' : n + (((j - n).toNat : ℕ) : ℤ) = j := by omega
      refine ⟨⟨endId (shiftSeq ξ n) (j - n).toNat σ, (j - n).toNat, σ, rfl⟩, ?_⟩
      show h.f (endId (shiftSeq ξ n) (j - n).toNat σ) = w
      rw [h.f_endId, hj']
      exact hj
    rcases hx with ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
    · exact key j.1 false j.2.1 j.2.2.1
    · exact key j.1 true j.2.1 j.2.2.2

theorem halfToPlaneQEmb_f {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n)
    (a : UsedHP (shiftSeq ξ n)) : (halfToPlaneQEmb h).f a = h.f a.1 := rfl

/-- Distances between used ids of the half-plane quiver and of the plane quiver agree. -/
theorem halfToPlane_dist_eq {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n) (X : XDPKind)
    (a b : HalfPlane (shiftSeq ξ n)) (ha : IsUsedId (shiftSeq ξ n) a)
    (hb : IsUsedId (shiftSeq ξ n) b) :
    XDPKind.dist (V := HalfPlane (shiftSeq ξ n)) X a b =
      XDPKind.dist (V := PlaneSubV ξ {t | n ≤ t}) X (h.f a) (h.f b) := by
  have h1 := (usedHPEmbHalf (shiftSeq ξ n)).dist X ⟨a, ha⟩ ⟨b, hb⟩
  have h2 := (halfToPlaneQEmb h).dist X ⟨a, ha⟩ ⟨b, hb⟩
  exact h1.trans h2.symm

theorem halfToPlane_fin_eq {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n) (X : XDPKind)
    (a b : HalfPlane (shiftSeq ξ n)) (ha : IsUsedId (shiftSeq ξ n) a)
    (hb : IsUsedId (shiftSeq ξ n) b) :
    XDPKind.fin? (V := HalfPlane (shiftSeq ξ n)) X a b =
      XDPKind.fin? (V := PlaneSubV ξ {t | n ≤ t}) X (h.f a) (h.f b) := by
  have h1 := (usedHPEmbHalf (shiftSeq ξ n)).fin_opt X ⟨a, ha⟩ ⟨b, hb⟩
  have h2 := (halfToPlaneQEmb h).fin_opt X ⟨a, ha⟩ ⟨b, hb⟩
  exact h1.trans h2.symm

/-- `IsBusemann` for a family of used ids is the same in the half-plane quiver and the plane quiver. -/
theorem halfToPlane_isBusemann_iff {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n) (X : XDPKind)
    (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane (shiftSeq ξ n))
    (hu : ∀ k, IsUsedId (shiftSeq ξ n) (u k)) (U : K → ℤ) :
    IsBusemann (V := HalfPlane (shiftSeq ξ n)) X K h0 u U ↔
      IsBusemann (V := PlaneSubV ξ {t | n ≤ t}) X K h0 (fun k => h.f (u k)) U := by
  have e1 := (usedHPEmbHalf (shiftSeq ξ n)).isBusemann_iff X K h0 (fun k => ⟨u k, hu k⟩) U
  have e2 := (halfToPlaneQEmb h).isBusemann_iff X K h0 (fun k => ⟨u k, hu k⟩) U
  exact e1.trans e2.symm

/-- `BusemannExists` for a family of used ids is the same in both quivers. -/
theorem halfToPlane_busemannExists_iff {ξ : ℤ → Step} {n : ℤ} (h : HalfToPlaneAt ξ n)
    (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane (shiftSeq ξ n))
    (hu : ∀ k, IsUsedId (shiftSeq ξ n) (u k)) :
    BusemannExists (V := HalfPlane (shiftSeq ξ n)) X K h0 u ↔
      BusemannExists (V := PlaneSubV ξ {t | n ≤ t}) X K h0 (fun k => h.f (u k)) := by
  have e1 := (usedHPEmbHalf (shiftSeq ξ n)).busemannExists_iff X K h0 (fun k => ⟨u k, hu k⟩)
  have e2 := (halfToPlaneQEmb h).busemannExists_iff X K h0 (fun k => ⟨u k, hu k⟩)
  exact e1.trans e2.symm

end BipolarBusemann.Internal.Section4

end

end
