module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Internal.CutGlue.RestrictFirstReturn

/-!
# Existence and uniqueness of restrictions (packet CG4, part 2)

For an `edgeInv`-closed dart set `S` of a map `M` without missing edges, the first return of the
rotation to `S` defines a map `restrictMap M S` on `Nat.card S` darts, and it satisfies the frozen
`IsRestriction` with `Set.range ι = S`.  Conversely two restrictions with the same range and the
same marked face (a common dart lying on both external faces) are `DIso`.

* `exists_restriction`: existence, with the marked dart prescribed.
* `restriction_diso`: uniqueness up to `DIso`; the class of a restriction depends only on `S` and the
  marked face (the form needed for uniqueness of the parts in CG6).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ}

section Construction

variable (M : DirectedMapWithMissing (Fin N)) (S : Set (Fin N))

/-- The dart count of the restriction to `S`. -/
def restrictSize : ℕ := Nat.card S

/-- Numbering of the darts of `S`. -/
def restrictNum : S ≃ Fin (restrictSize S) := Finite.equivFin S

variable (hS : ∀ x ∈ S, M.edgeInv x ∈ S)

/-- The edge involution restricted to `S`. -/
def restrictAlpha : Equiv.Perm S :=
  M.toCombinatorialMap.edgeInv.subtypePerm (fun x => ⟨fun h => by
    have := hS _ h; rwa [M.edgeInv_invol] at this, fun h => hS x h⟩)

@[simp] theorem restrictAlpha_val (x : S) : (restrictAlpha M S hS x : Fin N) = M.edgeInv x.1 := rfl

variable (hm : ∀ d, ¬ M.missing d) (o : Fin N) (ho : o ∈ S)

/-- The restriction of `M` to the `edgeInv`-closed dart set `S`, with marked dart `o ∈ S`. -/
def restrictMap : DirectedMapWithMissing (Fin (restrictSize S)) where
  edgeInv := (restrictNum S).permCongr (restrictAlpha M S hS)
  edgeInv_invol d := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have : restrictAlpha M S hS (restrictAlpha M S hS ((restrictNum S).symm d)) =
        (restrictNum S).symm d := Subtype.ext (by simp [M.edgeInv_invol])
    rw [this]; simp
  edgeInv_ne d := by
    intro h
    simp only [Equiv.permCongr_apply] at h
    have h2 := (Equiv.eq_symm_apply _).mpr (by simpa using h)
    exact M.edgeInv_ne _ (by simpa using congrArg Subtype.val h2)
  rot := (restrictNum S).permCongr (retPerm M.rot S)
  missing := fun _ => False
  missing_edgeInv := fun _ => Iff.rfl
  tail := fun i => M.tail ((restrictNum S).symm i).1
  tail_iff := by
    intro d _
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact M.tail_iff _ (hm _)
  tail_missing := fun _ h => h.elim
  outer := restrictNum S ⟨o, ho⟩
  missing_outer := fun _ h => h.elim

/-- The embedding of the darts of the restriction. -/
def restrictEmb : Fin (restrictSize S) ↪ Fin N :=
  ⟨fun i => ((restrictNum S).symm i).1, fun _ _ h =>
    (restrictNum S).symm.injective (Subtype.ext h)⟩

omit hm in
@[simp] theorem restrictEmb_apply (i : Fin (restrictSize S)) :
    restrictEmb S i = ((restrictNum S).symm i).1 := rfl

omit hm in
theorem range_restrictEmb : Set.range (restrictEmb S) = S := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ((restrictNum S).symm i).2
  · intro hx; exact ⟨restrictNum S ⟨x, hx⟩, by simp⟩

theorem isRestriction_restrictMap :
    IsRestriction M (restrictMap M S hS hm o ho) (restrictEmb S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    simp [restrictMap, restrictEmb_apply]
  · intro d
    have hx : restrictEmb S d ∈ S := ((restrictNum S).symm d).2
    obtain ⟨h0, h1, h2⟩ := retTime_spec M.rot S hx
    refine ⟨retTime M.rot S (restrictEmb S d), h0, ?_, ?_⟩
    · simp [restrictMap, restrictEmb_apply, retMap]
    · intro j hj hjk hmem
      exact h2 j hj hjk ((Set.ext_iff.mp (range_restrictEmb S) _).mp hmem)
  · intro d
    simp [restrictMap, hm]
  · intro d
    simp [restrictMap, restrictEmb_apply]

theorem restrictMap_outer : (restrictMap M S hS hm o ho).outer = restrictNum S ⟨o, ho⟩ := rfl

/-- Existence of the restriction to an `edgeInv`-closed dart set with a prescribed marked dart. -/
theorem exists_restriction (hm : ∀ d, ¬ M.missing d) (S : Set (Fin N))
    (hS : ∀ x ∈ S, M.edgeInv x ∈ S) (o : Fin N) (ho : o ∈ S) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N),
      IsRestriction M M' ι ∧ Set.range ι = S ∧ ∃ o', ι o' = o ∧ M'.outer = o' :=
  ⟨restrictSize S, restrictMap M S hS hm o ho, restrictEmb S,
    isRestriction_restrictMap M S hS hm o ho, range_restrictEmb S,
    restrictNum S ⟨o, ho⟩, by simp, rfl⟩

end Construction

section Uniqueness

variable {M : DirectedMapWithMissing (Fin N)} {N₁ N₂ : ℕ} {M₁ : DirectedMapWithMissing (Fin N₁)}
  {M₂ : DirectedMapWithMissing (Fin N₂)} {ι₁ : Fin N₁ ↪ Fin N} {ι₂ : Fin N₂ ↪ Fin N}

/-- The first return is determined by the dart set: two restrictions with the same range have the
same rotation, in the sense that the images of corresponding darts agree. -/
theorem restriction_rot_eq (h₁ : IsRestriction M M₁ ι₁) (h₂ : IsRestriction M M₂ ι₂)
    (hr : Set.range ι₁ = Set.range ι₂) (a : Fin N₁) (b : Fin N₂) (hab : ι₁ a = ι₂ b) :
    ι₁ (M₁.rot a) = ι₂ (M₂.rot b) := by
  obtain ⟨k₁, hk₁, e₁, m₁⟩ := h₁.2.1 a
  obtain ⟨k₂, hk₂, e₂, m₂⟩ := h₂.2.1 b
  have mem₁ : M.rot^[k₁] (ι₁ a) ∈ Set.range ι₂ := hr ▸ ⟨_, e₁.symm⟩
  have mem₂ : M.rot^[k₂] (ι₂ b) ∈ Set.range ι₁ := hr ▸ ⟨_, e₂.symm⟩
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · exact absurd (hab ▸ mem₁) (m₂ k₁ hk₁ h)
  · subst h; rw [← e₁, ← e₂, hab]
  · exact absurd (hab ▸ mem₂) (m₁ k₂ hk₂ h)

/-- Uniqueness of the restriction up to `DIso`: two restrictions to the same dart set whose marked
(external) faces share a dart are isomorphic.  Hence the class of a restriction depends only on the
dart set `S` and the marked face. -/
theorem restriction_diso (h₁ : IsRestriction M M₁ ι₁) (h₂ : IsRestriction M M₂ ι₂)
    (hr : Set.range ι₁ = Set.range ι₂) {d₁ : Fin N₁} {d₂ : Fin N₂} (hd : ι₁ d₁ = ι₂ d₂)
    (o₁ : M₁.IsOuter d₁) (o₂ : M₂.IsOuter d₂) : Nonempty (DIso M₁ M₂) := by
  have hex : ∀ d, ∃ e, ι₂ e = ι₁ d := fun d => by
    have : ι₁ d ∈ Set.range ι₂ := hr ▸ ⟨d, rfl⟩
    exact this
  choose f hf using hex
  have hfi : Function.Injective f := fun a b h => ι₁.injective (by rw [← hf a, ← hf b, h])
  have hfb : Function.Bijective f := ⟨hfi, fun e => by
    have : ι₂ e ∈ Set.range ι₁ := hr ▸ ⟨e, rfl⟩
    obtain ⟨d, hd⟩ := this
    exact ⟨d, ι₂.injective (by rw [hf, hd])⟩⟩
  have hα : ∀ d, f (M₁.edgeInv d) = M₂.edgeInv (f d) := fun d => by
    apply ι₂.injective
    rw [hf, h₁.1, h₂.1, hf]
  have hρ : ∀ d, f (M₁.rot d) = M₂.rot (f d) := fun d => by
    apply ι₂.injective
    rw [hf]
    exact restriction_rot_eq h₁ h₂ hr d (f d) (hf d).symm
  have hφ : ∀ d, f (M₁.toCombinatorialMap.faceSucc d) = M₂.toCombinatorialMap.faceSucc (f d) := by
    intro d
    change f (M₁.rot.symm (M₁.edgeInv d)) = M₂.rot.symm (M₂.edgeInv (f d))
    rw [Equiv.eq_symm_apply, ← hρ, Equiv.apply_symm_apply, hα]
  have hfd : f d₁ = d₂ := ι₂.injective (by rw [hf, hd])
  refine ⟨{ e := Equiv.ofBijective f hfb
            edgeInv := hα
            rot := hρ
            missing := ?_
            tail := ?_
            outer := ?_ }⟩
  · intro d
    rw [h₁.2.2.1, h₂.2.2.1]
    simp [hf]
  · intro d
    rw [h₁.2.2.2, h₂.2.2.2]
    simp [hf]
  · intro d
    have e1 : M₁.IsOuter d ↔ M₁.toCombinatorialMap.faceSucc.SameCycle d₁ d :=
      ⟨fun h => o₁.symm.trans h, fun h => o₁.trans h⟩
    have e2 : M₂.IsOuter (f d) ↔ M₂.toCombinatorialMap.faceSucc.SameCycle d₂ (f d) :=
      ⟨fun h => o₂.symm.trans h, fun h => o₂.trans h⟩
    show M₁.IsOuter d ↔ M₂.IsOuter (f d)
    rw [e1, e2, ← hfd]
    exact sameCycle_iff_of_semiconj (Equiv.ofBijective f hfb) _ _ hφ d₁ d

end Uniqueness

end CutGlue

end BipolarBusemann

end
