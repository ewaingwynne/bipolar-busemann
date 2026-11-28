module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.Section4.BR2QPlane
public import BipolarBusemann.Internal.Section4.QEmb
public import BipolarBusemann.Internal.Transport.MirrorVtx

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 2: the mirror as a quiver embedding

Carriers (named explicitly, ERRATA R6): `PlaneSubV ξ E` is the plane quiver of `ξ` restricted to the edges
with times in `E` (a type synonym of `Vtx ξ`).

* `mirrorSubQEmb I E : QEmb (PlaneSubV ξ E) (PlaneSubV η (I.tm '' E))`: the mirror isomorphism `I` of plane
  maps is an isomorphism of the restricted plane quivers (`I.vtxHom_bijective`, restricted to the time sets).
  In particular `IsBusemann` is preserved (`QEmb.isBusemann_iff`).
* `reach_mirror`: directed reachability inside the edges `E` is carried to reachability inside `I.tm '' E`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open Quiver Relation

variable {ξ η : ℤ → Step}

/-- A plane vertex, viewed in the restricted plane quiver of the times `E` (ERRATA R6: the carrier is named). -/
abbrev toSub (η : ℤ → Step) (E : Set ℤ) (v : Vtx η) : PlaneSubV η E := v

/-- The mirror isomorphism on the arrows of the restricted plane quivers. -/
def mirrorSubHom (I : MirrorPlaneIso ξ η) (E : Set ℤ) (a b : PlaneSubV ξ E) :
    (a ⟶ b) ≃ (toSub η (I.tm '' E) (I.vtx (a : Vtx ξ)) ⟶ toSub η (I.tm '' E) (I.vtx (b : Vtx ξ))) where
  toFun e := ⟨I.tm e.1, ⟨e.1, e.2.1, rfl⟩,
    by rw [← I.vtx_mk (e.1, false)]; exact congrArg I.vtx e.2.2.1,
    by rw [← I.vtx_mk (e.1, true)]; exact congrArg I.vtx e.2.2.2⟩
  invFun e := ⟨I.tm.symm e.1, Set.mem_image_equiv.1 e.2.1,
    I.vtx_bijective.1 ((I.vtx_mk_symm e.1 false).trans e.2.2.1),
    I.vtx_bijective.1 ((I.vtx_mk_symm e.1 true).trans e.2.2.2)⟩
  left_inv e := Subtype.ext (I.tm.symm_apply_apply e.1)
  right_inv e := Subtype.ext (I.tm.apply_symm_apply e.1)

/-- **The mirror is an isomorphism of the restricted plane quivers.** -/
def mirrorSubQEmb (I : MirrorPlaneIso ξ η) (E : Set ℤ) :
    QEmb (PlaneSubV ξ E) (PlaneSubV η (I.tm '' E)) where
  f a := toSub η (I.tm '' E) (I.vtx (a : Vtx ξ))
  inj := I.vtx_bijective.1
  hom a b := mirrorSubHom I E a b
  surj_inc w _ := by
    obtain ⟨v, hv⟩ := I.vtx_bijective.2 (w : Vtx η)
    exact ⟨v, hv⟩

theorem mirrorSubQEmb_f (I : MirrorPlaneIso ξ η) (E : Set ℤ) (a : PlaneSubV ξ E) :
    (mirrorSubQEmb I E).f a = toSub η (I.tm '' E) (I.vtx (a : Vtx ξ)) := rfl


/-- The mirror embedding, with the image time set `E'` given by `I.tm '' E = E'`. -/
def mirrorSubQEmb' (I : MirrorPlaneIso ξ η) {E E' : Set ℤ} (h : I.tm '' E = E') :
    QEmb (PlaneSubV ξ E) (PlaneSubV η E') := by
  subst h
  exact mirrorSubQEmb I E

theorem mirrorSubQEmb'_f (I : MirrorPlaneIso ξ η) {E E' : Set ℤ} (h : I.tm '' E = E')
    (a : PlaneSubV ξ E) : (mirrorSubQEmb' I h).f a = toSub η E' (I.vtx (a : Vtx ξ)) := by
  subst h
  rfl

/-- One restricted plane step is carried by the mirror. -/
theorem subStep_mirror (I : MirrorPlaneIso ξ η) {E : Set ℤ} {v w : Vtx ξ}
    (h : ∃ t ∈ E, (Quot.mk (Glue ξ) (t, false) : Vtx ξ) = v ∧ (Quot.mk (Glue ξ) (t, true) : Vtx ξ) = w) :
    ∃ t ∈ I.tm '' E, (Quot.mk (Glue η) (t, false) : Vtx η) = I.vtx v ∧
      (Quot.mk (Glue η) (t, true) : Vtx η) = I.vtx w := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact ⟨I.tm t, ⟨t, ht, rfl⟩, rfl, rfl⟩

/-- Directed reachability inside the edges `E` is carried to reachability inside `I.tm '' E`. -/
theorem reach_mirror (I : MirrorPlaneIso ξ η) {E : Set ℤ} {v w : Vtx ξ}
    (h : ReflTransGen (fun a b : Vtx ξ => ∃ t ∈ E, (Quot.mk (Glue ξ) (t, false) : Vtx ξ) = a ∧
      (Quot.mk (Glue ξ) (t, true) : Vtx ξ) = b) v w) :
    ReflTransGen (fun a b : Vtx η => ∃ t ∈ I.tm '' E, (Quot.mk (Glue η) (t, false) : Vtx η) = a ∧
      (Quot.mk (Glue η) (t, true) : Vtx η) = b) (I.vtx v) (I.vtx w) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (subStep_mirror I hs)

end BipolarBusemann.Internal.Section4

end
