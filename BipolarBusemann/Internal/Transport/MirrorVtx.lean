module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorVtxGlue
public import BipolarBusemann.Internal.Transport.MirrorPlane
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx

/-!
# The mirror plane isomorphism: vertices and quiver (packet LL-T4d2, part 2)

* `MirrorPlaneIso ξ η`: a `MirrorSel` together with `glue_iff`;
* `MirrorPlaneIso.vtx`, `MirrorPlaneIso.vtx_bijective`: the vertex bijection `Vtx ξ ≃ Vtx η`;
* `MirrorPlaneIso.vtxHom`, `MirrorPlaneIso.vtxHom_bijective`: the quiver isomorphism;
* `mirrorPlaneIso_of_ballOfPlane_eq`, `ae_mirrorPlaneIso`: existence.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The mirror isomorphism of plane maps: the selector correspondence of `MirrorSel` together with the
transport of vertex gluing (II-1). -/
structure MirrorPlaneIso (ξ η : ℤ → Step) extends MirrorSel ξ η where
  glue_iff : ∀ p q : ℤ × Bool, Glue ξ p q ↔ Glue η (tm p.1, p.2) (tm q.1, q.2)

/-- II-1, deterministic core. -/
theorem mirrorPlaneIso_of_ballOfPlane_eq {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η)
    {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    Nonempty (MirrorPlaneIso ξ η) := by
  obtain ⟨tm, h0, htm⟩ := exists_tm hξ hη h1 h2
  have htm' : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j) := htm
  exact ⟨⟨⟨tm, h0, leftOutPlane_transport h1 h2 htm', rightOutPlane_transport h1 h2 htm',
    leftInPlane_transport h1 h2 htm', rightInPlane_transport h1 h2 htm'⟩,
    glue_iff_of_tmData hξ hη h1 h2 htm'⟩⟩

/-- Almost surely, `ξ` and its mirror coupling `Ψ ξ` are related by a `MirrorPlaneIso`. -/
theorem ae_mirrorPlaneIso (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, Nonempty (MirrorPlaneIso ξ (Transport.Psi ξ)) := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hV hiso hVΨ
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  exact mirrorPlaneIso_of_ballOfPlane_eq hV hVΨ hx hiso

namespace MirrorPlaneIso

variable {ξ η : ℤ → Step} (I : MirrorPlaneIso ξ η)

/-- On the endpoint pairs, `Quot.mk` identifications are exactly `Glue` (which is an equivalence). -/
theorem quot_eq_iff_glue (ξ : ℤ → Step) (p q : ℤ × Bool) :
    (Quot.mk (Glue ξ) p : Vtx ξ) = Quot.mk (Glue ξ) q ↔ Glue ξ p q := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have key : ∀ x y : ℤ × Bool, Relation.EqvGen (Glue ξ) x y →
      ∃ a₀ : ℤ, a₀ ≤ min x.1 y.1 ∧ ∀ a ≤ a₀,
        endId (shiftSeq ξ a) (x.1 - a).toNat x.2 = endId (shiftSeq ξ a) (y.1 - a).toNat y.2 := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨a, ha, he⟩ := hxy
      exact ⟨a, ha, fun a' ha' => glue_mono ξ a a' ha' x.1 y.1 (le_trans ha (min_le_left _ _))
        (le_trans ha (min_le_right _ _)) x.2 y.2 he⟩
    | refl x => exact ⟨min x.1 x.1, le_rfl, fun _ _ => rfl⟩
    | symm x y _ ih =>
      obtain ⟨a₀, ha₀, he⟩ := ih
      exact ⟨a₀, by rwa [min_comm], fun a ha => (he a ha).symm⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨a₁, ha₁, he₁⟩ := ih1
      obtain ⟨a₂, ha₂, he₂⟩ := ih2
      refine ⟨min a₁ a₂, le_min ?_ ?_, fun a ha => ?_⟩
      · exact le_trans (min_le_left _ _) (le_trans ha₁ (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans ha₂ (min_le_right _ _))
      · exact (he₁ a (le_trans ha (min_le_left _ _))).trans
          (he₂ a (le_trans ha (min_le_right _ _)))
  obtain ⟨a₀, ha₀, he⟩ := key p q (Quot.eqvGen_exact h)
  exact ⟨a₀, ha₀, he a₀ le_rfl⟩

/-- The vertex map. -/
def vtx : Vtx ξ → Vtx η :=
  Quot.map (fun p : ℤ × Bool => (I.tm p.1, p.2)) (fun p q h => (I.glue_iff p q).1 h)

@[simp] theorem vtx_mk (p : ℤ × Bool) :
    I.vtx (Quot.mk (Glue ξ) p) = Quot.mk (Glue η) (I.tm p.1, p.2) := rfl

/-- **The vertex map is a bijection.** -/
theorem vtx_bijective : Function.Bijective I.vtx := by
  constructor
  · intro v w
    induction v using Quot.ind with | _ p => ?_
    induction w using Quot.ind with | _ q => ?_
    intro h
    exact (quot_eq_iff_glue ξ p q).2 ((I.glue_iff p q).2 ((quot_eq_iff_glue η _ _).1 h))
  · intro w
    induction w using Quot.ind with | _ q => ?_
    refine ⟨Quot.mk _ (I.tm.symm q.1, q.2), ?_⟩
    exact congrArg (fun a => (Quot.mk (Glue η) (a, q.2) : Vtx η)) (I.tm.apply_symm_apply q.1)

/-- The vertex bijection as an equivalence. -/
def vtxEquiv : Vtx ξ ≃ Vtx η := Equiv.ofBijective I.vtx I.vtx_bijective

/-- The edge map on the quiver of the plane map. -/
def vtxHom {v w : Vtx ξ} (j : v ⟶ w) : I.vtx v ⟶ I.vtx w :=
  ⟨I.tm j.1, congrArg I.vtx j.2.1, congrArg I.vtx j.2.2⟩

theorem vtx_mk_symm (j : ℤ) (σ : Bool) :
    I.vtx (Quot.mk (Glue ξ) (I.tm.symm j, σ)) = (Quot.mk (Glue η) (j, σ) : Vtx η) :=
  congrArg (fun a => (Quot.mk (Glue η) (a, σ) : Vtx η)) (I.tm.apply_symm_apply j)

/-- **The quiver isomorphism**: `vtxHom` is bijective on each hom set. -/
theorem vtxHom_bijective (v w : Vtx ξ) :
    Function.Bijective (fun j : v ⟶ w => I.vtxHom j) := by
  constructor
  · intro j j' h
    apply Subtype.ext
    exact I.tm.injective (congrArg Subtype.val h)
  · intro j'
    refine ⟨⟨I.tm.symm j'.1, ?_, ?_⟩, ?_⟩
    · apply I.vtx_bijective.1
      exact (I.vtx_mk_symm j'.1 false).trans j'.2.1
    · apply I.vtx_bijective.1
      exact (I.vtx_mk_symm j'.1 true).trans j'.2.2
    · apply Subtype.ext
      exact I.tm.apply_symm_apply j'.1

end MirrorPlaneIso

end BipolarBusemann

end
