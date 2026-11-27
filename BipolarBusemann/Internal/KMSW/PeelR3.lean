module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR2

/-!
# Edge deletion for `Plan.mkMap`: connectivity, acyclicity, outer cycle (packet K5c, part 3)

* `Plan.isConnected_keptCM`: the peeled map is connected, if all the junction darts are connected to one dart
  (a retraction of the deleted darts onto it);
* `Plan.keptB_isAcyclic`: the peeled map is acyclic (the vertex map `ν` of `M`);
* `Plan.mkMap_outerList_val`, `Plan.isCycleList_mkMap`: the external list of the peeled map is the new
  external list, a `φ`-cycle.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

theorem getElem_map_eq {α β : Type*} (f : α → β) {l : List α} {l' : List β} (h : l.map f = l')
    (i : ℕ) (hi : i < l.length) : f l[i] = l'[i]'(h ▸ by simpa using hi) := by
  subst h; simp

namespace Plan

/-- Connectivity in the peeled map. -/
def KConn (h : P.OK M) (x y : P.Kept M) : Prop :=
  Relation.ReflTransGen (fun a b : P.Kept M => b = (keptCM h).rot a ∨ b = (keptCM h).rot.symm a ∨
    b = (keptCM h).edgeInv a ∨ b = (keptCM h).edgeInv.symm a) x y

/-- Connectivity between surviving darts, given as plain darts. -/
def KConnD (h : P.OK M) (x y : D) : Prop :=
  ∃ (hx : ¬ P.rem M x) (hy : ¬ P.rem M y), KConn h ⟨x, hx⟩ ⟨y, hy⟩

theorem KConn.refl (h : P.OK M) (x : P.Kept M) : KConn h x x := Relation.ReflTransGen.refl

theorem KConn.trans {h : P.OK M} {x y z : P.Kept M} (h1 : KConn h x y) (h2 : KConn h y z) :
    KConn h x z := Relation.ReflTransGen.trans h1 h2

theorem KConn.single {h : P.OK M} {x y : P.Kept M}
    (hxy : y = (keptCM h).rot x ∨ y = (keptCM h).rot.symm x ∨ y = (keptCM h).edgeInv x ∨
      y = (keptCM h).edgeInv.symm x) : KConn h x y := Relation.ReflTransGen.single hxy

theorem KConn.symm {h : P.OK M} {x y : P.Kept M} (hxy : KConn h x y) : KConn h y x := by
  have hs : Std.Symm (fun a b : P.Kept M => b = (keptCM h).rot a ∨ b = (keptCM h).rot.symm a ∨
      b = (keptCM h).edgeInv a ∨ b = (keptCM h).edgeInv.symm a) := by
    refine ⟨fun a b hab => ?_⟩
    rcases hab with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  unfold KConn at hxy ⊢
  exact Std.Symm.symm _ _ hxy

theorem KConn.rot {h : P.OK M} (x : P.Kept M) : KConn h x ((keptCM h).rot x) :=
  KConn.single (Or.inl rfl)

theorem KConn.alpha {h : P.OK M} (x : P.Kept M) : KConn h x ((keptCM h).edgeInv x) :=
  KConn.single (Or.inr (Or.inr (Or.inl rfl)))

theorem KConn.psi {h : P.OK M} (x : P.Kept M) : KConn h x (keptPsi h x) := by
  have h1 : (keptCM h).rot (keptPsi h x) = keptAlpha M P x := by
    show (keptAlpha M P * (keptPsi h)⁻¹) (keptPsi h x) = _
    simp
  have h2 : KConn h x (keptAlpha M P x) := KConn.alpha x
  have h3 : KConn h (keptPsi h x) (keptAlpha M P x) := h1 ▸ KConn.rot (keptPsi h x)
  exact h2.trans h3.symm

/-- **Connectivity of the peeled map**: a retraction of the deleted darts onto the dart `r₀`. -/
theorem isConnected_keptCM (h : P.OK M) (hJ : Junc M P) (hconn : M.B.toCombinatorialMap.IsConnected)
    (r₀ : P.Kept M)
    (hJC : ∀ e : P.Kept M, P.rem M (M.B.toCombinatorialMap.faceSucc e.1) →
      KConn h (keptAlpha M P e) r₀) : (keptCM h).IsConnected := by
  classical
  let ρ : D → P.Kept M := fun d => if hd : ¬ P.rem M d then ⟨d, hd⟩ else r₀
  have hρk : ∀ d (hd : ¬ P.rem M d), ρ d = ⟨d, hd⟩ := fun d hd => by simp [ρ, hd]
  have hρr : ∀ d, P.rem M d → ρ d = r₀ := fun d hd => by simp [ρ, hd]
  have hrot : ∀ x : D, KConn h (ρ x) (ρ (M.B.toCombinatorialMap.rot x)) := by
    intro x
    by_cases hx : P.rem M x
    · rw [hρr x hx]
      by_cases hy : P.rem M (M.B.toCombinatorialMap.rot x)
      · rw [hρr _ hy]; exact KConn.refl h _
      · rw [hρk _ hy]
        have hk : ¬ P.rem M (M.B.toCombinatorialMap.edgeInv (M.B.toCombinatorialMap.rot x)) :=
          fun hh => hy ((P.rem_edgeInv M _).mp hh)
        have := hJC (keptAlpha M P ⟨_, hy⟩) (by
          show P.rem M (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv _))
          rw [FaceShape.phi_apply, M.B.toCombinatorialMap.edgeInv_invol]
          simpa using hx)
        have e1 : keptAlpha M P (keptAlpha M P ⟨_, hy⟩) = ⟨_, hy⟩ :=
          Subtype.ext (M.B.toCombinatorialMap.edgeInv_invol _)
        rw [e1] at this
        exact this.symm
    · rw [hρk x hx]
      by_cases hy : P.rem M (M.B.toCombinatorialMap.rot x)
      · rw [hρr _ hy]
        rcases rot_cases h hJ ⟨x, hx⟩ with ⟨hk, -⟩ | ⟨-, -, -, e, he, hre⟩
        · exact absurd hy hk
        · have h1 : KConn h ⟨x, hx⟩ ((keptCM h).rot ⟨x, hx⟩) := KConn.rot _
          have h2 : (keptCM h).rot ⟨x, hx⟩ = keptAlpha M P e := Subtype.ext hre
          rw [h2] at h1
          exact h1.trans (hJC e he)
      · rw [hρk _ hy]
        rcases rot_cases h hJ ⟨x, hx⟩ with ⟨-, h2⟩ | ⟨hr, -⟩
        · have : (keptCM h).rot ⟨x, hx⟩ = ⟨_, hy⟩ := Subtype.ext h2
          rw [← this]; exact KConn.rot _
        · exact absurd hr hy
  have halpha : ∀ x : D, KConn h (ρ x) (ρ (M.B.toCombinatorialMap.edgeInv x)) := by
    intro x
    by_cases hx : P.rem M x
    · rw [hρr x hx, hρr _ (rem_of_edgeInv hx)]; exact KConn.refl h _
    · have hy : ¬ P.rem M (M.B.toCombinatorialMap.edgeInv x) := fun hh => hx ((P.rem_edgeInv M x).mp hh)
      rw [hρk x hx, hρk _ hy]
      exact KConn.alpha (h := h) ⟨x, hx⟩
  have hstep : ∀ x y : D, (y = M.B.toCombinatorialMap.rot x ∨ y = M.B.toCombinatorialMap.rot.symm x ∨
      y = M.B.toCombinatorialMap.edgeInv x ∨ y = M.B.toCombinatorialMap.edgeInv.symm x) →
      KConn h (ρ x) (ρ y) := by
    intro x y hxy
    rcases hxy with rfl | rfl | rfl | rfl
    · exact hrot x
    · have := hrot (M.B.toCombinatorialMap.rot.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · exact halpha x
    · have := halpha (M.B.toCombinatorialMap.edgeInv.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
  have hpath : ∀ x y : D, Relation.ReflTransGen (fun x y : D =>
      y = M.B.toCombinatorialMap.rot x ∨ y = M.B.toCombinatorialMap.rot.symm x ∨
      y = M.B.toCombinatorialMap.edgeInv x ∨ y = M.B.toCombinatorialMap.edgeInv.symm x) x y →
      KConn h (ρ x) (ρ y) := by
    intro x y hxy
    induction hxy with
    | refl => exact KConn.refl h _
    | tail _ hb ih => exact ih.trans (hstep _ _ hb)
  intro a b
  have := hpath a.1 b.1 (hconn a.1 b.1)
  rw [hρk _ a.2, hρk _ b.2] at this
  exact this

/-- The vertex map `ν` of the peeled map into the vertices of `M`. -/
noncomputable def vtxMap (h : P.OK M) (hJ : Junc M P) :
    CombinatorialMap.VertexQuotient (keptCM h) → CombinatorialMap.VertexQuotient M.B.toCombinatorialMap :=
  Quotient.map (sa := Equiv.Perm.SameCycle.setoid (keptCM h).rot)
    (sb := Equiv.Perm.SameCycle.setoid M.B.toCombinatorialMap.rot) Subtype.val
    (fun a b hab => sameCycle_rot_of_keptRot hJ hab)

theorem keptB_isAcyclic (h : P.OK M) (hJ : Junc M P) (hA : M.B.IsAcyclic) : (keptB h).IsAcyclic := by
  intro w hw
  have hstep : ∀ a b, (keptB h).directedStep a b → M.B.directedStep (vtxMap h hJ a) (vtxMap h hJ b) := by
    rintro a b ⟨d, -, ht, rfl, rfl⟩
    exact ⟨d.1, h.1 d.1, ht, rfl, rfl⟩
  exact hA _ (Relation.TransGen.lift (vtxMap h hJ) hstep w w hw)

theorem mkMap_outerList_val (h : P.OK M) (hk1 : ∀ d ∈ P.UL', ¬ P.rem M d)
    (hk2 : ∀ d ∈ P.UR', ¬ P.rem M d) (hk3 : ∀ d ∈ P.LR', ¬ P.rem M d)
    (hk4 : ∀ d ∈ P.LL', ¬ P.rem M d) :
    ((mkMap h).outerList).map Subtype.val = P.newOuter M := by
  have e1 := map_val_liftKept_of (M := M) (P := P) hk1
  have e2 := map_val_liftKept_of (M := M) (P := P) hk2
  have e3 := map_val_liftKept_of (M := M) (P := P) hk3
  have e4 := map_val_liftKept_of (M := M) (P := P) hk4
  have eα : ∀ d : P.Kept M, (((mkMap h).B.edgeInv d : P.Kept M) : D) =
      M.B.toCombinatorialMap.edgeInv d.1 := fun _ => rfl
  simp only [outerList, newOuter, List.map_append, List.map_reverse, List.map_map]
  show (liftKept M P P.UL').map Subtype.val ++ (liftKept M P P.UR').map Subtype.val ++
    (List.map (Subtype.val ∘ (mkMap h).B.edgeInv) (liftKept M P P.LR')).reverse ++
    (List.map (Subtype.val ∘ (mkMap h).B.edgeInv) (liftKept M P P.LL')).reverse = _
  have eα' : (Subtype.val ∘ (mkMap h).B.edgeInv : P.Kept M → D) =
      M.B.toCombinatorialMap.edgeInv ∘ Subtype.val := funext eα
  rw [eα', ← List.map_map, ← List.map_map, e1, e2, e3, e4]

theorem isCycleList_mkMap (h : P.OK M) (hk1 : ∀ d ∈ P.UL', ¬ P.rem M d)
    (hk2 : ∀ d ∈ P.UR', ¬ P.rem M d) (hk3 : ∀ d ∈ P.LR', ¬ P.rem M d)
    (hk4 : ∀ d ∈ P.LL', ¬ P.rem M d) (hnd : (P.newOuter M).Nodup) (hne : P.newOuter M ≠ []) :
    IsCycleList (keptCM h).faceSucc (mkMap h).outerList := by
  have hv := mkMap_outerList_val h hk1 hk2 hk3 hk4
  have hlen : (mkMap h).outerList.length = (P.newOuter M).length := by
    rw [← hv, List.length_map]
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [h0] at hv; simp at hv; exact hne hv
  · rw [← hv] at hnd; exact List.Nodup.of_map _ hnd
  · intro i hi
    rw [keptCM_faceSucc]
    apply Subtype.ext
    have hi' : i < (P.newOuter M).length := hlen ▸ hi
    have hmod : (i + 1) % (mkMap h).outerList.length < (mkMap h).outerList.length :=
      Nat.mod_lt _ (by omega)
    have g1 := getElem_map_eq Subtype.val hv i hi
    have g0 : ∀ j j' (hj : j < (mkMap h).outerList.length) (hj' : j' < (P.newOuter M).length),
        j = j' → ((mkMap h).outerList[j]).1 = (P.newOuter M)[j'] := by
      intro j j' hj hj' e
      subst e
      exact getElem_map_eq Subtype.val hv j hj
    have g2 := g0 ((i + 1) % (mkMap h).outerList.length) ((i + 1) % (P.newOuter M).length) hmod
      (Nat.mod_lt _ (by omega)) (by rw [hlen])
    rw [keptPsi_val, g1, g2]
    unfold psi
    rw [if_pos (List.getElem_mem hi')]
    exact List.formPerm_apply_getElem _ hnd i hi'

end Plan

end QMap

end BipolarBusemann

end
