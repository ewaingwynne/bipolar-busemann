module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallEmbed
public import BipolarBusemann.Frozen.Local.RFMapOn_toCombinatorialMap
public import BipolarBusemann.Frozen.Local.RFMapOn_map
public import BipolarBusemann.Frozen.Local.RFMapOn_mapIso
public import BipolarBusemann.Frozen.Local.RFMapOn_cls
public import BipolarBusemann.Frozen.Local.ballCls
public import BipolarBusemann.Frozen.Local.RFIso_symm
public import BipolarBusemann.Internal.KMSW.GlueIso
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound
public import DirectedDistances.PlanarMap.PlanarFaceCycleSpace

/-!
# Local planarity of balls (packet LL-Q1, part 1a)

The radius-`r` stub ball `A.ball r` of a planar finite rooted flagged map `A` is planar
(`ball_isPlanar`).  The ball keeps the darts at vertices within distance `r` and the stubs (far ends) of
their edges, with the rotation of `A` on the former and the identity on the stubs.

*Connectedness* of the ball is direct.  For the Euler characteristic we use the cycle-space criterion
(`eulerChar_eq_two_iff_range_faceBoundary_eq_cycleSpace`): a cycle of the ball vanishes on the stub edges
(a stub is a vertex of degree one), so it lifts to a cycle of `A` (`zlift`), which is a sum of faces of `A`
(`planar_cycle_eq_faceBoundary`); that face set is constant along the non-internal edges, hence descends to
the faces of the ball, which are glued from faces of `A` through the stubs (`Fstep`).

`repOf A r` is the class representative of the ball on `Fin N`, `N = |darts of the ball|`
(`repOf_cls`, `repOf_planar`); `card_keep`: if some dart lies outside `Reach r` of a connected map, the ball has
more than `r` darts.
-/

open DirectedDistances.PlanarMap

@[expose] public section

noncomputable section

namespace BipolarBusemann
namespace Internal.LocalLimit.PropsBall

open Internal.LocalLimit.Ball
open Classical

variable {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ)

theorem ball_edgeInv_val (x : {d // d ∈ A.Keep r}) : ((A.ball r).edgeInv x).1 = A.edgeInv x.1 := rfl

theorem ball_rot_of_mem {x : {d // d ∈ A.Keep r}} (hx : x.1 ∈ A.Reach r) :
    ((A.ball r).rot x).1 = A.rot x.1 := by
  simp [RFMapOn.ball, hx]

theorem ball_rot_of_not_mem {x : {d // d ∈ A.Keep r}} (hx : x.1 ∉ A.Reach r) :
    (A.ball r).rot x = x := by
  simp [RFMapOn.ball, hx]

theorem ball_rot_symm_of_mem {x : {d // d ∈ A.Keep r}} (hx : x.1 ∈ A.Reach r) :
    ((A.ball r).rot.symm x).1 = A.rot.symm x.1 := by
  simp [RFMapOn.ball, hx]

theorem ball_rot_symm_of_not_mem {x : {d // d ∈ A.Keep r}} (hx : x.1 ∉ A.Reach r) :
    (A.ball r).rot.symm x = x := by
  simp [RFMapOn.ball, hx]

theorem keep_of_reach {d : D} (h : d ∈ A.Reach r) : d ∈ A.Keep r := Or.inl h

theorem keep_edgeInv_of_reach {d : D} (h : d ∈ A.Reach r) : A.edgeInv d ∈ A.Keep r :=
  Or.inr ⟨d, h, rfl⟩

/-- Darts of the ball outside `Reach` have their partner in `Reach`. -/
theorem partner_mem_reach {x : {d // d ∈ A.Keep r}} (hx : x.1 ∉ A.Reach r) :
    A.edgeInv x.1 ∈ A.Reach r := by
  rcases x.2 with h | ⟨e, he, hex⟩
  · exact absurd h hx
  · rw [← hex, A.inv_invol]; exact he

theorem ball_rot_pow {x : {d // d ∈ A.Keep r}} (hx : x.1 ∈ A.Reach r) (i : ℕ) :
    (((A.ball r).rot ^ i) x).1 = (A.rot ^ i) x.1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hy : (((A.ball r).rot ^ i) x).1 ∈ A.Reach r := by
      rw [ih]; exact Reach_rot_pow A r hx i
    rw [pow_succ', Equiv.Perm.mul_apply, ball_rot_of_mem A r hy, ih, pow_succ',
      Equiv.Perm.mul_apply]

theorem ball_sameCycle_iff {x0 : {d // d ∈ A.Keep r}} (hx : x0.1 ∈ A.Reach r)
    (x : {d // d ∈ A.Keep r}) :
    (A.ball r).rot.SameCycle x0 x ↔ A.rot.SameCycle x0.1 x.1 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    have := ball_rot_pow A r hx i
    rw [hi] at this
    exact ⟨i, by rw [zpow_natCast, ← this]⟩
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    refine ⟨i, ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [ball_rot_pow A r hx i, hi]

/-- The relation of `IsConnected`, for the ball. -/
abbrev Rb : {d // d ∈ A.Keep r} → {d // d ∈ A.Keep r} → Prop := fun x y =>
  y = (A.ball r).toCombinatorialMap.rot x ∨ y = (A.ball r).toCombinatorialMap.rot.symm x ∨
    y = (A.ball r).toCombinatorialMap.edgeInv x ∨ y = (A.ball r).toCombinatorialMap.edgeInv.symm x

theorem reach_rot_pow (x : {d // d ∈ A.Keep r}) (i : ℕ) :
    Relation.ReflTransGen (Rb A r) x (((A.ball r).rot ^ i) x) := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.tail ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    left; rfl

/-- The root of the ball. -/
def rootE : {d // d ∈ A.Keep r} := ⟨A.root, keep_of_reach A r (root_mem_Reach A r)⟩

theorem ball_reach_root : ∀ {s : ℕ} (hs : s ≤ r) d (hd : d ∈ A.Reach s),
    Relation.ReflTransGen (Rb A r) (rootE A r) ⟨d, keep_of_reach A r (Reach_mono A hs hd)⟩ := by
  intro s
  induction s with
  | zero =>
    intro hs d hd
    obtain ⟨i, -, hi⟩ := (show A.rot.SameCycle A.root d from hd).exists_pow_eq'
    have : (⟨d, keep_of_reach A r (Reach_mono A hs hd)⟩ : {d // d ∈ A.Keep r}) =
        (((A.ball r).rot ^ i) (rootE A r)) := by
      apply Subtype.ext
      rw [ball_rot_pow A r (root_mem_Reach A r) i]
      exact hi.symm
    rw [this]
    exact reach_rot_pow A r _ i
  | succ s ih =>
    intro hs d hd
    have hs' : s ≤ r := by omega
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hd
    rcases hd with hd | ⟨e, he, hcyc⟩
    · exact ih hs' d hd
    · have h1 := ih hs' e he
      have heK : A.edgeInv e ∈ A.Keep r := keep_edgeInv_of_reach A r (Reach_mono A hs' he)
      have h2 : Relation.ReflTransGen (Rb A r) (rootE A r) ⟨A.edgeInv e, heK⟩ :=
        h1.tail (Or.inr (Or.inr (Or.inl rfl)))
      have hmem : A.edgeInv e ∈ A.Reach (s + 1) := by
        simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq]
        exact Or.inr ⟨e, he, Equiv.Perm.SameCycle.refl _ _⟩
      have hmemr : A.edgeInv e ∈ A.Reach r := Reach_mono A hs hmem
      obtain ⟨i, -, hi⟩ := hcyc.exists_pow_eq'
      have : (⟨d, keep_of_reach A r (Reach_mono A hs ((by
          simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inr ⟨e, he, hcyc⟩ : d ∈ A.Reach (s + 1))))⟩ : {d // d ∈ A.Keep r}) =
          (((A.ball r).rot ^ i) ⟨A.edgeInv e, heK⟩) := by
        apply Subtype.ext
        rw [ball_rot_pow A r hmemr i]
        exact hi.symm
      rw [this]
      exact h2.trans (reach_rot_pow A r _ i)

theorem ball_reach_all (x : {d // d ∈ A.Keep r}) :
    Relation.ReflTransGen (Rb A r) (rootE A r) x := by
  rcases x with ⟨d, hd⟩
  rcases hd with hd | ⟨e, he, rfl⟩
  · exact ball_reach_root A r le_rfl d hd
  · have h1 := ball_reach_root A r le_rfl e he
    exact h1.tail (Or.inr (Or.inr (Or.inl rfl)))

theorem ball_isConnected : (A.ball r).toCombinatorialMap.IsConnected := by
  have hsymm : ∀ x y, Rb A r x y → Rb A r y x := by
    intro x y h
    rcases h with h | h | h | h
    · right; left; rw [h]; simp
    · left; rw [h]; simp
    · right; right; left; rw [h]; exact ((A.ball r).toCombinatorialMap.edgeInv_invol x).symm
    · right; right; left; rw [h]; simp
  intro d e
  have h1 := (ball_reach_all A r d).swap
  have h2 : Relation.ReflTransGen (Rb A r) d (rootE A r) :=
    (Relation.ReflTransGen.mono (r := Function.swap (Rb A r)) (p := Rb A r)
      (fun a b h => hsymm _ _ h)) d (rootE A r) h1
  exact h2.trans (ball_reach_all A r e)

/-! ### Cycles of the ball are sums of faces of the ball -/

theorem vb_apply {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D')
    (c : EdgeSpace M) (v : CombinatorialMap.VertexQuotient M) :
    vertexBoundary M c v = ∑ d : D', if vertexClass M d = v then c (edgeClass M d) else 0 := by
  classical
  rfl

theorem vc_eq_iff {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (a b : D') :
    vertexClass M a = vertexClass M b ↔ M.rot.SameCycle a b :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid M.rot)

theorem ec_inv {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (d : D') :
    edgeClass M (M.edgeInv d) = edgeClass M d := by
  apply Quotient.sound
  exact (CombinatorialMap.edgeInv_sameCycle_iff M (M.edgeInv d) d).2
    (Or.inr (M.edgeInv_invol d).symm)

theorem fc_succ {D' : Type} [Fintype D'] [DecidableEq D'] (M : CombinatorialMap D') (d : D') :
    faceClass M (M.faceSucc d) = faceClass M d := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

/-- The dart function of the lift of a cycle of the ball to the ambient map. -/
def gfun (z : EdgeSpace (A.ball r).toCombinatorialMap) (d : D) : ZMod 2 :=
  if h : d ∈ A.Reach r ∧ A.edgeInv d ∈ A.Reach r then
    z (edgeClass (A.ball r).toCombinatorialMap ⟨d, keep_of_reach A r h.1⟩) else 0

theorem gfun_inv (z : EdgeSpace (A.ball r).toCombinatorialMap) (d : D) :
    gfun A r z (A.edgeInv d) = gfun A r z d := by
  by_cases h : d ∈ A.Reach r ∧ A.edgeInv d ∈ A.Reach r
  · have h' : A.edgeInv d ∈ A.Reach r ∧ A.edgeInv (A.edgeInv d) ∈ A.Reach r := by
      rw [A.inv_invol]; exact ⟨h.2, h.1⟩
    rw [gfun, gfun, dite_eq_left h, dite_eq_left h']
    have := ec_inv (A.ball r).toCombinatorialMap ⟨d, keep_of_reach A r h.1⟩
    rw [← this]
    rfl
  · have h' : ¬ (A.edgeInv d ∈ A.Reach r ∧ A.edgeInv (A.edgeInv d) ∈ A.Reach r) := by
      rw [A.inv_invol]; exact fun hh => h ⟨hh.2, hh.1⟩
    rw [gfun, gfun, dite_eq_right h, dite_eq_right h']

/-- The lift of a cycle of the ball to a cycle of the ambient map. -/
def zlift (z : EdgeSpace (A.ball r).toCombinatorialMap) : EdgeSpace A.toCombinatorialMap :=
  fun q => Quotient.lift (gfun A r z) (fun a b hab => by
    rcases (CombinatorialMap.edgeInv_sameCycle_iff A.toCombinatorialMap a b).1 hab with h | h
    · rw [h]
    · rw [h]; exact (gfun_inv A r z a).symm) q

theorem zlift_edge (z : EdgeSpace (A.ball r).toCombinatorialMap) (d : D) :
    zlift A r z (edgeClass A.toCombinatorialMap d) = gfun A r z d := rfl

theorem two_add_eq {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert a b; decide

theorem cycle_in_range (hA : A.toCombinatorialMap.IsPlanar)
    (z : EdgeSpace (A.ball r).toCombinatorialMap)
    (hz : vertexBoundary (A.ball r).toCombinatorialMap z = 0) :
    ∃ T : FaceSpace (A.ball r).toCombinatorialMap, faceBoundary (A.ball r).toCombinatorialMap T = z := by
  -- cycles vanish on non-internal edges
  have Z0 : ∀ x : {d // d ∈ A.Keep r}, x.1 ∉ A.Reach r →
      z (edgeClass (A.ball r).toCombinatorialMap x) = 0 := by
    intro x hx
    have h := congrFun hz (vertexClass (A.ball r).toCombinatorialMap x)
    rw [vb_apply] at h
    rw [Finset.sum_eq_single x] at h
    · simpa using h
    · intro y _ hy
      have : vertexClass (A.ball r).toCombinatorialMap y ≠ vertexClass (A.ball r).toCombinatorialMap x := by
        intro hyx
        rw [vc_eq_iff] at hyx
        exact hy (hyx.symm.eq_of_left (ball_rot_of_not_mem A r hx)).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ x) h
  have Z1 : ∀ x : {d // d ∈ A.Keep r}, ¬ (x.1 ∈ A.Reach r ∧ A.edgeInv x.1 ∈ A.Reach r) →
      z (edgeClass (A.ball r).toCombinatorialMap x) = 0 := by
    intro x hx
    by_cases h1 : x.1 ∈ A.Reach r
    · have h2 : A.edgeInv x.1 ∉ A.Reach r := fun h2 => hx ⟨h1, h2⟩
      have := Z0 ((A.ball r).toCombinatorialMap.edgeInv x) h2
      rwa [ec_inv] at this
    · exact Z0 x h1
  have gKeep : ∀ x : {d // d ∈ A.Keep r}, gfun A r z x.1 = z (edgeClass (A.ball r).toCombinatorialMap x) := by
    intro x
    by_cases h : x.1 ∈ A.Reach r ∧ A.edgeInv x.1 ∈ A.Reach r
    · rw [gfun, dite_eq_left h]
    · rw [gfun, dite_eq_right h, Z1 x h]
  -- the lifted chain is a cycle
  have hz' : vertexBoundary A.toCombinatorialMap (zlift A r z) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h d0 =>
      rw [vb_apply]
      show (∑ d : D, if vertexClass A.toCombinatorialMap d = vertexClass A.toCombinatorialMap d0 then
        gfun A r z d else 0) = 0
      by_cases hd0 : d0 ∈ A.Reach r
      · have hB := congrFun hz (vertexClass (A.ball r).toCombinatorialMap ⟨d0, keep_of_reach A r hd0⟩)
        rw [vb_apply, Pi.zero_apply] at hB
        have hvert : ∀ d, vertexClass A.toCombinatorialMap d = vertexClass A.toCombinatorialMap d0 →
            d ∈ A.Reach r := by
          intro d hd
          rw [vc_eq_iff] at hd
          obtain ⟨i, -, hi⟩ := hd.symm.exists_pow_eq'
          rw [← hi]; exact Reach_rot_pow A r hd0 i
        rw [← Finset.sum_filter_of_ne (p := fun d => d ∈ A.Keep r)
          (s := Finset.univ) (by
            intro d _ hne
            by_contra hnk
            apply hne
            rw [ite_eq_right]
            intro hv; exact hnk (keep_of_reach A r (hvert d hv)))]
        rw [Finset.sum_subtype (p := fun d => d ∈ A.Keep r) (Finset.univ.filter (fun d => d ∈ A.Keep r)) (by simp)
          (fun d => if vertexClass A.toCombinatorialMap d = vertexClass A.toCombinatorialMap d0 then
            gfun A r z d else 0)]
        convert hB using 2 with x
        have hiff : vertexClass A.toCombinatorialMap x.1 = vertexClass A.toCombinatorialMap d0 ↔
            vertexClass (A.ball r).toCombinatorialMap x =
              vertexClass (A.ball r).toCombinatorialMap ⟨d0, keep_of_reach A r hd0⟩ := by
          rw [vc_eq_iff, vc_eq_iff]
          have key := ball_sameCycle_iff A r (x0 := ⟨d0, keep_of_reach A r hd0⟩) hd0 x
          exact ⟨fun h => (key.2 h.symm).symm, fun h => (key.1 h.symm).symm⟩
        by_cases hx : vertexClass A.toCombinatorialMap x.1 = vertexClass A.toCombinatorialMap d0
        · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx), gKeep]
        · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.2 h))]
      · apply Finset.sum_eq_zero
        intro d _
        by_cases hv : vertexClass A.toCombinatorialMap d = vertexClass A.toCombinatorialMap d0
        · have hdn : d ∉ A.Reach r := by
            intro hd
            rw [vc_eq_iff] at hv
            obtain ⟨i, -, hi⟩ := hv.exists_pow_eq'
            exact hd0 (by rw [← hi]; exact Reach_rot_pow A r hd i)
          rw [ite_eq_left hv, gfun, dite_eq_right (fun h => hdn h.1)]
        · rw [ite_eq_right hv]
  obtain ⟨S, hS⟩ := planar_cycle_eq_faceBoundary A.toCombinatorialMap hA (zlift A r z) hz'
  have hSd : ∀ d : D, S (faceClass A.toCombinatorialMap d) +
      S (faceClass A.toCombinatorialMap (A.edgeInv d)) = gfun A r z d := by
    intro d
    have := congrFun hS (edgeClass A.toCombinatorialMap d)
    rwa [faceBoundary_apply] at this
  have Fstep : ∀ x : {d // d ∈ A.Keep r},
      S (faceClass A.toCombinatorialMap ((A.ball r).toCombinatorialMap.faceSucc x).1) =
        S (faceClass A.toCombinatorialMap x.1) := by
    intro x
    have hf : (A.ball r).toCombinatorialMap.faceSucc x =
        (A.ball r).rot.symm ((A.ball r).edgeInv x) := rfl
    by_cases hy : A.edgeInv x.1 ∈ A.Reach r
    · have : (((A.ball r).toCombinatorialMap.faceSucc x)).1 = A.toCombinatorialMap.faceSucc x.1 := by
        rw [hf]
        exact ball_rot_symm_of_mem A r (x := (A.ball r).edgeInv x) hy
      rw [this, fc_succ]
    · have hyy : (A.ball r).rot.symm ((A.ball r).edgeInv x) = (A.ball r).edgeInv x :=
        ball_rot_symm_of_not_mem A r (x := (A.ball r).edgeInv x) hy
      rw [hf, hyy]
      have h0 : gfun A r z x.1 = 0 := by
        rw [gfun, dite_eq_right (fun h => hy h.2)]
      have := hSd x.1
      rw [h0] at this
      exact two_add_eq this
  have Frespect : ∀ a b : {d // d ∈ A.Keep r},
      (A.ball r).toCombinatorialMap.faceSucc.SameCycle a b →
        S (faceClass A.toCombinatorialMap a.1) = S (faceClass A.toCombinatorialMap b.1) := by
    intro a b hab
    obtain ⟨i, -, hi⟩ := hab.exists_pow_eq'
    rw [← hi]
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Fstep]
      exact ih
  let T : FaceSpace (A.ball r).toCombinatorialMap :=
    fun f => Quotient.lift (fun x : {d // d ∈ A.Keep r} => S (faceClass A.toCombinatorialMap x.1))
      (fun a b hab => Frespect a b hab) f
  refine ⟨T, ?_⟩
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    show faceBoundary (A.ball r).toCombinatorialMap T (edgeClass (A.ball r).toCombinatorialMap x) = _
    rw [faceBoundary_apply]
    show S (faceClass A.toCombinatorialMap x.1) + S (faceClass A.toCombinatorialMap (A.edgeInv x.1)) = _
    rw [hSd, gKeep]
    rfl

/-- **The ball of a planar map is planar.**  Every cycle of the ball is a sum of faces of the ball: lift it
to a cycle of the ambient map (it vanishes on the non-internal edges), write it as a sum of ambient faces, and
observe that the faces of the ball are glued from ambient faces along the non-internal edges. -/
theorem ball_isPlanar (hA : A.toCombinatorialMap.IsPlanar) : (A.ball r).toCombinatorialMap.IsPlanar := by
  have : Nonempty {d // d ∈ A.Keep r} := ⟨rootE A r⟩
  refine ⟨ball_isConnected A r, ?_⟩
  rw [eulerChar_eq_two_iff_range_faceBoundary_eq_cycleSpace _ (ball_isConnected A r)]
  apply le_antisymm (faceBoundary_range_le_cycleSpace _)
  intro z hz
  exact cycle_in_range A r hA z (LinearMap.mem_ker.1 hz)

/-- Planarity is invariant under relabelling the darts. -/
theorem isPlanar_of_comm {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    (M : CombinatorialMap D₁) (N : CombinatorialMap D₂) (e : D₁ ≃ D₂)
    (hα : ∀ d, e (M.edgeInv d) = N.edgeInv (e d)) (hr : ∀ d, e (M.rot d) = N.rot (e d))
    (h : M.IsPlanar) : N.IsPlanar := by
  obtain ⟨hc, he⟩ := h
  have hphi : ∀ d, e (M.faceSucc d) = N.faceSucc (e d) := by
    intro d
    show e (M.rot.symm (M.edgeInv d)) = N.rot.symm (N.edgeInv (e d))
    rw [QMap.comm_symm e hr, hα]
  refine ⟨?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    refine Relation.ReflTransGen.lift e (fun u v huv => ?_) x y (hc x y)
    rcases huv with h | h | h | h <;> subst h
    · exact Or.inl (hr u)
    · exact Or.inr (Or.inl (QMap.comm_symm e hr u))
    · exact Or.inr (Or.inr (Or.inl (hα u)))
    · exact Or.inr (Or.inr (Or.inr (QMap.comm_symm e hα u)))
  · have hv : M.numVertices = N.numVertices := by
      unfold CombinatorialMap.numVertices
      exact (@Nat.card_eq_fintype_card _ _).symm.trans
        ((Nat.card_congr (Quotient.congr e (fun x y => QMap.sameCycle_iff_of_comm e hr x y))).trans
          (@Nat.card_eq_fintype_card _ _))
    have hed : M.numEdges = N.numEdges := by
      unfold CombinatorialMap.numEdges
      exact (@Nat.card_eq_fintype_card _ _).symm.trans
        ((Nat.card_congr (Quotient.congr e (fun x y => QMap.sameCycle_iff_of_comm e hα x y))).trans
          (@Nat.card_eq_fintype_card _ _))
    have hf : M.numFaces = N.numFaces := by
      unfold CombinatorialMap.numFaces
      exact (@Nat.card_eq_fintype_card _ _).symm.trans
        ((Nat.card_congr (Quotient.congr e (fun x y => QMap.sameCycle_iff_of_comm e hphi x y))).trans
          (@Nat.card_eq_fintype_card _ _))
    unfold CombinatorialMap.eulerChar at he ⊢
    rw [← hv, ← hed, ← hf]
    exact he

/-- The representative of the ball class on `Fin N`, `N` the number of darts of the ball. -/
def repOf : RFMap (Fintype.card {d // d ∈ A.Keep r}) :=
  (A.ball r).map (Fintype.equivFin {d // d ∈ A.Keep r})

theorem repOf_cls : (repOf A r).cls = ballCls A r :=
  cls_eq_of_iso _ _ ((A.ball r).mapIso (Fintype.equivFin _)).symm

/-- **Local planarity of a ball.**  The radius-`r` ball class of a planar finite rooted flagged map is the
class of a planar map on `Fin N`. -/
theorem repOf_planar (hA : A.toCombinatorialMap.IsPlanar) : (repOf A r).toCombinatorialMap.IsPlanar := by
  refine isPlanar_of_comm (A.ball r).toCombinatorialMap _ (Fintype.equivFin _) ?_ ?_ (ball_isPlanar A r hA)
  · intro d; simp [repOf, RFMapOn.map, RFMapOn.toCombinatorialMap, Equiv.permCongr_apply]
  · intro d; simp [repOf, RFMapOn.map, RFMapOn.toCombinatorialMap, Equiv.permCongr_apply]

/-! ### The ball of a map with an uncovered dart has more than `r` darts -/

theorem reach_ssub (hconn : A.toCombinatorialMap.IsConnected) {j : ℕ} (o : D) (ho : o ∉ A.Reach j) :
    ∃ d ∈ A.Reach (j + 1), d ∉ A.Reach j := by
  by_contra hno
  push Not at hno
  have hclosed : ∀ x y, (y = A.rot x ∨ y = A.rot.symm x ∨ y = A.edgeInv x ∨ y = A.edgeInv.symm x) →
      x ∈ A.Reach j → y ∈ A.Reach j := by
    intro x y hxy hx
    rcases hxy with rfl | rfl | rfl | rfl
    · exact (Reach_rot_iff A j x).1 hx
    · exact (Reach_rot_iff A j _).2 (by simpa using hx)
    · apply hno
      simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨x, hx, Equiv.Perm.SameCycle.refl _ _⟩
    · have : A.edgeInv.symm x = A.edgeInv x := (Equiv.symm_apply_eq _).2 (A.inv_invol x).symm
      rw [this]
      apply hno
      simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨x, hx, Equiv.Perm.SameCycle.refl _ _⟩
  have hroot : A.root ∈ A.Reach j := by
    have : ∀ s, A.root ∈ A.Reach s := fun s => root_mem_Reach A s
    exact this j
  have hall : ∀ y, y ∈ A.Reach j := by
    intro y
    have := hconn A.root y
    induction this with
    | refl => exact hroot
    | tail _ h ih => exact hclosed _ _ h ih
  exact ho (hall o)

theorem card_reach (hconn : A.toCombinatorialMap.IsConnected) (o : D) (ho : o ∉ A.Reach r) :
    ∀ j ≤ r, j + 1 ≤ (Finset.univ.filter (fun d => d ∈ A.Reach j)).card := by
  intro j
  induction j with
  | zero =>
    intro _
    exact Finset.card_pos.2 ⟨A.root, by simp [root_mem_Reach]⟩
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    obtain ⟨d, hd1, hd2⟩ := reach_ssub A hconn (j := j) o (fun h => ho (Reach_mono A (by omega) h))
    have : (Finset.univ.filter (fun d => d ∈ A.Reach j)) ⊂
        (Finset.univ.filter (fun d => d ∈ A.Reach (j + 1))) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, by simpa using hd1, by simpa using hd2⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Reach_mono A (by omega) hx
    have := Finset.card_lt_card this
    omega

theorem card_keep (hconn : A.toCombinatorialMap.IsConnected) (o : D) (ho : o ∉ A.Reach r) :
    r < Fintype.card {d // d ∈ A.Keep r} := by
  have h1 := card_reach A r hconn o ho r le_rfl
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun d => d ∈ A.Reach r)) ⊆ (Finset.univ.filter (fun d => d ∈ A.Keep r)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact keep_of_reach A r hx
  have := Finset.card_le_card this
  omega

end Internal.LocalLimit.PropsBall
end BipolarBusemann
end
