/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallWindow
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Frozen.Local.LocalMap_ofRooted
public import BipolarBusemann.Frozen.Local.rfRootedAt
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.KMSW.KIso

/-!
# Rooted points of a stage and of a representative (packet LL-B5, deliverable 2, part 1)

* `locOf ζ m j`: the point of `LocalMap` given by the stage `stageN ζ m` rooted at the tail dart of
  the edge `λ_j`;
* `rfIso_of_diso`, `rfIso_of_kiso`: the rooted systems of a representative `M` are isomorphic to
  those of an isomorphic representative, resp. of the state `s` of a `KIso s M`;
* `tails_sum`: if `K : KIso (stageN ζ m) M` and `M` has no missing edges, the sum over the
  non-missing tail darts `d` of `M` of `f (ofRooted (rfRootedAt M d))` is the sum over `j ≤ m` of
  `f (locOf ζ m j)`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

noncomputable section

open scoped ENNReal

namespace BipolarBusemann

namespace Internal.LocalLimit.Limit

open Ball KState
open scoped Classical

/-- The point of `LocalMap` of the stage `stageN ζ m` rooted at the tail dart of `λ_j`. -/
def locOf (ζ : ℕ → Step) (m j : ℕ) (hj : j ≤ m) : LocalMap :=
  LocalMap.ofRooted (kRF (stageN ζ m) (good_stageN ζ m) (rootFin ζ m j hj))

/-- The one-sided step sequence of a list (padded with `east`). -/
def stepSeq (w : List Step) : ℕ → Step := fun i => w.getD i Step.east

theorem range_map_stepSeq (w : List Step) : (List.range w.length).map (stepSeq w) = w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [stepSeq, List.getD_eq_getElem?_getD, h2]

theorem stageN_stepSeq (w : List Step) : stageN (stepSeq w) w.length = runSteps w := by
  rw [stageN_eq_runSteps, range_map_stepSeq]

theorem ofRooted_eq_of_iso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) :
    LocalMap.ofRooted A = LocalMap.ofRooted B :=
  Subtype.ext (funext fun r => (ballCls_eq_of_iso A B h r).symm)

/-- An isomorphism of directed maps with missing edges gives an isomorphism of the rooted
systems at corresponding darts. -/
def rfIso_of_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (D : DIso M M') (d : Fin N) :
    RFIso (rfRootedAt M d) (rfRootedAt M' (D.e d)) where
  e := D.e
  edgeInv x := D.edgeInv x
  rot x := D.rot x
  missing x := by
    show decide (M.missing x) = decide (M'.missing (D.e x))
    exact decide_eq_decide.2 (D.missing x)
  tail x := by
    show decide (M.tail x) = decide (M'.tail (D.e x))
    exact decide_eq_decide.2 (D.tail x)
  root := rfl

theorem kisoEh_symm_faceSucc {N : ℕ} {s : KState} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso s M) (h : Good s) (x : Fin N) :
    Thm25.kisoEh K (M.toCombinatorialMap.faceSucc.symm x) =
      (kmapCM s h).faceSucc.symm (Thm25.kisoEh K x) := by
  rw [Equiv.eq_symm_apply, kmapCM_faceSucc, ← Thm25.kisoEh_phi K h, Equiv.apply_symm_apply]

/-- The rooted system of a representative is isomorphic to the rooted system of the state. -/
def rfIso_of_kiso {N : ℕ} {s : KState} {M : DirectedMapWithMissing (Fin N)} (K : KIso s M)
    (h : Good s) (d : Fin N) :
    RFIso (rfRootedAt M d) (kRF s h (Thm25.kisoEh K d)) where
  e := Thm25.kisoEh K
  edgeInv x := Thm25.kisoEh_alpha K x
  rot x := by
    show Thm25.kisoEh K (M.rot x) = (kmapCM s h).rot (Thm25.kisoEh K x)
    rw [Thm25.rot_eq M.toCombinatorialMap, Thm25.rot_eq (kmapCM s h), Thm25.kisoEh_alpha K,
      kisoEh_symm_faceSucc K h]
    rfl
  missing x := by
    have h1 := K.missing x
    have h2 := edge_missing_iff (s := s) (d := (K.e x).1) (K.e x).2
    show decide (M.missing x) = (s.edge ((Thm25.kisoEh K x).1 / 2)).missing
    have h3 : (s.edge ((K.e x).1 / 2)).missing = true ↔ M.missing x := by
      rw [← h2]; exact h1.symm
    change (s.edge ((K.e x).1 / 2)).missing = true ↔ M.missing x at h3
    cases hb : (s.edge ((Thm25.kisoEh K x).1 / 2)).missing
    · have : ¬ M.missing x := fun hm => by
        have := h3.2 hm
        change (s.edge ((Thm25.kisoEh K x).1 / 2)).missing = true at this
        rw [hb] at this; exact Bool.noConfusion this
      simpa using this
    · have := h3.1 hb
      simpa using this
  tail x := by
    show decide (M.tail x) =
      decide ((Thm25.kisoEh K x).1 % 2 = 0 ∧ (s.edge ((Thm25.kisoEh K x).1 / 2)).missing = false)
    refine decide_eq_decide.2 ?_
    rw [K.tail x]
    exact presentFwd_iff (K.e x).2
  root := rfl

theorem edge_present_of_kiso {N : ℕ} {ζ : ℕ → Step} {m : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) (hM : ∀ d, ¬ M.missing d) {x : ℕ}
    (hx : x < 2 * (stageN ζ m).E.length) : ((stageN ζ m).edge (x / 2)).missing = false := by
  set y : Fin N := (Thm25.kisoEh K).symm ⟨x, hx⟩ with hy
  have hv : (K.e y).1 = x := by
    have := congrArg Fin.val ((Thm25.kisoEh K).apply_symm_apply ⟨x, hx⟩)
    exact this
  have h1 := K.missing y
  rw [hv] at h1
  have h2 := edge_missing_iff (s := stageN ζ m) hx
  cases hb : ((stageN ζ m).edge (x / 2)).missing
  · rfl
  · exact absurd (h1.2 (h2.2 hb)) (hM y)

/-- The darts `2 λ_j` (`j ≤ m`) are exactly the non-missing tail darts. -/
theorem tails_sum {N : ℕ} (ζ : ℕ → Step) (m : ℕ) {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) (hM : ∀ d, ¬ M.missing d) (f : LocalMap → ℝ≥0∞) :
    ∑' d : {d : Fin N // M.tail d ∧ ¬ M.missing d}, f (LocalMap.ofRooted (rfRootedAt M d.1)) =
      ∑ j : Fin (m + 1), f (locOf ζ m j (by omega)) := by
  have hg := good_stageN ζ m
  have hroot : ∀ j : Fin (m + 1), (Thm25.kisoEh K).symm (rootFin ζ m j (by omega)) ∈
      {d : Fin N | M.tail d ∧ ¬ M.missing d} := by
    intro j
    refine ⟨?_, hM _⟩
    rw [K.tail, presentFwd_iff (K.e _).2]
    have hv : (K.e ((Thm25.kisoEh K).symm (rootFin ζ m j (by omega)))).1 = 2 * lamId ζ j := by
      have := congrArg Fin.val ((Thm25.kisoEh K).apply_symm_apply (rootFin ζ m j (by omega)))
      exact this
    rw [hv]
    refine ⟨by omega, ?_⟩
    have := edge_present_of_kiso K hM (x := 2 * lamId ζ j) (by
      have := lamId_lt_ext ζ (t := j) (k := m) (by omega); omega)
    simpa using this
  let e : Fin (m + 1) ≃ {d : Fin N // M.tail d ∧ ¬ M.missing d} :=
    Equiv.ofBijective (fun j => ⟨(Thm25.kisoEh K).symm (rootFin ζ m j (by omega)), hroot j⟩)
      ⟨fun j j' h => by
        have h1 := congrArg Subtype.val h
        have h2 := (Thm25.kisoEh K).symm.injective h1
        have h3 : 2 * lamId ζ j = 2 * lamId ζ j' := congrArg Fin.val h2
        exact Fin.ext (lamId_inj ζ (by omega)), fun d => by
        obtain ⟨hd, hdm⟩ := d.2
        have hx := (K.tail d.1).1 hd
        have hlt := (K.e d.1).2
        rw [presentFwd_iff hlt] at hx
        have hkv : (K.e d.1).1 = (Thm25.kisoEh K d.1).1 := rfl
        rw [hkv] at hx hlt
        obtain ⟨i, him, hi⟩ := present_is_lam ζ m ((Thm25.kisoEh K d.1).1 / 2) (by omega) hx.2
        refine ⟨⟨i, by omega⟩, Subtype.ext ?_⟩
        apply (Thm25.kisoEh K).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        show 2 * lamId ζ i = _
        omega⟩
  rw [← Equiv.tsum_eq e, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := ofRooted_eq_of_iso (rfIso_of_kiso K hg ((Thm25.kisoEh K).symm (rootFin ζ m j (by omega))))
  simp only [Equiv.apply_symm_apply] at this
  exact this

end Internal.LocalLimit.Limit

end BipolarBusemann

end
