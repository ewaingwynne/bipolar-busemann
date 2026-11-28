/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideVert
public import BipolarBusemann.Internal.Quadrant.BeadRestrictUnique
public import BipolarBusemann.Internal.Quadrant.BeadRestrictFR
public import BipolarBusemann.Internal.CutGlue.Restrict

/-!
# Prop 3.7, geometry, step 5: restrictions of a restriction of the stage (packet G5b; S37.6)

* `stage_iter_return`: the `j`-fold first return of a restriction `M'` of a state `s` is a first return
  of `s` to the darts of the intermediate restrictions, with the intermediate darts being iterates;
* `ksubDM_comp`: a restriction `M` of a map `M'` which is itself a restriction of the state `s`
  (`KSubDM s Dbead ∅ o₁ M'`), to the darts with edge id in `D ⊆ Dbead`, is a restriction
  of `s` (`KSubDM s D ∅ o M`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue

section Comp

variable {s : KState} {N : ℕ} {Dbead : Set ℕ} {o1 : ℕ} {M' : DirectedMapWithMissing (Fin N)}

/-- The `j`-fold first return of a restriction of the state is a first return of the state. -/
theorem stage_iter_return (K1 : KSubDM s Dbead ∅ o1 M') (y : Fin N) (j : ℕ) :
    ∃ T : ℕ, (j = 0 → T = 0) ∧ (0 < j → 0 < T) ∧ s.rotIter? T (K1.e y).1 = some (K1.e (M'.rot^[j] y)).1 ∧
      ∀ t, 0 < t → t < T → ∀ z, s.rotIter? t (K1.e y).1 = some z →
        ¬ (z < 2 * s.E.length ∧ z / 2 ∈ Dbead) ∨
          ∃ i, 0 < i ∧ i < j ∧ z = (K1.e (M'.rot^[i] y)).1 := by
  induction j with
  | zero =>
    refine ⟨0, fun _ => rfl, fun h => absurd h (by omega), ?_, fun t ht htT => absurd htT (by omega)⟩
    simp [KState.rotIter?]
  | succ j ih =>
    obtain ⟨T, hz0, hpos, hT, hmin⟩ := ih
    obtain ⟨m, hm, hrot, hmm⟩ := K1.rot (M'.rot^[j] y)
    refine ⟨T + m, fun h => by omega, fun _ => by omega, ?_, ?_⟩
    · rw [KState.rotIter_add, hT]
      simp only [Option.bind_some]
      rw [hrot, Function.iterate_succ_apply']
    · intro t ht htT z hz
      by_cases h1 : t < T
      · rcases hmin t ht h1 z hz with h | ⟨i, hi0, hij, hiz⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi0, by omega, hiz⟩
      · by_cases h2 : t = T
        · subst h2
          rw [hT] at hz
          have hz' : z = (K1.e (M'.rot^[j] y)).1 := (Option.some.inj hz).symm
          have hj0 : 0 < j := by
            by_contra hj
            have := hz0 (by omega)
            omega
          exact Or.inr ⟨j, hj0, by omega, hz'⟩
        · obtain ⟨t', rfl⟩ : ∃ t', t = T + t' := ⟨t - T, by omega⟩
          rw [KState.rotIter_add, hT] at hz
          simp only [Option.bind_some] at hz
          exact Or.inl (hmm t' (by omega) (by omega) z hz)

/-- **Restriction of a restriction.**  A restriction `M` of `M'` to the darts with edge id in `D ⊆ Dbead`,
where `M'` is a restriction of the state `s` to the edges `Dbead`, is the restriction of `s` to `D`. -/
theorem ksubDM_comp {N' : ℕ} {M : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
    (hR : IsRestriction M' M ι) (K1 : KSubDM s Dbead ∅ o1 M') {D : Set ℕ} (hD : D ⊆ Dbead)
    (hrange : ∀ x, x ∈ Set.range ι ↔ (K1.e x).1 / 2 ∈ D) {o : ℕ}
    (ho : (K1.e (ι M.outer)).1 = o) : Nonempty (KSubDM s D ∅ o M) := by
  let f : Fin N' → {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} := fun x =>
    ⟨(K1.e (ι x)).1, (K1.e (ι x)).2.1, (hrange _).mp ⟨x, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b h
    have h1 : (f a).1 = (f b).1 := congrArg Subtype.val h
    have h2 : K1.e (ι a) = K1.e (ι b) := Subtype.ext h1
    exact ι.injective (K1.e.injective h2)
  have hsurj : Function.Surjective f := by
    intro y
    set z : Fin N := K1.e.symm ⟨y.1, y.2.1, hD y.2.2⟩ with hz
    have hzv : (K1.e z).1 = y.1 := congrArg Subtype.val (K1.e.apply_symm_apply _)
    have hzr : z ∈ Set.range ι := (hrange z).mpr (by rw [hzv]; exact y.2.2)
    obtain ⟨x, hx⟩ := hzr
    exact ⟨x, Subtype.ext (by simp only [f]; rw [hx]; exact hzv)⟩
  let e : Fin N' ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hev : ∀ x, (e x).1 = (K1.e (ι x)).1 := fun x => rfl
  have hmiss : ∀ x, M.missing x ↔ ((e x).1 / 2 ∈ (∅ : Set ℕ) ∨ (s.E[(e x).1 / 2]?.map ERec.missing) = some true) := by
    intro x
    rw [hR.2.2.1 x, K1.missing, hev]
  refine ⟨⟨e, ?_, ?_, hmiss, ?_, by rw [hev]; exact ho⟩⟩
  · intro x
    rw [hev, hev, hR.1, K1.edgeInv]
  · intro x
    obtain ⟨j, hj, hjrot, hjmin⟩ := hR.2.1 x
    obtain ⟨T, hz0, hpos, hT, hmin⟩ := stage_iter_return K1 (ι x) j
    refine ⟨T, hpos hj, ?_, ?_⟩
    · rw [hev, hT, hjrot, hev]
    · intro t ht htT z hz
      rw [hev] at hz
      rcases hmin t ht htT z hz with h | ⟨i, hi0, hij, hiz⟩
      · rintro ⟨h1, h2⟩
        exact h ⟨h1, hD h2⟩
      · rintro ⟨h1, h2⟩
        apply hjmin i hi0 hij
        rw [hrange]
        rw [← hiz]
        exact h2
  · intro x
    rw [hR.2.2.2 x, K1.tail, hev, ← hR.2.2.1 x]

end Comp

end BipolarBusemann.Internal.Quadrant

end
