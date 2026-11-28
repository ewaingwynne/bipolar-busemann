/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideBdy
public import BipolarBusemann.Internal.Quadrant.Prop37SideKSub
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStage

/-!
# Prop 3.7, geometry, step 14: restrictions with explicit dart bijections (packet G5b; S37.6)

Versions of `ksubDM_of_kiso` and `ksubDM_comp` that expose the dart bijection of the restriction
(`ksubDM_of_kiso_val`, `ksubDM_comp_val`), needed to compare edge ids.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue

theorem ksubDM_of_kiso_val {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (K : KIso (stageN ζ m) M) {k : ℕ} (hk : m ≤ k)
    {o : ℕ} (ho : (K.e M.outer).1 = o) :
    ∃ K1 : KSubDM (stageN ζ k) {e | e < m + 1} ∅ o M, ∀ x, (K1.e x).1 = (K.e x).1 := by
  have hEm : (stageN ζ m).E.length = m + 1 := E_length_at_cut hL hA
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
  have hEk : (stageN ζ m).E.length ≤ (stageN ζ k).E.length := KState.stageN_E_mono ζ hk
  have hs := KState.good_stageN ζ m
  have hiff : ∀ d : ℕ, d < 2 * (stageN ζ m).E.length ↔
      (d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ {e : ℕ | e < m + 1}) := fun d => by
    simp only [Set.mem_setOf_eq]; omega
  let e : Fin N ≃ {d : ℕ // d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ {e : ℕ | e < m + 1}} :=
    K.e.trans (Equiv.subtypeEquivRight hiff)
  have hev : ∀ x, (e x).1 = (K.e x).1 := fun x => rfl
  have hdm : ∀ x, (K.e x).1 < 2 * (stageN ζ m).E.length := fun x => (K.e x).2
  have hmissm : ∀ x, ¬ M.missing x := by
    intro x hx
    have h1 := (K.missing x).mp hx
    have hd := hdm x
    rw [KState.missing_iff hd] at h1
    have := (hpres ((K.e x).1 / 2) (by have := hd; omega)).1
    rw [this] at h1
    exact absurd h1 (by simp)
  refine ⟨{ e := e
            edgeInv := fun x => by rw [hev, hev]; exact K.edgeInv x
            rot := ?_
            missing := ?_
            tail := ?_
            outer := by rw [hev]; exact ho }, fun x => rfl⟩
  · intro x
    set g := M.toCombinatorialMap.faceSucc.symm x with hg
    have hgx : M.toCombinatorialMap.faceSucc g = x := by simp [hg]
    have h1 := K.phi g
    rw [hgx] at h1
    have hl : (stageN ζ m).leftNb (K.e x).1 = some (K.e (M.rot x)).1 := by
      have := KState.leftNb_of_phi hs (g := (K.e g).1) (by have := hdm g; omega) h1
      rw [this, Thm25.rot_eq M.toCombinatorialMap x, K.edgeInv g]
    obtain ⟨m', hm', hrot, hmin⟩ := stage_firstRet hL m k hk _ (by have := hdm x; omega) _ hl
    refine ⟨m', hm', by rw [hev, hev]; exact hrot, ?_⟩
    intro j hj hj' y hy hy2
    rw [hev] at hy
    apply hmin j hj hj' y hy
    have := hy2.2
    simp only [Set.mem_setOf_eq] at this
    omega
  · intro x
    constructor
    · intro hm; exact absurd hm (hmissm x)
    · rintro (h | h)
      · exact absurd h (by simp)
      · exfalso
        have hd : (e x).1 < 2 * (stageN ζ k).E.length := (e x).2.1
        rw [KState.missing_iff hd] at h
        have hlt : (e x).1 / 2 < (stageN ζ m).E.length := by
          have := (e x).2.2; simp only [Set.mem_setOf_eq] at this; omega
        have := KState.stageN_present ζ hk hlt (hpres ((e x).1 / 2) hlt).1
        rw [this] at h
        exact absurd h (by simp)
  · intro x
    rw [K.tail x, KState.presentFwd_iff (hdm x)]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨h1, hmissm x⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, (hpres _ (by have := hdm x; omega)).1⟩


section Comp

variable {s : KState} {N : ℕ} {Dbead : Set ℕ} {o1 : ℕ} {M' : DirectedMapWithMissing (Fin N)}

/-- **Restriction of a restriction.**  A restriction `M` of `M'` to the darts with edge id in `D ⊆ Dbead`,
where `M'` is a restriction of the state `s` to the edges `Dbead`, is the restriction of `s` to `D`. -/
theorem ksubDM_comp_val {N' : ℕ} {M : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
    (hR : IsRestriction M' M ι) (K1 : KSubDM s Dbead ∅ o1 M') {D : Set ℕ} (hD : D ⊆ Dbead)
    (hrange : ∀ x, x ∈ Set.range ι ↔ (K1.e x).1 / 2 ∈ D) {o : ℕ}
    (ho : (K1.e (ι M.outer)).1 = o) : ∃ K2 : KSubDM s D ∅ o M, ∀ x, (K2.e x).1 = (K1.e (ι x)).1 := by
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
  refine ⟨⟨e, ?_, ?_, hmiss, ?_, by rw [hev]; exact ho⟩, fun x => rfl⟩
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
