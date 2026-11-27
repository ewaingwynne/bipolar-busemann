/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStep
public import BipolarBusemann.Internal.Quadrant.BeadCount
public import BipolarBusemann.Internal.Quadrant.StructureMap
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Frozen.KMSW.KSubDM
public import BipolarBusemann.Frozen.KMSW.KIso
public import BipolarBusemann.Internal.KMSW.Thm25Iso

/-!
# Restriction of the later stages to the stage at a cut time (packet G78b, deliverable 3, part 3)

`stage_firstRet`: for `k ≥ m` the first return of the rotation of `stageN ζ k` to the darts of `stageN ζ m`
is the rotation of `stageN ζ m` (iteration of the one-step lemma).  `ksubDM_of_kiso`: a map `KIso` to the stage
`m` at a cut time, with the marked dart on the prescribed dart `o`, is a `KSubDM` of every later stage for the
edges `< m + 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem stage_firstRet {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (m : ℕ) :
    ∀ k, m ≤ k → ∀ d, d < 2 * (stageN ζ m).E.length → ∀ z, (stageN ζ m).leftNb d = some z →
      (stageN ζ k).FirstRet (2 * (stageN ζ m).E.length) d z := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro d _ z hz; exact KState.FirstRet.one hz
  | succ k hmk ih =>
    intro d hd z hz
    have hEk : (stageN ζ m).E.length ≤ (stageN ζ k).E.length := KState.stageN_E_mono ζ hmk
    refine KState.FirstRet.trans (s := stageN ζ k) (n' := 2 * (stageN ζ k).E.length)
      (by omega) ?_ (by omega) (ih d hd z hz)
    exact KState.step_restrict (KState.good_stageN ζ k) (ζ k) (LL_nil hL k) (LL_nil hL (k + 1))

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

/-- A map `KIso` to the stage `m` at a cut time is the restriction of every later stage to the edges
`< m + 1`, with the prescribed marked dart. -/
theorem ksubDM_of_kiso {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (K : KIso (stageN ζ m) M) {k : ℕ} (hk : m ≤ k)
    {o : ℕ} (ho : (K.e M.outer).1 = o) :
    Nonempty (KSubDM (stageN ζ k) {e | e < m + 1} ∅ o M) := by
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
            outer := by rw [hev]; exact ho }⟩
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

end BipolarBusemann.Internal.Quadrant

end
