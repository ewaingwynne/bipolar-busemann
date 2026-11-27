/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamRot

/-!
# The glue of two maps along a seam (packet CG7, part 6): the rotation cycles at the seam vertices

The seam vertices of `B` are the tail vertices of `bU 0, …, bU h` (with `bU h = bL 0`), those of `A`
the tail vertices of `aL h, …, aL 0` (with `aL h = yA`); they are pairwise distinct because the
runs are directed paths in an acyclic map.  Consequently the rotation cycle of `B` through
`sB (bU j)` ends with `bU j`, contains no other dart of `{bU t}` and at most one dart of
`{gB (bU t)}` (namely `sB (bU j) = gB (bU (j-1))` itself), and the same for `A`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

/-- The vertices of a directed path in an acyclic map are pairwise distinct. -/
theorem seq_inj {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hac : M.IsAcyclic)
    (v : ℕ → MapVertex M) (n : ℕ) (hs : ∀ t < n, M.directedStep (v t) (v (t + 1)))
    {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n) (h : v t = v t') : t = t' := by
  have key : ∀ t t' : ℕ, t < t' → t' ≤ n → v t ≠ v t' := by
    intro t t' hlt hle heq
    have : ∀ d, t + 1 + d ≤ n → Relation.TransGen M.directedStep (v t) (v (t + 1 + d)) := by
      intro d
      induction d with
      | zero => intro hd; exact Relation.TransGen.single (hs t (by omega))
      | succ d ih =>
        intro hd
        exact (ih (by omega)).tail (hs (t + 1 + d) (by omega))
    have h2 := this (t' - t - 1) (by omega)
    rw [show t + 1 + (t' - t - 1) = t' by omega, ← heq] at h2
    exact hac _ h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key t t' hlt ht' h
  · exact key t' t hlt ht h.symm

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem vtx_fA (x : Fin NA) :
    dartTailVertex A (C.fA x) = dartHeadVertex A x := FaceShape.vtx_phi A x

theorem vtx_fB (x : Fin NB) :
    dartTailVertex B (C.fB x) = dartHeadVertex B x := FaceShape.vtx_phi B x

theorem sameCycle_of_vtx_eq' {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {x y : Fin N}
    (h : dartTailVertex M x = dartTailVertex M y) : M.toCombinatorialMap.rot.SameCycle x y :=
  Quotient.exact h

theorem vtx_eq_of_sameCycle {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {x y : Fin N}
    (h : M.toCombinatorialMap.rot.SameCycle x y) : dartTailVertex M x = dartTailVertex M y :=
  Quotient.sound h

/-- The `t`-th seam vertex of `B`. -/
def vB (t : ℕ) : MapVertex B := dartTailVertex B (C.bU t)

theorem step_vB {t : ℕ} (ht : t < C.h) : B.directedStep (C.vB t) (C.vB (t + 1)) := by
  refine ⟨C.bU t, C.nmB _, C.tail_bU ht, rfl, ?_⟩
  change dartTailVertex B (B.toCombinatorialMap.edgeInv (C.bU t)) = dartTailVertex B (C.bU (t + 1))
  rw [← C.fB_bU, C.vtx_fB]
  rfl

theorem bU_cycle_inj {t t' : ℕ} (ht : t ≤ C.h) (ht' : t' ≤ C.h)
    (h : C.sB.SameCycle (C.bU t) (C.bU t')) : t = t' :=
  seq_inj C.acB C.vB C.h (fun _ hs => C.step_vB hs) ht ht' (vtx_eq_of_sameCycle h)

/-- The `t`-th seam vertex of `A` (counted from the source). -/
def vA (t : ℕ) : MapVertex A := dartTailVertex A (C.aL (C.h - t))

theorem step_vA {t : ℕ} (ht : t < C.h) : A.directedStep (C.vA t) (C.vA (t + 1)) := by
  have hk : C.h - t = (C.h - (t + 1)) + 1 := by omega
  refine ⟨C.gA (C.aL (C.h - (t + 1))), C.nmA _, C.tail_gA_aL (by omega), ?_, ?_⟩
  · change dartTailVertex A (C.gA (C.aL (C.h - (t + 1)))) = dartTailVertex A (C.aL (C.h - t))
    rw [hk, ← C.fA_aL]
    exact (C.vtx_fA _).symm
  · change dartTailVertex A (C.gA (C.gA (C.aL (C.h - (t + 1))))) = dartTailVertex A
      (C.aL (C.h - (t + 1)))
    rw [C.gA_gA]

theorem aL_cycle_inj {k k' : ℕ} (hk : k ≤ C.h) (hk' : k' ≤ C.h)
    (h : C.sA.SameCycle (C.aL k) (C.aL k')) : k = k' := by
  have h' : C.vA (C.h - k) = C.vA (C.h - k') := by
    unfold vA
    rw [Nat.sub_sub_self hk, Nat.sub_sub_self hk']
    exact vtx_eq_of_sameCycle h
  have := seq_inj C.acA C.vA C.h (fun _ hs => C.step_vA hs) (t := C.h - k) (t' := C.h - k')
    (by omega) (by omega) h'
  omega

/-! ### Rotation of the boundary darts -/

theorem sB_bU {j : ℕ} (hj : 1 ≤ j) : C.sB (C.bU j) = C.gB (C.bU (j - 1)) := by
  have e : C.fB.symm (C.bU j) = C.bU (j - 1) := by
    rw [Equiv.symm_apply_eq, C.fB_bU, Nat.sub_add_cancel hj]
  calc C.sB (C.bU j) = C.gB (C.gB (C.sB (C.bU j))) := (C.gB_gB _).symm
    _ = C.gB (C.fB.symm (C.bU j)) := by rw [C.sB_eq]
    _ = _ := by rw [e]

theorem sA_aL {k : ℕ} (hk : 1 ≤ k) : C.sA (C.aL k) = C.gA (C.aL (k - 1)) := by
  have e : C.fA.symm (C.aL k) = C.aL (k - 1) := by
    rw [Equiv.symm_apply_eq, C.fA_aL, Nat.sub_add_cancel hk]
  calc C.sA (C.aL k) = C.gA (C.gA (C.sA (C.aL k))) := (C.gA_gA _).symm
    _ = C.gA (C.fA.symm (C.aL k)) := by rw [C.sA_eq]
    _ = _ := by rw [e]

theorem sameCycle_gB_bU (t : ℕ) : C.sB.SameCycle (C.gB (C.bU t)) (C.bU (t + 1)) := by
  apply sameCycle_of_vtx_eq'
  change dartTailVertex B (B.toCombinatorialMap.edgeInv (C.bU t)) = _
  rw [← C.fB_bU, C.vtx_fB]
  rfl

theorem sameCycle_gA_aL (t : ℕ) : C.sA.SameCycle (C.gA (C.aL t)) (C.aL (t + 1)) := by
  apply sameCycle_of_vtx_eq'
  change dartTailVertex A (A.toCombinatorialMap.edgeInv (C.aL t)) = _
  rw [← C.fA_aL, C.vtx_fA]
  rfl

/-- `b` is on the left boundary of `B` (including its last dart `bL 0`). -/
def inSB (b : Fin NB) : Prop := ∃ j ≤ C.h, b = C.bU j

/-- `a` is on the right boundary of `A` (including `yA`). -/
def inSA (a : Fin NA) : Prop := ∃ k ≤ C.h, a = C.aL k

theorem inSB_iff {b : Fin NB} : C.inSB b ↔ C.hasB b ∨ b = C.bL 0 := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j C.h with h | h
    · exact Or.inl ⟨j, h, rfl⟩
    · rw [show j = C.h by omega, C.bU_h]; exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, hi.le, rfl⟩
    · exact ⟨C.h, le_rfl, C.bU_h.symm⟩

theorem inSA_iff {a : Fin NA} : C.inSA a ↔ C.hasA a ∨ a = C.yA := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_or_ge k C.h with h | h
    · exact Or.inl ⟨k, h, rfl⟩
    · rw [show k = C.h by omega, C.aL_h]; exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, hi.le, rfl⟩
    · exact ⟨C.h, le_rfl, C.aL_h.symm⟩

/-- Rotation cycle of `B` at the seam vertex `j`: it starts with `sB (bU j)`, ends with `bU j`, and
meets the boundary darts only there. -/
theorem cycB {j : ℕ} (hj : j ≤ C.h) :
    C.sB^[minimalPeriod C.sB (C.sB (C.bU j)) - 1] (C.sB (C.bU j)) = C.bU j ∧
    (∀ m < minimalPeriod C.sB (C.sB (C.bU j)) - 1, ¬ C.inSB (C.sB^[m] (C.sB (C.bU j)))) ∧
    (∀ m ≤ minimalPeriod C.sB (C.sB (C.bU j)) - 1, ∀ t < C.h,
      C.sB^[m] (C.sB (C.bU j)) = C.gB (C.bU t) → m = 0 ∧ t + 1 = j) := by
  set c := C.sB (C.bU j) with hc
  set p := minimalPeriod C.sB c with hp
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (by
    refine ⟨orderOf C.sB, orderOf_pos _, ?_⟩
    change C.sB^[orderOf C.sB] c = c
    rw [Equiv.Perm.iterate_eq_pow]; simp)
  have hlast : C.sB^[p - 1] c = C.bU j := by
    have h1 : C.sB (C.sB^[p - 1] c) = c := by
      rw [← Function.iterate_succ_apply' C.sB, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact Function.iterate_minimalPeriod
    have : C.sB (C.sB^[p - 1] c) = C.sB (C.bU j) := h1
    exact C.sB.injective this
  have hcyc : ∀ m, C.sB.SameCycle (C.bU j) (C.sB^[m] c) := by
    intro m
    have h1 : C.sB.SameCycle (C.bU j) c :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    exact h1.trans (shape_sameCycle C.sB c m)
  have hinj : ∀ m m', m < p → m' < p → C.sB^[m] c = C.sB^[m'] c → m = m' := fun m m' hm hm' h =>
    Function.iterate_injOn_Iio_minimalPeriod hm hm' h
  refine ⟨hlast, fun m hm hin => ?_, fun m hm t ht heq => ?_⟩
  · obtain ⟨t, ht, hteq⟩ := hin
    have h1 := hcyc m
    rw [hteq] at h1
    have := C.bU_cycle_inj hj ht h1
    subst this
    have : C.sB^[m] c = C.sB^[p - 1] c := by rw [hlast, hteq]
    have := hinj m (p - 1) (by omega) (by omega) this
    omega
  · have h1 := hcyc m
    rw [heq] at h1
    have h2 : C.sB.SameCycle (C.bU j) (C.bU (t + 1)) :=
      h1.trans (C.sameCycle_gB_bU t)
    have h3 := C.bU_cycle_inj hj (by omega) h2
    refine ⟨?_, h3.symm⟩
    have hj1 : 1 ≤ j := by omega
    have : C.sB^[m] c = C.sB^[0] c := by
      rw [heq]
      change _ = c
      rw [hc, C.sB_bU hj1, h3]
      simp
    exact hinj m 0 (by omega) hpos this

/-- The analogue of `cycB` for `A`. -/
theorem cycA {k : ℕ} (hk : k ≤ C.h) :
    C.sA^[minimalPeriod C.sA (C.sA (C.aL k)) - 1] (C.sA (C.aL k)) = C.aL k ∧
    (∀ m < minimalPeriod C.sA (C.sA (C.aL k)) - 1, ¬ C.inSA (C.sA^[m] (C.sA (C.aL k)))) ∧
    (∀ m ≤ minimalPeriod C.sA (C.sA (C.aL k)) - 1, ∀ t < C.h,
      C.sA^[m] (C.sA (C.aL k)) = C.gA (C.aL t) → m = 0 ∧ t + 1 = k) := by
  set c := C.sA (C.aL k) with hc
  set p := minimalPeriod C.sA c with hp
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (by
    refine ⟨orderOf C.sA, orderOf_pos _, ?_⟩
    change C.sA^[orderOf C.sA] c = c
    rw [Equiv.Perm.iterate_eq_pow]; simp)
  have hlast : C.sA^[p - 1] c = C.aL k := by
    have h1 : C.sA (C.sA^[p - 1] c) = c := by
      rw [← Function.iterate_succ_apply' C.sA, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact Function.iterate_minimalPeriod
    have : C.sA (C.sA^[p - 1] c) = C.sA (C.aL k) := h1
    exact C.sA.injective this
  have hcyc : ∀ m, C.sA.SameCycle (C.aL k) (C.sA^[m] c) := by
    intro m
    have h1 : C.sA.SameCycle (C.aL k) c :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    exact h1.trans (shape_sameCycle C.sA c m)
  have hinj : ∀ m m', m < p → m' < p → C.sA^[m] c = C.sA^[m'] c → m = m' := fun m m' hm hm' h =>
    Function.iterate_injOn_Iio_minimalPeriod hm hm' h
  refine ⟨hlast, fun m hm hin => ?_, fun m hm t ht heq => ?_⟩
  · obtain ⟨t, ht, hteq⟩ := hin
    have h1 := hcyc m
    rw [hteq] at h1
    have := C.aL_cycle_inj hk ht h1
    subst this
    have : C.sA^[m] c = C.sA^[p - 1] c := by rw [hlast, hteq]
    have := hinj m (p - 1) (by omega) (by omega) this
    omega
  · have h1 := hcyc m
    rw [heq] at h1
    have h2 : C.sA.SameCycle (C.aL k) (C.aL (t + 1)) :=
      h1.trans (C.sameCycle_gA_aL t)
    have h3 := C.aL_cycle_inj hk (by omega) h2
    refine ⟨?_, h3.symm⟩
    have hk1 : 1 ≤ k := by omega
    have : C.sA^[m] c = C.sA^[0] c := by
      rw [heq]
      change _ = c
      rw [hc, C.sA_aL hk1, h3]
      simp
    exact hinj m 0 (by omega) hpos this

end SeamCfg

end CutGlue

end BipolarBusemann

end
