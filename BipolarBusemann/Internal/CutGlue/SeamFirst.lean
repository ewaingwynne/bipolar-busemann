/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamReturn

/-!
# The glue of two maps along a seam (packet CG7, part 8): the first-return theorems

`firstRet_A`: the first return of the rotation of the glue to the darts coming from `A` is the
rotation of `A`; `firstRet_B`: the same for `B`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem iA_gA_aL {k : ℕ} (hk : 1 ≤ k) (hkh : k ≤ C.h) :
    C.iA (C.sA (C.aL k)) = C.iB (C.bU (C.h - k)) := by
  rw [C.sA_aL hk, C.iB_bU (by omega)]
  congr 3
  omega

theorem firstRet_A (a : Fin NA) : FirstRet C.rotP (Set.range C.iA) (C.iA a) (C.iA (C.sA a)) := by
  by_cases hS : C.inSA a
  swap
  · have hS' := C.not_inSA_iff.mp hS
    exact ⟨1, one_pos, by rw [Function.iterate_one, C.rotP_iA hS'.1 hS'.2],
      fun j hj hj1 => by omega⟩
  obtain ⟨k, hk, rfl⟩ := hS
  rcases Nat.lt_or_ge k C.h with hkh | hkh
  · -- the seam dart `aL k`, `k < h`
    have hj1 : 1 ≤ C.h - k := by omega
    obtain ⟨hr1, hr2, hr3⟩ := C.retB_run (j := C.h - k) (n := minimalPeriod C.sB
      (C.sB (C.bU (C.h - k))) - 1) (by omega) rfl
    obtain ⟨hlast, hb, hc⟩ := C.cycB (j := C.h - k) (by omega)
    set n := minimalPeriod C.sB (C.sB (C.bU (C.h - k))) - 1 with hn
    set c := C.sB (C.bU (C.h - k)) with hcdef
    have hcb : c = C.gB (C.bU (C.h - 1 - k)) := by
      rw [hcdef, C.sB_bU hj1]; congr 2; omega
    have h0 : C.iA (C.aL k) = C.iB c := by rw [hcb]; exact C.iA_aL hkh
    rcases Nat.lt_or_ge (C.h - k) C.h with hjh | hjh
    · -- `k ≥ 1`
      have hk1 : 1 ≤ k := by omega
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0' | h0'
        · exfalso
          rw [h0'] at hlast
          have hc' : c = C.bU (C.h - k) := hlast
          rw [hcb] at hc'
          have := C.tail_bU hjh
          rw [← hc'] at this
          exact C.not_tail_gB_bU (by omega) this
        · exact h0'
      refine ⟨n, hn0, ?_, fun j hj hjn => ?_⟩
      · rw [h0, hr1, C.iA_gA_aL hk1 hkh.le]
      · rw [h0, C.walkB c j (fun m hm => hb m (by omega))]
        exact hr2 j hjn (Or.inl hj)
    · -- `k = 0`
      have hk0 : k = 0 := by omega
      have hjh' : C.h - k = C.h := by omega
      refine ⟨n + 1, by omega, ?_, fun j hj hjn => ?_⟩
      · rw [Function.iterate_succ_apply', h0, hr1, hjh', C.bU_h, C.rotP_iB_bL, hk0]
      · rw [h0, C.walkB c j (fun m hm => hb m (by omega))]
        rcases Nat.lt_or_ge j n with hjn' | hjn'
        · exact hr2 j hjn' (Or.inl hj)
        · have : j = n := by omega
          subst this
          rw [hlast]
          exact hr3 hjh' hj
  · -- `a = yA`
    have hkh' : k = C.h := by omega
    subst hkh'
    obtain ⟨hr1, hr2, hr3⟩ := C.retB_run (j := 0) (n := minimalPeriod C.sB
      (C.sB (C.bU 0)) - 1) (by omega) rfl
    obtain ⟨hlast, hb, hc⟩ := C.cycB (j := 0) (by omega)
    set n := minimalPeriod C.sB (C.sB (C.bU 0)) - 1 with hn
    have e1 : C.iA (C.aL C.h) = C.iA C.yA := by rw [C.aL_h]
    have e2 : C.rotP (C.iA C.yA) = C.iB (C.sB (C.bU 0)) := C.rotP_iA_yA
    refine ⟨n + 1, by omega, ?_, fun j hj hjn => ?_⟩
    · rw [Function.iterate_succ_apply, e1, e2, hr1, C.iA_gA_aL C.h_pos le_rfl]
      rw [Nat.sub_self]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, e1, e2, C.walkB _ j' (fun m hm => hb m (by omega))]
      exact hr2 j' (by omega) (Or.inr rfl)

theorem firstRet_B (b : Fin NB) : FirstRet C.rotP (Set.range C.iB) (C.iB b) (C.iB (C.sB b)) := by
  by_cases hS : C.inSB b
  swap
  · have hS' := C.not_inSB_iff.mp hS
    exact ⟨1, one_pos, by rw [Function.iterate_one, C.rotP_iB hS'.1 hS'.2],
      fun j hj hj1 => by omega⟩
  obtain ⟨i, hi, rfl⟩ := hS
  rcases Nat.lt_or_ge i C.h with hih | hih
  · -- the seam dart `bU i`, `i < h`
    have hk1 : 1 ≤ C.h - i := by omega
    obtain ⟨hr1, hr2, hr3⟩ := C.retA_run (k := C.h - i) (n := minimalPeriod C.sA
      (C.sA (C.aL (C.h - i))) - 1) (by omega) rfl
    obtain ⟨hlast, hb, hc⟩ := C.cycA (k := C.h - i) (by omega)
    set n := minimalPeriod C.sA (C.sA (C.aL (C.h - i))) - 1 with hn
    set c := C.sA (C.aL (C.h - i)) with hcdef
    have hcb : c = C.gA (C.aL (C.h - 1 - i)) := by
      rw [hcdef, C.sA_aL hk1]; congr 2; omega
    have h0 : C.iB (C.bU i) = C.iA c := by rw [hcb]; exact C.iB_bU hih
    rcases Nat.lt_or_ge i 1 with hi0 | hi1
    · -- `i = 0`
      have hi0' : i = 0 := by omega
      subst hi0'
      have e2 : C.rotP (C.iA (C.aL C.h)) = C.iB (C.sB C.yB) := by
        rw [C.aL_h]; exact C.rotP_iA_yA
      refine ⟨n + 1, by omega, ?_, fun j hj hjn => ?_⟩
      · rw [Function.iterate_succ_apply', h0, hr1, Nat.sub_zero, e2]; rfl
      · rw [h0, C.walkA c j (fun m hm => hb m (by omega))]
        rcases Nat.lt_or_ge j n with hjn' | hjn'
        · exact hr2 j hjn' (Or.inl hj)
        · have : j = n := by omega
          subst this
          rw [hlast]
          exact hr3 (by omega) hj
    · have hkh : C.h - i < C.h := by omega
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0' | h0'
        · exfalso
          rw [h0'] at hlast
          have hc' : c = C.aL (C.h - i) := hlast
          rw [hcb] at hc'
          have := C.tail_gA_aL (k := C.h - 1 - i) (by omega)
          rw [hc'] at this
          exact C.not_tail_aL hkh this
        · exact h0'
      refine ⟨n, hn0, ?_, fun j hj hjn => ?_⟩
      · rw [h0, hr1, C.iA_aL hkh, C.sB_bU hi1]
        congr 3
        omega
      · rw [h0, C.walkA c j (fun m hm => hb m (by omega))]
        exact hr2 j hjn (Or.inl hj)
  · -- `b = bL 0`
    have hih' : i = C.h := by omega
    subst hih'
    obtain ⟨hr1, hr2, hr3⟩ := C.retA_run (k := 0) (n := minimalPeriod C.sA
      (C.sA (C.aL 0)) - 1) (by omega) rfl
    obtain ⟨hlast, hb, hc⟩ := C.cycA (k := 0) (by omega)
    set n := minimalPeriod C.sA (C.sA (C.aL 0)) - 1 with hn
    have e1 : C.rotP (C.iB (C.bU C.h)) = C.iA (C.sA (C.aL 0)) := by
      rw [C.bU_h]; exact C.rotP_iB_bL
    refine ⟨n + 1, by omega, ?_, fun j hj hjn => ?_⟩
    · rw [Function.iterate_succ_apply, e1, hr1, C.iA_aL C.h_pos, C.sB_bU C.h_pos, Nat.sub_zero]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, e1, C.walkA _ j' (fun m hm => hb m (by omega))]
      exact hr2 j' (by omega) (Or.inr rfl)

end SeamCfg

end CutGlue

end BipolarBusemann

end
