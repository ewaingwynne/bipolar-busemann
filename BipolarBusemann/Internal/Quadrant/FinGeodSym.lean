module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodFamily
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Independence of the scan order from the reference, and symmetry of the sides (packet G3, part 6)

* `scan_shape`: on a cycle with one `b`-run followed by one `¬b`-run, scanning from a dart of the
  second run, the darts of the first run are met in the order of the run, whatever the starting dart.
* `scan_lt_iff_of_ref`: at a non-pole vertex of a bipolar map, the scan order of two out-darts is the
  same from any two reference darts that are reverses of in-darts (or equal).
* `sym_sideDarts`: if `Q` lies in the closed side `c` of `P` then `P` lies in the closed side `!c`
  of `Q` (two simple source-sink paths).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

section Cyc

variable {α : Type*} [Finite α] {ρ : Equiv.Perm α} {b : α → Prop} {y : α} {a c : ℕ}

theorem scan_shape (hsh : CycleChanges.Shape ρ b y a c) {i j : ℕ} (hi : i < a) (hj : j < c) :
    scanIdx ρ (ρ^[a + j] y) (ρ^[i] y) = i + c - j := by
  obtain ⟨ha, hc, hper, -, -⟩ := hsh
  have hn : Function.minimalPeriod ρ y = a + c := hper
  have hper' : ρ^[a + c] y = y := by
    rw [← hn]; exact Function.iterate_minimalPeriod
  have hpow : ∀ k, (ρ ^ k) (ρ^[a + j] y) = ρ^[a + j + k] y := by
    intro k
    rw [← Equiv.Perm.iterate_eq_pow, ← Function.iterate_add_apply, Nat.add_comm k]
  have h1 : (ρ ^ (i + c - j)) (ρ^[a + j] y) = ρ^[i] y := by
    rw [hpow]
    have : a + j + (i + c - j) = i + (a + c) := by omega
    rw [this, Function.iterate_add_apply, hper']
  apply le_antisymm (scanIdx_le (by omega) h1)
  by_contra hlt
  push_neg at hlt
  set k := scanIdx ρ (ρ^[a + j] y) (ρ^[i] y) with hk
  have hex : ∃ k, 1 ≤ k ∧ (ρ ^ k) (ρ^[a + j] y) = ρ^[i] y := ⟨_, by omega, h1⟩
  have hspec : (ρ ^ k) (ρ^[a + j] y) = ρ^[i] y := by
    unfold scanIdx at hk
    rw [dif_pos hex] at hk
    rw [hk]; exact (Nat.find_spec hex).2
  have hk1 : 1 ≤ k := by
    unfold scanIdx at hk
    rw [dif_pos hex] at hk
    rw [hk]; exact (Nat.find_spec hex).1
  rw [hpow] at hspec
  by_cases hlt' : a + j + k < a + c
  · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑ρ) (x := y)
      (m := a + j + k) (n := i) (by omega) (by omega)).mp hspec
    omega
  · have e : ρ^[a + j + k] y = ρ^[a + j + k - (a + c)] y := by
      have : a + j + k = (a + j + k - (a + c)) + (a + c) := by omega
      conv_lhs => rw [this, Function.iterate_add_apply, hper']
    rw [e] at hspec
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑ρ) (x := y)
      (m := a + j + k - (a + c)) (n := i) (by omega) (by omega)).mp hspec
    omega

end Cyc

section Vertex

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- At a non-pole vertex the scan order of two out-darts does not depend on the reference, as long
as the references are reverses of in-darts. -/
theorem scan_lt_iff_of_ref (hB : IsBipolar M) {r1 r2 p q : Fin N} (hp : M.tail p) (hq : M.tail q)
    (hr1 : ¬ M.tail r1) (hr2 : ¬ M.tail r2) (hv1 : dartTailVertex M r1 = dartTailVertex M p)
    (hv2 : dartTailVertex M r2 = dartTailVertex M p) (hqv : dartTailVertex M q = dartTailVertex M p)
    (hns : ¬ FaceShape.IsSrc M (dartTailVertex M p)) (hnk : ¬ FaceShape.IsSnk M (dartTailVertex M p)) :
    scanIdx M.toCombinatorialMap.rot⁻¹ r1 p < scanIdx M.toCombinatorialMap.rot⁻¹ r1 q ↔
      scanIdx M.toCombinatorialMap.rot⁻¹ r2 p < scanIdx M.toCombinatorialMap.rot⁻¹ r2 q := by
  obtain ⟨y, a, c, hy, hsh⟩ := FaceShape.vertex_shape (FaceShape.FSHyp.ofBipolar hB) p hns hnk
  set ρ := M.toCombinatorialMap.rot⁻¹ with hρ
  have hcyc : ∀ x, dartTailVertex M x = dartTailVertex M p → ρ.SameCycle y x := by
    intro x hx
    rw [hρ, Equiv.Perm.sameCycle_inv]
    refine hy.symm.trans ?_
    exact (FaceShape.vtx_eq_iff M p x).mp hx.symm
  have hn : Function.minimalPeriod ρ y = a + c := hsh.2.2.1
  have hidx : ∀ x, dartTailVertex M x = dartTailVertex M p → ∃ k, k < a + c ∧ ρ^[k] y = x := by
    intro x hx
    obtain ⟨k, hk, e⟩ := (CycleChanges.sameCycle_iff_exists_lt ρ y x).mp (hcyc x hx)
    exact ⟨k, hn ▸ hk, e⟩
  have hout : ∀ k, k < a + c → M.tail (ρ^[k] y) → k < a := by
    intro k hk ht
    by_contra hge
    have := hsh.2.2.2.2 (k - a) (by omega)
    rw [show a + (k - a) = k by omega] at this
    exact this ht
  have hin : ∀ k, k < a + c → ¬ M.tail (ρ^[k] y) → a ≤ k := by
    intro k hk ht
    by_contra hlt
    exact ht (hsh.2.2.2.1 k (by omega))
  obtain ⟨kp, hkp, ep⟩ := hidx p rfl
  obtain ⟨kq, hkq, eq⟩ := hidx q hqv
  obtain ⟨k1, hk1, e1⟩ := hidx r1 hv1
  obtain ⟨k2, hk2, e2⟩ := hidx r2 hv2
  have ikp := hout kp hkp (by rw [ep]; exact hp)
  have ikq := hout kq hkq (by rw [eq]; exact hq)
  have ik1 := hin k1 hk1 (by rw [e1]; exact hr1)
  have ik2 := hin k2 hk2 (by rw [e2]; exact hr2)
  obtain ⟨j1, rfl⟩ : ∃ j, k1 = a + j := ⟨k1 - a, by omega⟩
  obtain ⟨j2, rfl⟩ : ∃ j, k2 = a + j := ⟨k2 - a, by omega⟩
  rw [← ep, ← eq, ← e1, ← e2, scan_shape hsh ikp (by omega), scan_shape hsh ikq (by omega),
    scan_shape hsh ikp (by omega), scan_shape hsh ikq (by omega)]
  omega

variable {s t : MapVertex M} {P Q : List (Fin N)} {sP sQ : Fin N → Bool}

theorem scan_lt_iff_of_isRef (hCP : CutSetup M P sP s t) (hCQ : CutSetup M Q sQ s t) {a₀ : Fin N}
    {refP refQ pp qq p q : Fin N} (hpp : pp ∈ P) (hqq : qq ∈ Q)
    (hrP : CutSetup.IsRef M P s a₀ refP pp) (hrQ : CutSetup.IsRef M Q s a₀ refQ qq)
    (htail : dartTailVertex M pp = dartTailVertex M qq) (hp : M.tail p) (hq : M.tail q)
    (hpv : dartTailVertex M p = dartTailVertex M pp) (hqv : dartTailVertex M q = dartTailVertex M pp) :
    scanIdx M.toCombinatorialMap.rot⁻¹ refP p < scanIdx M.toCombinatorialMap.rot⁻¹ refP q ↔
      scanIdx M.toCombinatorialMap.rot⁻¹ refQ p < scanIdx M.toCombinatorialMap.rot⁻¹ refQ q := by
  have hm := hCP.noMissing
  rcases hrP with ⟨h1, rfl⟩ | ⟨p', hp', h1, rfl⟩
  · rcases hrQ with ⟨h2, rfl⟩ | ⟨q', hq', h2, rfl⟩
    · exact Iff.rfl
    · exact absurd (h2.trans (htail.symm.trans h1)) (hCQ.head_ne_src hq')
  · rcases hrQ with ⟨h2, rfl⟩ | ⟨q', hq', h2, rfl⟩
    · exact absurd (h1.trans (htail.trans h2)) (hCP.head_ne_src hp')
    · have hvp : dartTailVertex M (M.edgeInv p') = dartTailVertex M pp := h1
      have hvq : dartTailVertex M (M.edgeInv q') = dartTailVertex M pp := by
        have : dartTailVertex M (M.edgeInv q') = dartTailVertex M qq := h2
        rw [this, ← htail]
      have hns : ¬ FaceShape.IsSrc M (dartTailVertex M p) := by
        intro h
        rw [hpv] at h
        exact h ⟨dartTailVertex M p', by rw [← hvp]; exact FaceShape.step_of_tail hm (hCP.tail_of_mem hp')⟩
      have hnk : ¬ FaceShape.IsSnk M (dartTailVertex M p) := by
        intro h
        rw [hpv] at h
        exact h ⟨dartHeadVertex M pp, FaceShape.step_of_tail hm (hCP.tail_of_mem hpp)⟩
      exact scan_lt_iff_of_ref hCP.bip hp hq
        ((FaceShape.tail_edgeInv hm p').not.mpr (not_not.mpr (hCP.tail_of_mem hp')))
        ((FaceShape.tail_edgeInv hm q').not.mpr (not_not.mpr (hCQ.tail_of_mem hq')))
        (hvp.trans hpv.symm) (hvq.trans hpv.symm) (hqv.trans hpv.symm) hns hnk

end Vertex

section Sym

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- **Symmetry of the sides.**  If `Q` lies in the closed side `c` of `P`, then `P` lies in the
closed side `!c` of `Q` (simple source-sink paths of a bipolar map). -/
theorem sym_sideDarts (hB : IsBipolar M) {P Q : List (Fin N)} (hP : IsSSPath M P) (hQ : IsSSPath M Q)
    (c : Bool) (h : ∀ d ∈ Q, d ∈ SideDarts M P c) : ∀ d ∈ P, d ∈ SideDarts M Q (!c) := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨sP, hCP⟩ := exists_cutSetup_st hB hs ht hP
  obtain ⟨sQ, hCQ⟩ := exists_cutSetup_st hB hs ht hQ
  have hPd := ssPath_dart hB hs ht hP
  have case1 : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), P = A ++ q :: B →
      (∃ A_Q p B_Q, Q = A_Q ++ p :: B_Q ∧ dartTailVertex M p = dartTailVertex M q) →
      q ∈ Q ∨ sQ q = !c := by
    intro A q B hPe ⟨A_Q, p, B_Q, hQe, hpq⟩
    by_cases hqQ : q ∈ Q
    · exact Or.inl hqQ
    right
    have hqP : q ∈ P := by rw [hPe]; simp
    have hpQ : p ∈ Q := by rw [hQe]; simp
    have hpP : p ∉ P := fun hh => hqQ (by
      have := hCP.tail_inj hh hqP hpq
      rw [← this]; exact hpQ)
    have hpt : M.tail p := hCQ.tail_of_mem hpQ
    have hqt : M.tail q := hCP.tail_of_mem hqP
    have hsP : sP p = c := side_eq_of_mem_sideDarts hCP c hpP hpt (h p hpQ)
    have rP := hCP.isRef_nextRef (a₀ := a₀) hPe
    have rQ := hCQ.isRef_nextRef (a₀ := a₀) hQe
    have lcP := hCP.local_colour ha₀ hqP rP hpt hpq (fun e => hpP (e ▸ hqP))
    have lcQ := hCQ.local_colour ha₀ hpQ rQ hqt hpq.symm (fun e => hqQ (e ▸ hpQ))
    have nP := scan_ne hCP ha₀ rP hpq (fun e => hpP (e ▸ hqP))
    have nQ := scan_ne hCQ ha₀ rQ hpq.symm (fun e => hqQ (e ▸ hpQ))
    have ind := scan_lt_iff_of_isRef hCP hCQ hqP hpQ rP rQ hpq.symm hpt hqt hpq rfl
    cases c
    · have hnl : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p <
          scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q := fun hl => by
        have := lcP.mpr hl; rw [hsP] at this; exact absurd this (by decide)
      have hnl2 := fun hl => hnl (ind.mpr hl)
      have : scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A_Q) q <
          scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A_Q) p := by omega
      exact lcQ.mpr this
    · have h1 : scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) p <
          scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q := lcP.mp hsP
      have h2 := ind.mp h1
      by_contra hne
      have : sQ q = true := by simpa using hne
      have := lcQ.mp this
      omega
  intro d hd
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hd
  rcases claim_of_case1 hCQ (!c) hPd case1 A d B hAB with h1 | h1
  · exact Or.inl h1
  · exact (hCQ.mem_sideDarts_iff (!c) d).mpr (Or.inl h1)

end Sym

end FinGeod

end BipolarBusemann

end
