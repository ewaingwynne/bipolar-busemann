module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleR1
public import BipolarBusemann.Internal.Transport.RuleFaceIdx

/-!
# Rule R3 (successor recovery) as an invariant of KMSW stages (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- R3, east case: the successor of `g` is `e` when the east block `BI s g e` is present. -/
theorem rl_succ_east {s : KState} (h : Good s) {g e : ℕ} (hg : g < s.E.length) (he : e < s.E.length)
    (hBI : BI s g e) : Rule.succ (ffMap s h g hg) = some (ffMap s h e he).root := by
  obtain ⟨F, fl, hhd, hlast, hF, hpg, hchain, z, hz⟩ := hBI
  have hne : F ≠ [] := by intro hh; rw [hh] at hhd; simp at hhd
  have hlen : 0 < F.length := List.length_pos_iff.mpr hne
  have hF0 : F[0]'hlen = e := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hhd; simpa using hhd
  have hFl : F[F.length - 1]'(by omega) = fl := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast; simpa using hlast
  set A := ffMap s h g hg with hA
  have hrot : ∀ d : Fin (2 * s.E.length), (A.rot⁻¹ d).1 = (s.phi? (d.1 ^^^ 1)).getD 0 :=
    fun d => ffMap_rotInv_val s h g hg d
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ m, c m = ((⇑A.rot⁻¹)^[m] (A.edgeInv A.root)).1 := ⟨_, fun _ => rfl⟩
  have hc0 : c 0 = 2 * g + 1 := by rw [hc]; exact ff_p_val s h g hg
  have hcs : ∀ m, c (m + 1) = (s.phi? (c m ^^^ 1)).getD 0 := by
    intro m
    rw [hc, hc, Function.iterate_succ_apply']
    exact hrot _
  have hcF : ∀ m i (hi : i < F.length), m + i + 1 = F.length → c (m + 1) = 2 * F[i] := by
    intro m
    induction m with
    | zero =>
      intro i hi hmi
      have hi' : i = F.length - 1 := by omega
      subst hi'
      rw [hcs, hc0, xor1_odd, hpg]
      simp only [Option.getD_some, hFl]
    | succ m ih =>
      intro i hi hmi
      rw [hcs, ih (i + 1) (by omega) (by omega), xor1_even]
      have := hchain i (by omega)
      rw [this]
      simp
  have hc1 : c F.length = 2 * e := by
    rw [show F.length = (F.length - 1) + 1 by omega]
    rw [hcF (F.length - 1) 0 hlen (by omega), hF0]
  have hcend : c (F.length + 1) = 2 * z + 1 := by
    rw [hcs, hc1, xor1_even, hz]
    simp
  have ht : A.tail A.root = true := ff_tail_root s h g hg
  have ht2 : A.tail (A.phiPerm A.root) = true := by
    rw [ff_tail_iff, ffMap_phiPerm_val, ff_root_val, hpg]; simp
  have hfi : Rule.firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) =
      F.length + 1 := by
    apply Rule.firstIdx_eq (by omega)
    · show _ = false
      rw [ff_tail_false_iff, ← hc, hcend]; omega
    · intro j hj0 hj1 hP
      rw [ff_tail_false_iff, ← hc, show j = (j - 1) + 1 by omega,
        hcF (j - 1) (F.length - j) (by omega) (by omega)] at hP
      omega
  have hres : ((⇑A.rot⁻¹)^[F.length + 1 - 1] (A.edgeInv A.root)) = (ffMap s h e he).root := by
    apply Fin.ext
    rw [show F.length + 1 - 1 = F.length by omega, ← hc, hc1]
    rfl
  simp only [Rule.succ, ht, ht2]
  simp only [Bool.true_eq_false, ↓reduceIte, hfi, hres]

/-- R3, face case: the root edge `e` is the last forward edge of the recorded face `rl`, whose active edge is
`e2`. -/
theorem rl_succ_face {s : KState} (h : Good s) {e e2 : ℕ} (he : e < s.E.length) (he2 : e2 < s.E.length)
    {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) {x y : ℕ} (h1 : rl.1.length = x + 1)
    (h2 : rl.2.length = y + 1) (hlast : rl.1.getLast? = some e) (hhd : rl.2.head? = some e2) :
    Rule.succ (ffMap s h e he) = some (ffMap s h e2 he2).root := by
  have hcm := rl_face_mem_cycles hrl
  have hL : (faceCycle rl).length = x + y + 2 := by rw [rl_fc_length]; omega
  set A := ffMap s h e he with hA
  have hex : (faceCycle rl)[x]'(by omega) = 2 * e := by
    rw [rl_fc_fwd rl (by omega) (by omega)]
    have : rl.1[x]'(by omega) = e := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      have h3 := Option.some.inj hlast
      have h4 : rl.1[x]'(by omega) = rl.1[rl.1.length - 1]'(by omega) := by
        congr 1; omega
      rw [h4]; exact h3
    rw [this]
  have hroot : A.root = ⟨(faceCycle rl)[x]'(by omega),
      CycPart.lt_of_cyc h.perm hcm (List.getElem_mem _)⟩ :=
    Fin.ext ((ff_root_val s h e he).trans hex.symm)
  have hit : ∀ k j (hj : j < (faceCycle rl).length), j = (x + k) % (faceCycle rl).length →
      ((⇑A.phiPerm)^[k] A.root).1 = (faceCycle rl)[j] := by
    intro k j hj hjk
    rw [hroot]
    exact rl_iter_cycle h hcm e he k x (by omega) j hj hjk
  have hodd1 : ((⇑A.phiPerm)^[1] A.root).1 % 2 = 1 := by
    rw [hit 1 (x + 1) (by omega) (by rw [hL]; rw [Nat.mod_eq_of_lt (by omega)])]
    exact rl_fc_rev rl (by omega) (by omega)
  have ht : A.tail A.root = true := ff_tail_root s h e he
  have ht2 : A.tail (A.phiPerm A.root) = false := by
    rw [ff_tail_false_iff]
    simpa using hodd1
  have hfi : Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true) = y + 1 := by
    apply Rule.firstIdx_eq (by omega)
    · rw [ff_tail_iff, hit (y + 1 + 1) 0 (by omega) (by
        rw [hL, show x + (y + 1 + 1) = x + y + 2 by omega, Nat.mod_self])]
      have := rl_fc_fwd rl (j := 0) (by omega) (by omega)
      rw [this]; omega
    · intro j hj0 hj1 hP
      rw [ff_tail_iff, hit (j + 1) (x + (j + 1)) (by omega) (by
        rw [hL, Nat.mod_eq_of_lt (by omega)])] at hP
      have := rl_fc_rev rl (j := x + (j + 1)) (by omega) (by omega)
      omega
  have hres : A.edgeInv ((⇑A.phiPerm)^[y + 1] A.root) = (ffMap s h e2 he2).root := by
    apply Fin.ext
    have hv := hit (y + 1) ((faceCycle rl).length - 1) (by omega) (by
      rw [hL, show x + (y + 1) = x + y + 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)
    have hl := rl_fc_last rl hhd (by omega)
    show ((alphaPerm s.E.length) _).1 = _
    rw [alphaPerm_val, hv, hl, ff_root_val, show 2 * e2 + 1 = (2 * e2) ^^^ 1 by rw [xor1_even], xor1_xor1]
  simp only [Rule.succ, ht, ht2]
  simp only [Bool.false_eq_true, ↓reduceIte, hfi, hres]
  simp

theorem rl_lamId_lt_stage (ζ : ℕ → Step) {j k : ℕ} (hjk : j ≤ k) :
    lamId ζ j < (stageN ζ k).E.length :=
  lt_of_lt_of_le (lamId_lt ζ j) (stageN_E_mono ζ hjk)

/-- **R3 as a stage invariant**: in the stage `stageN ζ k`, the successor of `λ_j`, `j < k`, is `λ_{j+1}`. -/
theorem rule_succ_stageN (ζ : ℕ → Step) {j k : ℕ} (hk : j < k) :
    Rule.succ (ffMap (stageN ζ k) (good_stageN ζ k) (lamId ζ j) (rl_lamId_lt_stage ζ hk.le)) =
      some (ffMap (stageN ζ k) (good_stageN ζ k) (lamId ζ (j + 1))
        (rl_lamId_lt_stage ζ hk)).root := by
  cases hn : ζ j with
  | east => exact rl_succ_east _ _ _ (BI_stageN ζ hn k (by omega))
  | face x y =>
    obtain ⟨rl, hrl, h1, h2, h3, h4⟩ := rl_faceAt_stageN ζ hn k (by omega)
    exact rl_succ_face _ _ _ hrl h2 h3 h4 h1

end KState

end BipolarBusemann

end
