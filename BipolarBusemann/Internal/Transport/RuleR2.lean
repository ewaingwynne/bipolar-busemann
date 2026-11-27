module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleR3

/-!
# Rule R2 (predecessor recovery) as an invariant of KMSW stages (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- R2, east case: the predecessor of `e` is `g` when the east block `BI s g e` is present. -/
theorem rl_pred_east {s : KState} (h : Good s) {g e : ℕ} (hg : g < s.E.length) (he : e < s.E.length)
    (hBI : BI s g e) : Rule.pred (ffMap s h e he) = some (ffMap s h g hg).root := by
  have hstep : Rule.step (ffMap s h e he) = some Step.east := by
    obtain ⟨F, fl, _, _, _, _, _, hz⟩ := hBI
    exact rl_step_east h he hz
  obtain ⟨F, fl, hhd, hlast, hF, hpg, hchain, z, hz⟩ := hBI
  have hne : F ≠ [] := by intro hh; rw [hh] at hhd; simp at hhd
  have hlen : 0 < F.length := List.length_pos_iff.mpr hne
  have hF0 : F[0]'hlen = e := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hhd; simpa using hhd
  have hFl : F[F.length - 1]'(by omega) = fl := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast; simpa using hlast
  set A := ffMap s h e he with hA
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ m, b m = ((⇑A.rot)^[m] A.root).1 := ⟨_, fun _ => rfl⟩
  have hb0 : b 0 = 2 * e := by rw [hb]; rfl
  -- `rot⁻¹ x = y` gives `rot y = x`
  have hrotstep : ∀ (x y : Fin (2 * s.E.length)), A.rot⁻¹ x = y → A.rot y = x := by
    intro x y hxy
    rw [← hxy]; simp
  have hbF : ∀ m (hm : m < F.length), b m = 2 * F[m] := by
    intro m
    induction m with
    | zero => intro hm; rw [hb0, hF0]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hrinv : A.rot⁻¹ ⟨2 * F[m + 1], by have := (hF _ (List.getElem_mem hm)).2.1; omega⟩ =
          ⟨2 * F[m], by have := (hF _ (List.getElem_mem (by omega : m < F.length))).2.1; omega⟩ := by
        apply Fin.ext
        rw [ffMap_rotInv_val s h e he, xor1_even, hchain m hm]
        rfl
      have := hrotstep _ _ hrinv
      rw [hb, Function.iterate_succ_apply']
      have hcur : ((⇑A.rot)^[m] A.root) = ⟨2 * F[m], by
          have := (hF _ (List.getElem_mem (by omega : m < F.length))).2.1; omega⟩ :=
        Fin.ext (by rw [← hb, hprev])
      rw [hcur]
      have := congrArg Fin.val this
      exact this
  have hbend : b F.length = 2 * g + 1 := by
    rw [hb, show F.length = (F.length - 1) + 1 by omega, Function.iterate_succ_apply']
    have hcur : ((⇑A.rot)^[F.length - 1] A.root) = ⟨2 * fl, by
        have := (hF fl (by rw [← hFl]; exact List.getElem_mem _)).2.1; omega⟩ :=
      Fin.ext (by rw [← hb, hbF (F.length - 1) (by omega)]; simp only [hFl])
    rw [hcur]
    have hrinv : A.rot⁻¹ ⟨2 * g + 1, by omega⟩ = ⟨2 * fl, by
        have := (hF fl (by rw [← hFl]; exact List.getElem_mem _)).2.1; omega⟩ := by
      apply Fin.ext
      rw [ffMap_rotInv_val s h e he, xor1_odd, hpg]
      rfl
    exact congrArg Fin.val (hrotstep _ _ hrinv)
  have hfi : Rule.firstIdx (fun i => A.tail ((⇑A.rot)^[i] A.root) = false) = F.length := by
    apply Rule.firstIdx_eq hlen
    · show _ = false
      rw [ff_tail_false_iff, ← hb, hbend]; omega
    · intro j hj0 hj1 hP
      rw [ff_tail_false_iff, ← hb, hbF j hj1] at hP
      omega
  have hres : A.edgeInv ((⇑A.rot)^[F.length] A.root) = (ffMap s h g hg).root := by
    apply Fin.ext
    show ((alphaPerm s.E.length) _).1 = _
    rw [alphaPerm_val, ← hb, hbend, xor1_odd]
    rfl
  simp only [Rule.pred, hstep, hfi, hres]

/-- R2, face case: the root edge `e` is the active edge of the recorded face `rl`, whose last forward edge
is `g`. -/
theorem rl_pred_face {s : KState} (h : Good s) {e g : ℕ} (he : e < s.E.length) (hg : g < s.E.length)
    {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) {x y : ℕ} (h1 : rl.1.length = x + 1)
    (h2 : rl.2.length = y + 1) (hhd : rl.2.head? = some e) (hlast : rl.1.getLast? = some g) :
    Rule.pred (ffMap s h e he) = some (ffMap s h g hg).root := by
  have hstep := rl_step_face h he hrl hhd h1 h2
  have hcm := rl_face_mem_cycles hrl
  have hL : (faceCycle rl).length = x + y + 2 := by rw [rl_fc_length]; omega
  set A := ffMap s h e he with hA
  have hpv : (A.edgeInv A.root).1 = (faceCycle rl)[(faceCycle rl).length - 1]'(by omega) := by
    rw [hA, ff_p_val, rl_fc_last rl hhd (by omega)]
  have hp : A.edgeInv A.root = ⟨(faceCycle rl)[(faceCycle rl).length - 1]'(by omega),
      CycPart.lt_of_cyc h.perm hcm (List.getElem_mem _)⟩ := Fin.ext hpv
  have hit : ∀ k j (hj : j < (faceCycle rl).length),
      j = ((faceCycle rl).length - 1 + k) % (faceCycle rl).length →
      ((⇑A.phiPerm)^[k] (A.edgeInv A.root)).1 = (faceCycle rl)[j] := by
    intro k j hj hjk
    rw [hp]
    exact rl_iter_cycle h hcm e he k _ (by omega) j hj hjk
  have hfi : Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i] (A.edgeInv A.root)) = false) = x + 2 := by
    apply Rule.firstIdx_eq (by omega)
    · show _ = false
      rw [ff_tail_false_iff, hit (x + 2) (x + 1) (by omega) (by
        rw [hL, show x + y + 2 - 1 + (x + 2) = (x + y + 2) + (x + 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)])]
      exact rl_fc_rev rl (by omega) (by omega)
    · intro j hj0 hj1 hP
      rw [ff_tail_false_iff, hit j (j - 1) (by omega) (by
        rw [hL, show x + y + 2 - 1 + j = (x + y + 2) + (j - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)])] at hP
      rw [rl_fc_fwd rl (by omega) (by omega)] at hP
      omega
  have hres : (⇑A.phiPerm)^[x + 2 - 1] (A.edgeInv A.root) = (ffMap s h g hg).root := by
    apply Fin.ext
    rw [hit (x + 2 - 1) x (by omega) (by
      rw [hL, show x + y + 2 - 1 + (x + 2 - 1) = (x + y + 2) + x by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]), rl_fc_fwd rl (by omega) (by omega), ff_root_val]
    have : rl.1[x]'(by omega) = g := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      have h3 := Option.some.inj hlast
      have h4 : rl.1[x]'(by omega) = rl.1[rl.1.length - 1]'(by omega) := by
        congr 1; omega
      rw [h4]; exact h3
    rw [this]
  simp only [Rule.pred, hstep, hfi, hres]

/-- **R2 as a stage invariant**: in the stage `stageN ζ k`, the predecessor of `λ_{j+1}`, `j + 1 ≤ k`,
is `λ_j`. -/
theorem rule_pred_stageN (ζ : ℕ → Step) {j k : ℕ} (hk : j + 1 ≤ k) :
    Rule.pred (ffMap (stageN ζ k) (good_stageN ζ k) (lamId ζ (j + 1))
      (rl_lamId_lt_stage ζ hk)) =
      some (ffMap (stageN ζ k) (good_stageN ζ k) (lamId ζ j)
        (rl_lamId_lt_stage ζ (by omega))).root := by
  cases hn : ζ j with
  | east => exact rl_pred_east _ _ _ (BI_stageN ζ hn k hk)
  | face x y =>
    obtain ⟨rl, hrl, h1, h2, h3, h4⟩ := rl_faceAt_stageN ζ hn k hk
    exact rl_pred_face _ _ _ hrl h2 h3 h1 h4

end KState

end BipolarBusemann

end
