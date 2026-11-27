module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLBase

/-!
# Lemma 2.13, boundaries: `β^L` along `UL`, and (E3), (B4), (L3) (packet IN4)
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem leftInPathPlane_succ' (ξ : ℤ → Step) (j : ℕ) :
    ∀ p : ℤ × Bool, leftInPathPlane ξ (j + 1) p =
      (leftInPathPlane ξ j p).bind fun t => leftInPlane ξ t false := by
  induction j with
  | zero => intro p; simp [leftInPathPlane]
  | succ j ih =>
    intro p
    change (leftInPlane ξ p.1 p.2).bind (fun t => leftInPathPlane ξ (j + 1) (t, false)) =
      ((leftInPlane ξ p.1 p.2).bind fun t => leftInPathPlane ξ j (t, false)).bind _
    cases leftInPlane ξ p.1 p.2 with
    | none => rfl
    | some t => simp only [Option.bind_some]; exact ih (t, false)

theorem exists_pair_of_getElem {l : List ℕ} {k f g : ℕ} (hf : l[k]? = some f)
    (hg : l[k + 1]? = some g) : ∃ A B, l = A ++ f :: g :: B := by
  have hk : k < l.length := (List.getElem?_eq_some_iff.mp hf).1
  have hk1 : k + 1 < l.length := (List.getElem?_eq_some_iff.mp hg).1
  refine ⟨l.take k, l.drop (k + 2), ?_⟩
  have h1 : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h2 : l.drop (k + 1) = l[k + 1] :: l.drop (k + 2) := List.drop_eq_getElem_cons hk1
  have hfe : l[k] = f := by simpa [List.getElem?_eq_getElem hk] using hf
  have hge : l[k + 1] = g := by simpa [List.getElem?_eq_getElem hk1] using hg
  rw [h2, hge] at h1
  rw [hfe] at h1
  conv_lhs => rw [← List.take_append_drop k l, h1]

theorem ulT_pair (ξ : ℤ → Step) (n a : ℤ) {k : ℕ} {b b' : ℤ} (ha : ulT ξ n a k = some b)
    (ha' : ulT ξ n a (k + 1) = some b') :
    ∃ (X Y : List ℕ) (f g i ig : ℕ), (stage ξ a (n - a).toNat).UL = X ++ g :: f :: Y ∧
      i ≤ (n - a).toNat ∧ lamId (shiftSeq ξ a) i = f ∧ b = a + i ∧
      ig ≤ (n - a).toNat ∧ lamId (shiftSeq ξ a) ig = g ∧ b' = a + ig := by
  unfold ulT at ha ha'
  obtain ⟨f, hf, hpf⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨g, hg, hpg⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨A, B, hAB⟩ := exists_pair_of_getElem hf hg
  refine ⟨B.reverse, A.reverse, f, g, ?_⟩
  obtain ⟨i, hi, hbi⟩ := exists_of_planeEdgeTime hpf
  obtain ⟨hi1, hi2⟩ := edgeTime_some _ hi
  obtain ⟨ig, hig, hbig⟩ := exists_of_planeEdgeTime hpg
  obtain ⟨hig1, hig2⟩ := edgeTime_some _ hig
  refine ⟨i, ig, ?_, hi1, hi2, hbi, hig1, hig2, hbig⟩
  have : (stage ξ a (n - a).toNat).UL = (stage ξ a (n - a).toNat).UL.reverse.reverse := by simp
  rw [this, hAB]
  simp

theorem leftInPlane_next (ξ : ℤ → Step) (n : ℤ) (k : ℕ) {b b' : ℤ}
    (hb : ∀ᶠ a in atBot, ulT ξ n a k = some b)
    (hb' : ∀ᶠ a in atBot, ulT ξ n a (k + 1) = some b') : leftInPlane ξ b false = some b' := by
  unfold leftInPlane
  rw [planeLim_eq_evLimBot]
  apply evLimBot_of_eventually
  filter_upwards [hb, hb', eventually_le_atBot n] with a ha ha' han
  obtain ⟨X, Y, f, g, i, ig, hUL, hiN, hif, hbi, higN, hig, hbig⟩ := ulT_pair ξ n a ha ha'
  rw [if_pos (by omega)]
  set N := (n - a).toNat with hN
  set ζ := shiftSeq ξ a with hζ
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  have hid : (b - a).toNat = i := by omega
  have hend : endId ζ i false = ((stageN ζ N).edge f).tail := by
    rw [endId_eq_edge_ends ζ hiN false, hif]; rfl
  have hl := leftIn_after_stage ζ (N := N) (X := X) (Y := Y) (g := g) (f := f) hUL m hm
  unfold selTime
  change ((KState.leftIn (stageN ζ m) _).bind _) = _
  rw [hid, hend, hl]
  simp only [Option.bind_some]
  rw [← hig, edgeTime_lamId ζ (show ig ≤ m by omega)]
  simp [hbig]

theorem betaL_ul (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ j : ℕ, ∃ t, leftInPathPlane ξ j (n, false) = some t ∧
      ∀ᶠ a in atBot, ulT ξ n a (j + 1) = some t := by
  intro j
  induction j with
  | zero =>
    obtain ⟨t, ht⟩ := ulT_eventually ξ hO n 1
    refine ⟨t, ?_, ht⟩
    have h0 : ∀ᶠ a in atBot, ulT ξ n a 0 = some n := by
      filter_upwards [eventually_le_atBot n] with a han using ulT_zero ξ han
    exact leftInPlane_next ξ n 0 h0 ht
  | succ j ih =>
    obtain ⟨t, h1, h2⟩ := ih
    obtain ⟨t', ht'⟩ := ulT_eventually ξ hO n (j + 2)
    refine ⟨t', ?_, ht'⟩
    rw [leftInPathPlane_succ', h1]
    exact leftInPlane_next ξ n (j + 1) h2 ht'

end BipolarBusemann

end
