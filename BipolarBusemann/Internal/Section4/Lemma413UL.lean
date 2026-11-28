module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Stack

/-!
# Lemma 4.13 (packet B3), stage level: the upper-left list during an `S_1` excursion

While `L` stays weakly above its value at time `i` the upper-left list keeps its first `|UL(i)| - 1` entries
and only its last block `Z` (the sub-map's upper-left boundary `∂^L M_{i,j}`, of length `L(j) - L(i) + 1`)
changes (`ul_stack`).  At time `N^L` the face `F_k` created has `Z(N^L - 1)` as a suffix of its right
boundary (`face_at_NL`): this is the stage-level content of Property 2.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- **Upper-left stack.**  If `L(m) ≥ L(i)` for `i ≤ m ≤ i + d` then `UL(i + d) = P ++ Z` with `P` the first
`|UL(i)| - 1` entries of `UL(i)` and `|Z| = L(i + d) - L(i) + 1`. -/
theorem ul_stack (ζ : ℕ → Step) (i : ℕ) :
    ∀ d : ℕ, (∀ m, i ≤ m → m ≤ i + d → Lw1 ζ i ≤ Lw1 ζ m) →
      ∃ Z : List ℕ, (stageN ζ (i + d)).UL = (stageN ζ i).UL.take ((stageN ζ i).UL.length - 1) ++ Z ∧
        (Z.length : ℤ) = Lw1 ζ (i + d) - Lw1 ζ i + 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    have hne : (stageN ζ i).UL ≠ [] := (inv_stageN ζ i).wf.ne
    refine ⟨(stageN ζ i).UL.drop ((stageN ζ i).UL.length - 1), ?_, ?_⟩
    · simp
    · have : 0 < (stageN ζ i).UL.length := List.length_pos_iff.mpr hne
      simp only [List.length_drop, Nat.add_zero]
      push_cast [Nat.cast_sub (show 1 ≤ (stageN ζ i).UL.length by omega)]
      omega
  | succ d ih =>
    intro h
    obtain ⟨Z, hZ, hlen⟩ := ih fun m h1 h2 => h m h1 (by omega)
    have hn := h (i + d + 1) (by omega) le_rfl
    have hL := Lw1_succ ζ (i + d)
    rw [show i + (d + 1) = i + d + 1 by omega, stageN_succ413]
    cases hz : ζ (i + d) with
    | east =>
      rw [hz] at hL; simp only [Step.vec] at hL
      have hex : ∃ e', (stageN ζ (i + d)).stepEast.UL = (stageN ζ (i + d)).UL ++ [e'] := by
        unfold KState.stepEast
        cases (stageN ζ (i + d)).UR with
        | nil => exact ⟨_, rfl⟩
        | cons e UR' => exact ⟨e, rfl⟩
      obtain ⟨e', he'⟩ := hex
      refine ⟨Z ++ [e'], ?_, ?_⟩
      · simp only [KState.step, he', hZ, List.append_assoc]
      · simp at hlen ⊢; omega
    | face x y =>
      rw [hz] at hL; simp only [Step.vec] at hL
      have hk : (stageN ζ (i + d)).UL.length = (stageN ζ i).UL.length - 1 + Z.length := by
        rw [hZ]; simp only [List.length_append, List.length_take]
        have : 0 < (stageN ζ i).UL.length := List.length_pos_iff.mpr (inv_stageN ζ i).wf.ne
        omega
      have hx : x + 1 ≤ Z.length := by omega
      refine ⟨Z.take (Z.length - 1 - x) ++ [(stageN ζ (i + d)).E.length +
        KState.fm (stageN ζ (i + d)) x], ?_, ?_⟩
      · simp only [KState.step, KState.stepFace_UL, KState.fj, KState.faceJ]
        have hmin : min ((stageN ζ (i + d)).UL.length - 1) x = x := by omega
        rw [hmin]
        have hP : ((stageN ζ i).UL.take ((stageN ζ i).UL.length - 1)).length =
            (stageN ζ i).UL.length - 1 := by
          have : 0 < (stageN ζ i).UL.length := List.length_pos_iff.mpr (inv_stageN ζ i).wf.ne
          simp
        rw [hZ]
        generalize (stageN ζ i).UL.take ((stageN ζ i).UL.length - 1) = P at hP ⊢
        have e1 : (P ++ Z).length - 1 - x = P.length + (Z.length - 1 - x) := by
          simp only [List.length_append]; omega
        rw [e1, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
          List.append_assoc]
      · have ht : (Z.take (Z.length - 1 - x)).length = Z.length - 1 - x := by
          simp only [List.length_take]; omega
        simp only [List.length_append, List.length_singleton, ht]
        push_cast [Nat.cast_sub (show 1 ≤ Z.length by omega), Nat.cast_sub (show x ≤ Z.length - 1 by omega)]
        omega

/-- **Property 2, stage level.**  Let `a = N^R_k`, `b = N^L_k`.  The upper-left list of the stage at `b - 1` is
`P ++ Z` where `P` is the prefix of `UL(a)` without its last entry and `Z` (the upper-left boundary of
`M_{a,b-1}`) has `L(b-1) - L(a) + 1` entries; and the face `F_k` created at time `b` (the last entry of
`faces`) has `Z` as a suffix of its right boundary and starts its left boundary with `λ_b`. -/
theorem face_at_NL {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ (P Z R' Lb : List ℕ),
      (stageN ζ (NLk ζ k - 1)).UL = P ++ Z ∧
      P = (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1) ∧
      (Z.length : ℤ) = Lw1 ζ (NLk ζ k - 1) - Lw1 ζ (NRk ζ k) + 1 ∧
      (stageN ζ (NLk ζ k)).faces.getLast? = some (R', Lb) ∧ Z <:+ R' ∧
      Lb.head? = some (lamId ζ (NLk ζ k)) := by
  obtain ⟨h1, h2, h3⟩ := NLk_spec hL k
  obtain ⟨x, y, hx, hz⟩ := NLk_step hL k
  obtain ⟨d, hd⟩ : ∃ d, NLk ζ k - 1 = NRk ζ k + d := ⟨NLk ζ k - 1 - NRk ζ k, by omega⟩
  obtain ⟨Z, hZ, hlen⟩ := ul_stack ζ (NRk ζ k) d (fun m a b => by
    rcases Nat.eq_or_lt_of_le a with h | h
    · rw [← h]
    · exact h3 m h (by omega))
  rw [← hd] at hZ hlen
  have hL1 := Lw1_succ ζ (NLk ζ k - 1)
  rw [show NLk ζ k - 1 + 1 = NLk ζ k by omega, hz] at hL1
  simp only [Step.vec] at hL1
  have hxZ : Z.length ≤ x := by omega
  have hs : stageN ζ (NLk ζ k) = (stageN ζ (NLk ζ k - 1)).stepFace x y := by
    conv_lhs => rw [show NLk ζ k = NLk ζ k - 1 + 1 by omega, stageN_succ413, hz]
    rfl
  generalize hP : (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1) = P at hZ
  have hPl : P.length = (stageN ζ (NRk ζ k)).UL.length - 1 := by
    rw [← hP]
    have : 0 < (stageN ζ (NRk ζ k)).UL.length := List.length_pos_iff.mpr (inv_stageN ζ _).wf.ne
    simp
  have hk : (stageN ζ (NLk ζ k - 1)).UL.length = P.length + Z.length := by rw [hZ]; simp
  have hge : Lw1 ζ (NRk ζ k) ≤ Lw1 ζ (NLk ζ k - 1) := by
    rcases Nat.eq_or_lt_of_le (show NRk ζ k ≤ NLk ζ k - 1 by omega) with h | h
    · rw [h]
    · exact h3 _ h (by omega)
  have hZpos : 0 < Z.length := by omega
  refine ⟨P, Z, (List.range (KState.fm (stageN ζ (NLk ζ k - 1)) x)).map
      (fun i => (stageN ζ (NLk ζ k - 1)).E.length + i) ++
      (stageN ζ (NLk ζ k - 1)).UL.drop (KState.fj (stageN ζ (NLk ζ k - 1)) x),
    ((stageN ζ (NLk ζ k - 1)).E.length + KState.fm (stageN ζ (NLk ζ k - 1)) x) ::
      (List.range y).map (fun i => (stageN ζ (NLk ζ k - 1)).E.length +
        KState.fm (stageN ζ (NLk ζ k - 1)) x + 1 + i), hZ, rfl, hlen, ?_, ?_, ?_⟩
  · rw [hs, KState.stepFace_faces]; simp
  · refine List.suffix_append_of_suffix ?_
    have hfj : KState.fj (stageN ζ (NLk ζ k - 1)) x ≤ P.length := by
      unfold KState.fj KState.faceJ; omega
    rw [hZ, List.drop_append_of_le_length hfj]
    exact List.suffix_append _ _
  · simp [lamId, hs, KState.active, KState.stepFace_UL]

end BipolarBusemann.Internal.Section4

end
