module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLSplit

/-!
# Lemma 4.2 helpers (packet B2-pre): the reversed `UL` lists of two stages

For `a ≤ n ≤ m`, the reversed lists `UL (stage ξ a (m-a))` and `UL (stage ξ a (n-a))` agree after
shifts `x ≤ m - n` and `q ≤ ulW ξ n m`, as lists of times (`ul_shift`).
-/

@[expose] public section

namespace BipolarBusemann

open KState

/-- The total face width `Σ (x_k + 1)` of the steps `n+1, …, m`. -/
def ulW (ξ : ℤ → Step) (n m : ℤ) : ℕ :=
  ∑ k ∈ Finset.range (m - n).toNat, stepW (ξ (n + 1 + k))

theorem planeEdgeTime_ul_mono (ξ : ℤ → Step) (a : ℤ) (N d : ℕ) {e : ℕ}
    (he : e ∈ (stage ξ a N).UL) : planeEdgeTime ξ a (N + d) e = planeEdgeTime ξ a N e := by
  have hs := inv_stage ξ a N
  have hlt := hs.wf.ul_lt _ he
  have hpres := hs.wf.ul _ he
  obtain ⟨i, hiN, hi⟩ := edgeTime_present (shiftSeq ξ a) N hlt hpres
  rw [planeEdgeTime_of_some hi, planeEdgeTime_of_some (edgeTime_mono _ hi (by omega))]

theorem ul_shift (ξ : ℤ → Step) {a n m : ℤ} (han : a ≤ n) (hnm : n ≤ m) :
    ∃ x q : ℕ, x ≤ (m - n).toNat ∧ q ≤ ulW ξ n m ∧
      (∀ k, x ≤ k → ulT ξ m a k = ulT ξ n a (q + (k - x))) ∧
      (∀ k, q ≤ k → ulT ξ n a k = ulT ξ m a (x + (k - q))) := by
  set N := (n - a).toNat with hN
  set d := (m - n).toNat with hd
  have hNd : (m - a).toNat = N + d := by omega
  obtain ⟨P, X, Q, hUL, hUL0, hX, hQ⟩ := ul_split (shiftSeq ξ a) N d
  have hW : ∑ k ∈ Finset.range d, stepW (shiftSeq ξ a (N + k)) = ulW ξ n m := by
    unfold ulW
    apply Finset.sum_congr rfl
    intro k _
    unfold shiftSeq
    congr 2
    omega
  have hm : ∀ k, ulT ξ m a k =
      ((X.reverse ++ P.reverse)[k]?).bind (planeEdgeTime ξ a (N + d)) := by
    intro k
    unfold ulT
    rw [hNd]
    change (((stageN (shiftSeq ξ a) (N + d)).UL.reverse[k]?).bind _) = _
    rw [hUL, List.reverse_append]
  have hn : ∀ k, ulT ξ n a k =
      ((Q.reverse ++ P.reverse)[k]?).bind (planeEdgeTime ξ a N) := by
    intro k
    unfold ulT
    change (((stageN (shiftSeq ξ a) N).UL.reverse[k]?).bind _) = _
    rw [hUL0, List.reverse_append]
  have hmem : ∀ (j e : ℕ), P.reverse[j]? = some e → e ∈ (stage ξ a N).UL := by
    intro j e h
    have : e ∈ P.reverse := List.mem_of_getElem? h
    have : e ∈ P := by simpa using this
    change e ∈ (stageN (shiftSeq ξ a) N).UL
    rw [hUL0]; exact List.mem_append_left _ this
  have key : ∀ j : ℕ, ((P.reverse)[j]?).bind (planeEdgeTime ξ a (N + d)) =
      ((P.reverse)[j]?).bind (planeEdgeTime ξ a N) := by
    intro j
    cases h : P.reverse[j]? with
    | none => rfl
    | some e => simp only [Option.bind_some]; exact planeEdgeTime_ul_mono ξ a N d (hmem j e h)
  refine ⟨X.length, Q.length, by omega, by omega, ?_, ?_⟩
  · intro k hk
    rw [hm, hn, List.getElem?_append_right (by simpa using hk),
      List.getElem?_append_right (by simp)]
    simp only [List.length_reverse]
    rw [show Q.length + (k - X.length) - Q.length = k - X.length by omega]
    exact key _
  · intro k hk
    rw [hm, hn, List.getElem?_append_right (by simpa using hk),
      List.getElem?_append_right (by simp)]
    simp only [List.length_reverse]
    rw [show X.length + (k - Q.length) - X.length = k - Q.length by omega]
    exact (key _).symm

end BipolarBusemann

end
