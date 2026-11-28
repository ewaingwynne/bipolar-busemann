module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SeedReduce
public import BipolarBusemann.Internal.Section4.Lemma43EastMain

/-!
# Lemma 4.5, the boundary fact (R) of the side identification (packet B9A-REST, (S))

Setting of `CompareBase`: `ẑ = Zhat ζ'`, `ζ' = shiftSeq ξ n`, `ζ₀ = shiftSeq ξ 0`.

An edge has a face on its right exactly when it is created by the face step of that face (`newFace_cr`).

* `ur_new_after`: after a time `N` with an empty upper-right list, every edge that becomes active is new.
* `face_time_ge_eta`: at `n = η_k` (the first time `R ≤ -k`, i.e. `τ_k` for `k ≥ 0`), the face on the right
  of an edge `λ_{n+j}` is created at a time `≥ n`.
* `faceSide_right_half0_to_prime` (R1): hence it is a face of `M_{n,∞}`.
* `faceSide_right_prime_to_hat` (R2): a face of `M_{n,∞}` on the right of an edge `λ_{jdict i}` of `M̂_{n,∞}`
  is created at an `S_1` time, so it is a face of `M(ẑ)` on the right of `λ̂_i`.
* `faceSide_right_half0_to_hat` (R): the combination.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

/-- After a time `N` with empty upper-right list, the upper-right edges and the active edges are new. -/
theorem ur_new_after {ζ : ℕ → Step} {N : ℕ} (hN : (stageN ζ N).UR = []) :
    ∀ τ, N ≤ τ → (∀ e ∈ (stageN ζ τ).UR, (stageN ζ N).E.length ≤ e) ∧
      (N < τ → (stageN ζ N).E.length ≤ lamId ζ τ) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact ⟨fun e he => by rw [hN] at he; simp at he, fun h => absurd h (lt_irrefl _)⟩
  | succ τ hτ ih =>
    obtain ⟨ih1, -⟩ := ih
    have hmono := stageN_E_mono ζ hτ
    rw [lamId_succ, stageN_succ413]
    rcases hz : ζ τ with _ | ⟨x, y⟩
    · have hstep : (stageN ζ τ).step Step.east = (stageN ζ τ).stepEast := rfl
      rw [hstep]
      cases hUR : (stageN ζ τ).UR with
      | nil =>
        refine ⟨fun e he => ?_, fun _ => ?_⟩
        · rw [(stepEast_nil_fields _ hUR).2.2.1] at he; simp at he
        · rw [active_stepEast_nil hUR]; exact hmono
      | cons h u =>
        refine ⟨fun e he => ?_, fun _ => ?_⟩
        · rw [(stepEast_cons_fields _ h u hUR).2.2.1] at he
          exact ih1 e (by rw [hUR]; exact List.mem_cons_of_mem _ he)
        · rw [active_stepEast_cons hUR]
          exact ih1 h (by rw [hUR]; exact List.mem_cons_self)
    · have hstep : (stageN ζ τ).step (Step.face x y) = (stageN ζ τ).stepFace x y := rfl
      rw [hstep]
      refine ⟨fun e he => ?_, fun _ => ?_⟩
      · rw [stepFace_UR, List.mem_append] at he
        rcases he with he | he
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
          omega
        · exact ih1 e he
      · rw [active_stepFace]; omega

/-- At `η_k`, the face on the right of an edge `λ_{η_k + j}` is created at a time `≥ η_k`. -/
theorem face_time_ge_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) {j t x y : ℕ}
    (hz : ζ t = Step.face x y) (hm : lamId ζ (eta ζ k + j) ∈ (newFace (stageN ζ t) x y).2) :
    eta ζ k ≤ t := by
  by_contra hlt
  have hpos : 0 < eta ζ k := by omega
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [eta_zero] at hpos; omega
    · exact h
  obtain ⟨n, hn⟩ : ∃ n, eta ζ k = n + 1 := ⟨eta ζ k - 1, by omega⟩
  have h1 := LRn_eta hR k
  have h2 := LRn_lt_eta hR (k := k) (n := n) (by omega)
  rcases LR_step_cases ζ n with h | ⟨-, hE, hU, -⟩
  · rw [hn] at h1
    have : LRn ζ (n + 1) = LRn ζ n := by simp [LRn, h]
    omega
  · have htn : t ≤ n := by omega
    rcases Nat.eq_or_lt_of_le htn with rfl | htn'
    · rw [hE] at hz; exact absurd hz (by simp)
    · have hcr := (newFace_cr hz hm).1.1
      have hmono := stageN_E_mono ζ (show t + 1 ≤ n by omega)
      have hnew := (ur_new_after hU (eta ζ k + j) (by omega)).2 (by omega)
      omega

variable {ξ : ℤ → Step} {n : ℕ}

/-- **(R1).**  For `n = η_k`, a face of `M_{0,∞}` on the right of `λ_{n+j}` is a face of `M_{n,∞}`. -/
theorem faceSide_right_half0_to_prime (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) {k : ℕ}
    (hn : n = eta (shiftSeq ξ 0) k) {j F : ℕ}
    (h : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j)) true = some F) :
    ∃ F', faceSideHalf (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) j) true = some F' := by
  obtain ⟨t, x, y, hz, hF, hmem⟩ := faceSide_origin _ h
  simp only [ite_true] at hmem
  have ht : n ≤ t := by
    rw [hn] at hmem ⊢
    exact face_time_ge_eta hR k hz hmem
  obtain ⟨J, hJ0, hJ, hFJ⟩ := (side_dict ξ 0 (n + j) true).1 h
  have hJt : (J - 0).toNat = t + 1 := lamId_inj _ (hFJ.symm.trans hF)
  refine ⟨_, (side_dict ξ (n : ℤ) j true).2 ⟨J, by omega, ?_, rfl⟩⟩
  rw [← hJ]
  congr 1
  push_cast
  ring

/-- **(R2).**  A face of `M(ζ)` on the right of the edge `λ_{jdict ζ i}` is a face of `M(Zhat ζ)` on the
right of `λ̂_i`. -/
theorem faceSide_right_prime_to_hat {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) {i F : ℕ}
    (h : faceSideHalf ζ (lamId ζ (jdict ζ i)) true = some F) :
    ∃ g, faceSideHalf (Zhat ζ) (lamId (Zhat ζ) i) true = some g := by
  obtain ⟨t, x, y, hz, -, hmem⟩ := faceSide_origin ζ h
  simp only [ite_true] at hmem
  have hT : T1 ζ (t + 1) := T1_of_S1c_cr (canon_lam_S1c hL hR i) (newFace_cr hz hmem).1
  obtain ⟨hnS, hzh⟩ := nS_succ_of_T1 hT
  have hzh' : Zhat ζ (nS ζ t) = Step.face x y := hzh.trans hz
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR (max i (nS ζ t + 1)) (t + 1)
  have hi : i ≤ nS ζ k := (le_max_left _ _).trans hM
  have hT1 : nS ζ t + 1 ≤ nS ζ k := (le_max_right _ _).trans hM
  have hrl : newFace (stageN (Zhat ζ) (nS ζ t)) x y ∈ (stageN (Zhat ζ) (nS ζ k)).faces :=
    (stage_faces_prefix _ hT1).subset (newFace_mem hzh')
  have hmap := hd.faces _ hrl
  obtain ⟨t', x', y', -, hz', heq⟩ := face_origin _ k _ hmap
  have hhead := newFace_head hzh'
  have hhead' := newFace_head hz'
  rw [← heq] at hhead'
  simp only [List.head?_map, hhead, Option.map_some] at hhead'
  have hι : ι (lamId (Zhat ζ) (nS ζ t + 1)) = lamId ζ (t' + 1) := Option.some.inj hhead'
  rw [hC (nS ζ t + 1) hT1, jdict_nS_succ hT] at hι
  have htt : t = t' := by have := lamId_inj ζ hι; omega
  subst htt
  rw [hz] at hz'
  obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
  rw [← heq] at hmem
  obtain ⟨a, ha, hia⟩ := List.mem_map.mp hmem
  have halt : a < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    (good_stageN (Zhat ζ) (nS ζ k)).inv.wf.face_lt hrl a (by simp [ha])
  have hilt : lamId (Zhat ζ) i < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (lamId_lt _ i) (stageN_E_mono _ hi)
  have hai : a = lamId (Zhat ζ) i := hd.inj _ _ halt hilt (hia.trans (hC i hi).symm)
  subst hai
  exact ⟨_, faceSide_newFace (Zhat ζ) hzh' (right := true) (by simpa using ha)⟩

/-- **(R).**  For `n = η_k = τ_k`, `k ≥ 0`: an edge of `M(ẑ)` whose image has a face on its right in `M_{0,∞}`
has a face on its right in `M(ẑ)`. -/
theorem faceSide_right_half0_to_hat (hc : CmpCtx ξ n) {k : ℕ} (hn : n = eta (shiftSeq ξ 0) k) {e : ℕ}
    (he : IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {F : ℕ}
    (h : faceSideHalf (shiftSeq ξ 0) (hatEdgeId ξ n e) true = some F) :
    ∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) e true = some g := by
  obtain ⟨i, rfl⟩ := he
  rw [hatEdgeId_lam] at h
  obtain ⟨F', hF'⟩ := faceSide_right_half0_to_prime (hR_of_oscZ hc.hO) hn h
  exact faceSide_right_prime_to_hat hc.hL hc.hR hF'

end BipolarBusemann.Internal.Section4

end
