module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Out
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Frozen.Quadrant.betaEdgesHalf

/-!
# Lemma 4.13 (packet B3F), Property 2: the blocks `Z_k` are consecutive pieces of `β_0`

`Zblk ζ k` is the upper-left boundary `∂^L M_{N^R_k, N^L_k - 1}` (the last block of the upper-left list of the
stage at time `N^L_k - 1`).  `Zblk_spec`: it is non-empty, its first edge starts at `λ^-_{N^R_k}`, and it is a
proper suffix of the right boundary of the face `F_k` created at time `N^L_k`.  Hence every edge of `Z_k` is
the leftmost outgoing edge of its tail in `M_{0,∞}` (`leftOutHalf_Zblk`), and the frozen leftmost path from
`λ_0^-` is the concatenation `Z_0 Z_1 Z_2 ⋯` (`leftPathHalf_bedge`, `betaEdgesHalf_eq`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The eventual endpoint of an edge that exists at stage `N`. -/
theorem edgeEnd_of_lt (ζ : ℕ → Step) {N f : ℕ} (hf : f < (stageN ζ N).E.length) (σ : Bool) :
    edgeEnd ζ f σ =
      some (if σ then ((stageN ζ N).edge f).head else ((stageN ζ N).edge f).tail) := by
  unfold edgeEnd
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hlen := lt_of_lt_of_le hf (stage_E_length_mono ζ hk)
  obtain ⟨p1, p2⟩ := stage_end_persist ζ hk hf
  simp only [List.getElem?_eq_getElem hlen, Option.map_some]
  rw [← KState.edge_of_lt _ hlen, p1, p2]

theorem rint_mono (ζ : ℕ → Step) {N m f : ℕ} (hm : N ≤ m) (hf : RInt (stageN ζ N) f) :
    RInt (stageN ζ m) f := by
  obtain ⟨rl, hrl, X, Y, g, hR⟩ := hf
  exact ⟨rl, (stage_faces_prefix ζ hm).subset hrl, X, Y, g, hR⟩

/-- A present non-first edge of the right boundary of a recorded face is the leftmost outgoing edge of its
tail in `M_{0,∞}`. -/
theorem leftOutHalf_of_rint (ζ : ℕ → Step) {N f : ℕ} (hf : RInt (stageN ζ N) f)
    (hp : ((stageN ζ N).edge f).missing = false) :
    leftOutHalf ζ ((stageN ζ N).edge f).tail = some f := by
  unfold leftOutHalf
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  have hfl := rint_lt (inv_stageN ζ N) hf
  have h1 := leftOut_of_rint (KState.good_stageN ζ m) (outInv_stageN ζ m) (rint_mono ζ hm hf)
    (stage_present_persist ζ hm hfl hp)
  rwa [(stage_end_persist ζ hm hfl).1] at h1

theorem endId_false (ζ : ℕ → Step) (i : ℕ) :
    endId ζ i false = ((stageN ζ i).edge (stageN ζ i).active).tail := by
  simp [endId]

theorem endId_true (ζ : ℕ → Step) (i : ℕ) :
    endId ζ i true = ((stageN ζ i).edge (stageN ζ i).active).head := by
  simp [endId]

/-- **Upper-left stack, with the initial vertex of the block.**  As `ul_stack`; in addition the block is
non-empty and its first edge starts at `λ_i^-`. -/
theorem ul_stack_head (ζ : ℕ → Step) (i : ℕ) :
    ∀ d : ℕ, (∀ m, i ≤ m → m ≤ i + d → Lw1 ζ i ≤ Lw1 ζ m) →
      ∃ (z0 : ℕ) (Z : List ℕ),
        (stageN ζ (i + d)).UL = (stageN ζ i).UL.take ((stageN ζ i).UL.length - 1) ++ z0 :: Z ∧
        ((Z.length : ℤ) + 1) = Lw1 ζ (i + d) - Lw1 ζ i + 1 ∧
        ((stageN ζ (i + d)).edge z0).tail = endId ζ i false := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨X, hX⟩ := KState.rl_UL_split (inv_stageN ζ i)
    refine ⟨(stageN ζ i).active, [], ?_, by simp, by rw [endId_false]; rfl⟩
    conv_lhs => rw [Nat.add_zero, hX]
    rw [hX]
    simp
  | succ d ih =>
    intro h
    obtain ⟨z0, Z, hZ, hlen, ht⟩ := ih fun m h1 h2 => h m h1 (by omega)
    have hn := h (i + d + 1) (by omega) le_rfl
    have hL := Lw1_succ ζ (i + d)
    have hI := inv_stageN ζ (i + d)
    have hz0 : z0 < (stageN ζ (i + d)).E.length := hI.wf.lt z0 (by rw [hZ]; simp)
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
      refine ⟨z0, Z ++ [e'], ?_, ?_, ?_⟩
      · simp only [KState.step, he', hZ, List.append_assoc, List.cons_append]
      · simp only [List.length_append, List.length_singleton]; push_cast; omega
      · simp only [KState.step]; rw [east_edge_tail hz0, ht]
    | face x y =>
      rw [hz] at hL; simp only [Step.vec] at hL
      have hP : ((stageN ζ i).UL.take ((stageN ζ i).UL.length - 1)).length =
          (stageN ζ i).UL.length - 1 := by simp
      generalize (stageN ζ i).UL.take ((stageN ζ i).UL.length - 1) = P at hP hZ
      generalize stageN ζ (i + d) = s at hZ ht hz0 hI
      have hk : s.UL.length = P.length + (Z.length + 1) := by rw [hZ]; simp
      have hx : x ≤ Z.length := by omega
      have hfj : KState.fj s x = P.length + (Z.length - x) := by
        unfold KState.fj KState.faceJ; omega
      have hfm : KState.fm s x = 0 := by unfold KState.fm KState.faceM; omega
      have hUL : (s.stepFace x y).UL =
          P ++ ((z0 :: Z).take (Z.length - x) ++ [s.E.length + KState.fm s x]) := by
        rw [KState.stepFace_UL, hfj, hZ, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left, List.append_assoc]
      simp only [KState.step]
      by_cases hx' : x = Z.length
      · refine ⟨s.E.length + KState.fm s x, [], ?_, ?_, ?_⟩
        · rw [hUL, hx']; simp
        · simp only [List.length_nil]; push_cast; omega
        · have hdrop : s.UL.drop (KState.fj s x) = z0 :: Z := by
            rw [hfj, hZ, hx']; simp
          rw [KState.face_lam]
          simp only [KState.faceLam, hfm, lt_self_iff_false, ite_false, KState.fu, hdrop,
            List.headD_cons]
          exact ht
      · obtain ⟨c, hc⟩ : ∃ c, Z.length - x = c + 1 := ⟨Z.length - x - 1, by omega⟩
        refine ⟨z0, Z.take c ++ [s.E.length + KState.fm s x], ?_, ?_, ?_⟩
        · rw [hUL, hc, List.take_succ_cons]; simp
        · have : (Z.take c).length = c := by simp only [List.length_take]; omega
          simp only [List.length_append, List.length_singleton, this]; push_cast; omega
        · rw [KState.face_old s x y hz0, ht]

/-- The block `Z_k = ∂^L M_{N^R_k, N^L_k - 1}`. -/
noncomputable def Zblk (ζ : ℕ → Step) (k : ℕ) : List ℕ :=
  (stageN ζ (NLk ζ k - 1)).UL.drop ((stageN ζ (NRk ζ k)).UL.length - 1)

/-- **Property 2, stage level, complete form.**  `UL (N^L_k - 1) = P ++ Z_k` with `P` the prefix of
`UL (N^R_k)` without its last entry; `Z_k = z0 :: Z` is non-empty, `z0` starts at `λ^-_{N^R_k}`, and the right
boundary of the face created at time `N^L_k` is `A ++ Z_k` with `A ≠ []`. -/
theorem Zblk_spec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ (z0 : ℕ) (Z A Lb : List ℕ),
      (stageN ζ (NLk ζ k - 1)).UL =
        (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1) ++ z0 :: Z ∧
      Zblk ζ k = z0 :: Z ∧
      ((stageN ζ (NLk ζ k - 1)).edge z0).tail = endId ζ (NRk ζ k) false ∧
      A ≠ [] ∧ (A ++ z0 :: Z, Lb) ∈ (stageN ζ (NLk ζ k)).faces := by
  obtain ⟨h1, h2, h3⟩ := NLk_spec hL k
  obtain ⟨x, y, hx, hz⟩ := NLk_step hL k
  obtain ⟨d, hd⟩ : ∃ d, NLk ζ k - 1 = NRk ζ k + d := ⟨NLk ζ k - 1 - NRk ζ k, by omega⟩
  obtain ⟨z0, Z, hZ, hlen, ht⟩ := ul_stack_head ζ (NRk ζ k) d (fun m a b => by
    rcases Nat.eq_or_lt_of_le a with h | h
    · rw [← h]
    · exact h3 m h (by omega))
  rw [← hd] at hZ hlen ht
  have hL1 := Lw1_succ ζ (NLk ζ k - 1)
  rw [show NLk ζ k - 1 + 1 = NLk ζ k by omega, hz] at hL1
  simp only [Step.vec] at hL1
  have hxZ : Z.length + 1 ≤ x := by omega
  have hs : stageN ζ (NLk ζ k) = (stageN ζ (NLk ζ k - 1)).stepFace x y := by
    conv_lhs => rw [show NLk ζ k = NLk ζ k - 1 + 1 by omega, stageN_succ413, hz]
    rfl
  have hPl : ((stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1)).length =
      (stageN ζ (NRk ζ k)).UL.length - 1 := by simp
  generalize (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1) = P at hZ hPl
  have hZb : Zblk ζ k = z0 :: Z := by
    unfold Zblk
    rw [hZ, ← hPl, List.drop_left]
  have hk : (stageN ζ (NLk ζ k - 1)).UL.length = P.length + (Z.length + 1) := by rw [hZ]; simp
  have hfj : KState.fj (stageN ζ (NLk ζ k - 1)) x ≤ P.length := by
    unfold KState.fj KState.faceJ; omega
  refine ⟨z0, Z, (List.range (KState.fm (stageN ζ (NLk ζ k - 1)) x)).map
      (fun i => (stageN ζ (NLk ζ k - 1)).E.length + i) ++ P.drop (KState.fj (stageN ζ (NLk ζ k - 1)) x),
    ((stageN ζ (NLk ζ k - 1)).E.length + KState.fm (stageN ζ (NLk ζ k - 1)) x) ::
      (List.range y).map (fun i => (stageN ζ (NLk ζ k - 1)).E.length +
        KState.fm (stageN ζ (NLk ζ k - 1)) x + 1 + i), hZ, hZb, ht, ?_, ?_⟩
  · intro hnil
    have hl := congrArg List.length hnil
    simp only [List.length_append, List.length_map, List.length_range, List.length_drop,
      List.length_nil] at hl
    unfold KState.fm KState.faceM KState.fj KState.faceJ at hl
    omega
  · rw [hs, KState.stepFace_faces, hZ, List.drop_append_of_le_length hfj]
    simp

theorem Zblk_ne_nil {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) : Zblk ζ k ≠ [] := by
  obtain ⟨z0, Z, A, Lb, -, h, -⟩ := Zblk_spec hL k
  rw [h]; simp

theorem Zblk_mem_UL {ζ : ℕ → Step} {k f : ℕ} (hf : f ∈ Zblk ζ k) :
    f ∈ (stageN ζ (NLk ζ k - 1)).UL := List.mem_of_mem_drop hf

theorem Zblk_lt {ζ : ℕ → Step} {k f : ℕ} (hf : f ∈ Zblk ζ k) :
    f < (stageN ζ (NLk ζ k - 1)).E.length :=
  (inv_stageN ζ _).wf.lt f (by simp [Zblk_mem_UL hf])

theorem Zblk_present {ζ : ℕ → Step} {k f : ℕ} (hf : f ∈ Zblk ζ k) :
    ((stageN ζ (NLk ζ k - 1)).edge f).missing = false :=
  (inv_stageN ζ _).wf.ul f (Zblk_mem_UL hf)

/-- Every edge of `Z_k` is a non-first edge of the right boundary of the face `F_k`. -/
theorem Zblk_rint {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k f : ℕ} (hf : f ∈ Zblk ζ k) :
    RInt (stageN ζ (NLk ζ k)) f := by
  obtain ⟨z0, Z, A, Lb, -, hZ, -, hA, hF⟩ := Zblk_spec hL k
  rw [hZ] at hf
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hf
  obtain ⟨A', a, rfl⟩ : ∃ A' a, A = A' ++ [a] := by
    rcases List.eq_nil_or_concat A with h | ⟨A', a, h⟩
    · exact absurd h hA
    · exact ⟨A', a, by simpa using h⟩
  rcases List.eq_nil_or_concat X with rfl | ⟨X', g, rfl⟩
  · exact ⟨_, hF, A', Y, a, by simp [hXY]⟩
  · exact ⟨_, hF, A' ++ [a] ++ X', Y, g, by simp [hXY]⟩

/-- **Property 2.**  Every edge of `Z_k` is the leftmost outgoing edge of its tail in `M_{0,∞}`. -/
theorem leftOutHalf_Zblk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k f : ℕ}
    (hf : f ∈ Zblk ζ k) :
    leftOutHalf ζ ((stageN ζ (NLk ζ k - 1)).edge f).tail = some f := by
  have hle : NLk ζ k - 1 ≤ NLk ζ k := Nat.sub_le _ _
  have h1 := leftOutHalf_of_rint ζ (Zblk_rint hL hf)
    (stage_present_persist ζ hle (Zblk_lt hf) (Zblk_present hf))
  rwa [(stage_end_persist ζ hle (Zblk_lt hf)).1] at h1

/-- Iterating the leftmost outgoing edge along a chain. -/
theorem leftPathHalf_of_chain (ζ : ℕ → Step) (e vtx : ℕ → ℕ)
    (h1 : ∀ i, leftOutHalf ζ (vtx i) = some (e i))
    (h2 : ∀ i, edgeEnd ζ (e i) true = some (vtx (i + 1))) :
    ∀ n i, leftPathHalf ζ n (vtx i) = some (e (i + n)) := by
  intro n
  induction n with
  | zero => intro i; simp [leftPathHalf, h1]
  | succ n ih =>
    intro i
    simp only [leftPathHalf, h1, h2, Option.bind_some]
    rw [ih (i + 1)]
    congr 2
    omega

/-- The position (block, index in the block) of the `n`-th edge of `β_0`. -/
noncomputable def bst (ζ : ℕ → Step) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (bst ζ n).2 + 1 < (Zblk ζ (bst ζ n).1).length then ((bst ζ n).1, (bst ζ n).2 + 1)
    else ((bst ζ n).1 + 1, 0)

/-- The `n`-th edge of `β_0` (`n ≥ 0`). -/
noncomputable def bedge (ζ : ℕ → Step) (n : ℕ) : ℕ := (Zblk ζ (bst ζ n).1).getD (bst ζ n).2 0

/-- The initial vertex of the `n`-th edge of `β_0`. -/
noncomputable def bvtx (ζ : ℕ → Step) (n : ℕ) : ℕ :=
  ((stageN ζ (NLk ζ (bst ζ n).1 - 1)).edge (bedge ζ n)).tail

theorem bst_valid {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ) :
    (bst ζ n).2 < (Zblk ζ (bst ζ n).1).length := by
  induction n with
  | zero => exact List.length_pos_iff.mpr (Zblk_ne_nil hL 0)
  | succ n ih =>
    simp only [bst]
    split_ifs with h
    · exact h
    · exact List.length_pos_iff.mpr (Zblk_ne_nil hL _)

theorem bedge_mem {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ) :
    bedge ζ n ∈ Zblk ζ (bst ζ n).1 := by
  unfold bedge
  rw [List.getD_eq_getElem _ _ (bst_valid hL n)]
  exact List.getElem_mem _

theorem bst_surj {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∀ j, j < (Zblk ζ k).length → ∃ n, bst ζ n = (k, j) := by
  have step : ∀ k, (∃ n, bst ζ n = (k, 0)) → ∀ j, j < (Zblk ζ k).length → ∃ n, bst ζ n = (k, j) := by
    intro k h0 j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      obtain ⟨n, hn⟩ := ih (by omega)
      refine ⟨n + 1, ?_⟩
      simp only [bst, hn]
      simp only [hj, ↓reduceIte]
  have base : ∃ n, bst ζ n = (k, 0) := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      have hpos : 0 < (Zblk ζ k).length := List.length_pos_iff.mpr (Zblk_ne_nil hL k)
      obtain ⟨n, hn⟩ := step k ih ((Zblk ζ k).length - 1) (by omega)
      refine ⟨n + 1, ?_⟩
      simp only [bst, hn]
      have hneg : ¬ ((Zblk ζ k).length - 1 + 1 < (Zblk ζ k).length) := by omega
      simp only [hneg, ↓reduceIte]
  exact step k base

theorem bedge_leftOut {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ) :
    leftOutHalf ζ (bvtx ζ n) = some (bedge ζ n) :=
  leftOutHalf_Zblk hL (bedge_mem hL n)

theorem bedge_end {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (n : ℕ) : edgeEnd ζ (bedge ζ n) true = some (bvtx ζ (n + 1)) := by
  have hmem := bedge_mem hL n
  have hval := bst_valid hL n
  rw [edgeEnd_of_lt ζ (Zblk_lt hmem) true]
  simp only [ite_true]
  congr 1
  obtain ⟨z0, Z, A, Lb, hUL, hZ, -, -, -⟩ := Zblk_spec hL (bst ζ n).1
  obtain ⟨a0, t1, t2, b0, hFW, -⟩ := (KState.good_stageN ζ (NLk ζ (bst ζ n).1 - 1)).geo.ex
  rw [hUL, ← hZ, KState.FW_append_iff] at hFW
  obtain ⟨c, -, hFZ⟩ := hFW
  have hbe : bedge ζ n = (Zblk ζ (bst ζ n).1)[(bst ζ n).2]'hval := by
    unfold bedge; rw [List.getD_eq_getElem _ _ hval]
  by_cases hlt : (bst ζ n).2 + 1 < (Zblk ζ (bst ζ n).1).length
  · have hst : bst ζ (n + 1) = ((bst ζ n).1, (bst ζ n).2 + 1) := by
      simp only [bst]; simp only [hlt, ↓reduceIte]
    have hbe' : bedge ζ (n + 1) = (Zblk ζ (bst ζ n).1)[(bst ζ n).2 + 1]'hlt := by
      unfold bedge; rw [hst]; simp only; rw [List.getD_eq_getElem _ _ hlt]
    unfold bvtx
    rw [hbe', hst, hbe]
    exact KState.FW.chain_succ hFZ _ hlt
  · have hst : bst ζ (n + 1) = ((bst ζ n).1 + 1, 0) := by
      simp only [bst]; simp only [hlt, ↓reduceIte]
    obtain ⟨z0', Z', A', Lb', -, hZ', ht', -, -⟩ := Zblk_spec hL ((bst ζ n).1 + 1)
    have hbe' : bedge ζ (n + 1) = z0' := by
      unfold bedge; rw [hst]; simp only; rw [hZ']; rfl
    unfold bvtx
    rw [hbe', hst]
    simp only
    rw [ht', P4_vertex hL hR, endId_true]
    congr 1
    -- the last edge of the block is the active edge
    have hI := inv_stageN ζ (NLk ζ (bst ζ n).1 - 1)
    have hact : (stageN ζ (NLk ζ (bst ζ n).1 - 1)).active =
        (Zblk ζ (bst ζ n).1)[(bst ζ n).2]'hval := by
      unfold KState.active
      rw [hUL, ← hZ, List.getLast?_append_of_ne_nil _ (Zblk_ne_nil hL _),
        List.getLast?_eq_getLast_of_ne_nil (Zblk_ne_nil hL _), Option.getD_some,
        List.getLast_eq_getElem]
      congr 1
      omega
    rw [hbe, hact]

/-- **Property 2, path form.**  The frozen leftmost path of `M_{0,∞}` from `λ_0^-` runs through the blocks
`Z_0, Z_1, …`: its `n`-th edge is `bedge ζ n`. -/
theorem leftPathHalf_bedge {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (n : ℕ) :
    leftPathHalf ζ n (endId ζ 0 false) = some (bedge ζ n) := by
  have h0 : bvtx ζ 0 = endId ζ 0 false := by
    obtain ⟨z0, Z, A, Lb, -, hZ, ht, -, -⟩ := Zblk_spec hL 0
    have : bedge ζ 0 = z0 := by unfold bedge; simp only [bst]; rw [hZ]; rfl
    unfold bvtx
    rw [this]
    simp only [bst]
    rw [ht, NRk_zero]
  have := leftPathHalf_of_chain ζ (bedge ζ) (bvtx ζ) (bedge_leftOut hL) (bedge_end hL hR) n 0
  rwa [h0, Nat.zero_add] at this

/-- **`β_0` is the union of the blocks `Z_k`.** -/
theorem betaEdgesHalf_eq {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : betaEdgesHalf ζ = {f | ∃ k, f ∈ Zblk ζ k} := by
  ext f
  simp only [betaEdgesHalf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    rw [leftPathHalf_bedge hL hR i] at hi
    exact ⟨_, Option.some.inj hi ▸ bedge_mem hL i⟩
  · rintro ⟨k, hf⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨n, hn⟩ := bst_surj hL k j hj
    refine ⟨n, ?_⟩
    rw [leftPathHalf_bedge hL hR n]
    congr 1
    unfold bedge
    rw [hn]
    simp only
    rw [List.getD_eq_getElem _ _ hj]

end BipolarBusemann.Internal.Section4

end
