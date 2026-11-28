module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413UL
public import BipolarBusemann.Internal.Transport.RulePhi
public import BipolarBusemann.Internal.Infinite.CycMap
public import BipolarBusemann.Internal.Infinite.OrbitVtx

/-!
# Lemma 4.13 (packet B3): corner persistence at the consumed vertices of `Z`

If `g, f` are consecutive edges of the right boundary of the face `F_k` created at time `N^L_k` (in particular
consecutive edges of `Z = ∂^L M_{N^R_k, N^L_k - 1}`), then in every later stage `m ≥ N^L_k`:
`phi (2g) = 2f`, `leftNb (2f) = 2g + 1` (so the corner immediately to the left of the out-dart `2f` is the
reversed in-dart of `g`), and `isLeftOut (2f)` holds (`corner_isLeftOut`).  This is the *existence* half of
"`f` is the leftmost outgoing edge at `tail f` in `M_{0,∞}`"; uniqueness (no other out-dart at the vertex
satisfies `isLeftOut`) is not proved here.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem step_faces_prefix (s : KState) (t : Step) : s.faces <+: (s.step t).faces := by
  cases t with
  | east =>
    show s.faces <+: s.stepEast.faces
    unfold KState.stepEast
    cases s.UR <;> simp
  | face x y => rw [KState.step, KState.stepFace_faces]; exact List.prefix_append _ _

theorem stage_faces_prefix (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b) :
    (stageN ζ a).faces <+: (stageN ζ b).faces := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b hb ih => rw [stageN_succ413]; exact ih.trans (step_faces_prefix _ _)

theorem step_present_persist (s : KState) (t : Step) {f : ℕ} (hf : f < s.E.length)
    (h : (s.edge f).missing = false) : ((s.step t).edge f).missing = false := by
  cases t with
  | east =>
    show (s.stepEast.edge f).missing = false
    unfold KState.stepEast
    cases hU : s.UR with
    | nil => simpa [KState.edge_def, List.getElem?_append_left hf] using h
    | cons e UR' =>
      simp only []
      rw [KState.edge_of_E_eq s _ (by rfl) f]
      split_ifs <;> simp_all
  | face x y => simpa [KState.step, KState.face_old s x y hf] using h

theorem stage_present_persist (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b) {f : ℕ}
    (hf : f < (stageN ζ a).E.length) (h : ((stageN ζ a).edge f).missing = false) :
    ((stageN ζ b).edge f).missing = false := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hb ih =>
    have hlen : f < (stageN ζ b).E.length := lt_of_lt_of_le hf (stage_E_length_mono ζ hb)
    rw [stageN_succ413]
    exact step_present_persist _ _ hlen ih

/-- **Corner persistence.**  If `g, f` are consecutive in the right boundary `R'` of a face recorded in
`faces (stageN ζ N)`, then for every `m ≥ N`: `phi? (2g) = some (2f)` and `leftNb (2f) = some (2g + 1)`. -/
theorem corner_phi (ζ : ℕ → Step) {N : ℕ} {R' Lb X Y : List ℕ} {g f : ℕ}
    (hF : (R', Lb) ∈ (stageN ζ N).faces) (hR : R' = X ++ g :: f :: Y) {m : ℕ} (hm : N ≤ m) :
    (stageN ζ m).phi? (2 * g) = some (2 * f) ∧ (stageN ζ m).leftNb (2 * f) = some (2 * g + 1) := by
  have hI := inv_stageN ζ m
  have hnd := KState.rl_nodup hI
  have hmem : (R', Lb) ∈ (stageN ζ m).faces := (stage_faces_prefix ζ hm).subset hF
  have hc : KState.faceCycle (R', Lb) ∈ (stageN ζ m).cycles := by
    simp only [KState.cycles, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, hmem, rfl⟩
  have hcnd : (KState.faceCycle (R', Lb)).Nodup := (List.nodup_flatten.mp hnd).1 _ hc
  have hcyc : KState.faceCycle (R', Lb) = (X.map (2 * ·)) ++ 2 * g :: 2 * f ::
      (Y.map (2 * ·) ++ Lb.reverse.map (2 * · + 1)) := by
    simp [KState.faceCycle, hR]
  have hg : 2 * g ∈ KState.faceCycle (R', Lb) := by rw [hcyc]; simp
  have hf : 2 * f ∈ KState.faceCycle (R', Lb) := by rw [hcyc]; simp
  have hnx : CycPart.nxt (KState.faceCycle (R', Lb)) (2 * g) = 2 * f :=
    CycPart.rl_nxt_pair hcnd hcyc
  refine ⟨by rw [KState.rl_phi?_of_mem hnd hc hg, hnx], ?_⟩
  have hp : (stageN ζ m).phiInv? (2 * f) = some (2 * g) := by
    rw [KState.phiInv?_of_mem hnd hc hf, ← hnx, CycPart.prv_nxt hcnd hg]
  unfold KState.leftNb
  rw [hp]
  simp only [Option.map_some]
  congr 1
  rw [KState.xor1_even]

/-- **Existence half of the leftmost out-edge at a consumed vertex.**  Under `corner_phi`, if `f` is a
present edge at stage `N` then `isLeftOut (2f)` holds at every stage `m ≥ N`. -/
theorem corner_isLeftOut (ζ : ℕ → Step) {N : ℕ} {R' Lb X Y : List ℕ} {g f : ℕ}
    (hF : (R', Lb) ∈ (stageN ζ N).faces) (hR : R' = X ++ g :: f :: Y)
    (hfl : f < (stageN ζ N).E.length) (hfp : ((stageN ζ N).edge f).missing = false)
    {m : ℕ} (hm : N ≤ m) : (stageN ζ m).isLeftOut (2 * f) = true := by
  obtain ⟨-, hn⟩ := corner_phi ζ hF hR hm
  have hlen : f < (stageN ζ m).E.length := lt_of_lt_of_le hfl (stage_E_length_mono ζ hm)
  have hpf : (stageN ζ m).presentFwd (2 * f) = true := by
    rw [KState.presentFwd_iff (by omega)]
    refine ⟨by omega, ?_⟩
    have : 2 * f / 2 = f := by omega
    rw [this]
    exact stage_present_persist ζ hm hfl hfp
  unfold KState.isLeftOut
  rw [hpf, hn]
  have : (stageN ζ m).presentFwd (2 * g + 1) = false := by
    unfold KState.presentFwd; simp
  simp [this]

/-- **Property 2, corner form.**  Let `Z = ∂^L M_{N^R_k, N^L_k - 1}` (the block of `UL (N^L_k - 1)` of
`face_at_NL`).  For every pair of consecutive edges `g, f` of `Z` and every stage `m ≥ N^L_k`, the dart `2f`
is a leftmost-out candidate at its tail (`isLeftOut`), with the reversed in-dart of `g` immediately to its
left. -/
theorem Z_corner {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    ∃ Z : List ℕ, (stageN ζ (NLk ζ k - 1)).UL = (stageN ζ (NRk ζ k)).UL.take
        ((stageN ζ (NRk ζ k)).UL.length - 1) ++ Z ∧
      (Z.length : ℤ) = Lw1 ζ (NLk ζ k - 1) - Lw1 ζ (NRk ζ k) + 1 ∧
      ∀ (X Y : List ℕ) (g f : ℕ), Z = X ++ g :: f :: Y → ∀ m, NLk ζ k ≤ m →
        (stageN ζ m).leftNb (2 * f) = some (2 * g + 1) ∧ (stageN ζ m).isLeftOut (2 * f) = true := by
  obtain ⟨P, Z, R', Lb, h1, h2, h3, h4, h5, -⟩ := face_at_NL hL k
  obtain ⟨hlt, -, -⟩ := NLk_spec hL k
  refine ⟨Z, h1.trans (by rw [h2]), h3, fun X Y g f hZ m hm => ?_⟩
  obtain ⟨A, hA⟩ := h5
  have hF : (R', Lb) ∈ (stageN ζ (NLk ζ k)).faces := List.mem_of_getLast? h4
  have hR : R' = (A ++ X) ++ g :: f :: Y := by rw [← hA, hZ]; simp
  have hI := inv_stageN ζ (NLk ζ k - 1)
  have hfU : f ∈ (stageN ζ (NLk ζ k - 1)).UL := by rw [h1, hZ]; simp
  have hfl : f < (stageN ζ (NLk ζ k - 1)).E.length := hI.wf.lt f (by simp [hfU])
  have hfp : ((stageN ζ (NLk ζ k - 1)).edge f).missing = false := hI.wf.ul f hfU
  have hN1 : NLk ζ k - 1 ≤ NLk ζ k := Nat.sub_le _ _
  have hfl' : f < (stageN ζ (NLk ζ k)).E.length :=
    lt_of_lt_of_le hfl (stage_E_length_mono ζ hN1)
  have hfp' := stage_present_persist ζ hN1 hfl hfp
  exact ⟨(corner_phi ζ hF hR hm).2, corner_isLeftOut ζ hF hR hfl' hfp' hm⟩

end BipolarBusemann.Internal.Section4

end
