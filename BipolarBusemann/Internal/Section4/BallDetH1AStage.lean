module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AChain2
public import BipolarBusemann.Internal.Section4.BallDetGlueH3
public import BipolarBusemann.Internal.Section4.BallDetH1East2

/-!
# `h1`, Stage A: the gluing determination at an east time (packet H1-pre)

Setting: `Z = shiftSeq ξ 0`, `T = stageN Z n` with `T.UR = []` (an east time), `D` the piece (for `h1`:
`PrimeEdges ξ n`) with flags `X` (`betaFlagsE ξ n`).

* `prime_old_mem_UL`: an old edge of `PrimeEdges ξ n` is on the upper-left list of `T` (so `consumedUL ⊆ T.UL`).
* `prime_old_iff_UL`: if every edge of `T.UL` is an edge of `PrimeEdges ξ n`, then `PrimeEdges ∩ {e < |T.E|} = T.UL`.
* `glueA_late`: the per-walk facts in late stages (class of the piece, `GlueNext`, the chain, the flags).
* `ballEq_glueA_of_root`: **Stage A for a pair of walks**, *conditional helper*: the first return from the root dart
  of the piece in late stages is the reverse dart of the second to last edge of `T.UL` (`hroot0`).  If the radius-`R`
  classes of the pieces agree, `R ≥ r + |T.UL| + 1`, the radius-`r` classes of the restrictions to `Old ∪ D` agree.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {ξ : ℤ → Step} {n : ℕ}

/-- **An old edge of `M̂'` is an old upper-left edge of `T`.** -/
theorem prime_old_mem_UL (hUR : (stageN (shiftSeq ξ 0) n).UR = []) {e : ℕ} (heP : e ∈ PrimeEdges ξ n)
    (hold : e < (stageN (shiftSeq ξ 0) n).E.length) : e ∈ (stageN (shiftSeq ξ 0) n).UL := by
  obtain ⟨f, hP, σ, hσ⟩ := heP
  obtain ⟨J, hJ1, rfl, -⟩ := prime_face_id hP
  obtain ⟨t', x, y, hz, hF, hmem⟩ := faceSide_origin _ hσ
  have ht' : t' + 1 = n + J := KState.lamId_inj _ hF.symm
  obtain ⟨t, rfl⟩ : ∃ t, t' = n + t := ⟨t' - n, by omega⟩
  have hmono := stageN_E_mono (shiftSeq ξ 0) (show n ≤ n + t by omega)
  have hUL : e ∈ (stageN (shiftSeq ξ 0) (n + t)).UL := by
    cases σ
    · have h1 : e ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).1 := by simpa using hmem
      rcases newFace_left h1 with h | h
      · exact List.mem_of_mem_drop h
      · omega
    · exfalso
      have h1 : e ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).2 := by simpa using hmem
      simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at h1
      rcases h1 with h | ⟨a, ha, h⟩ <;> omega
  exact ul_old_mono hUR t (Nat.zero_le t) e hold hUL

/-- **The old edges of `PrimeEdges` are the upper-left edges of `T`** (when all of them are consumed). -/
theorem prime_old_iff_UL (hUR : (stageN (shiftSeq ξ 0) n).UR = [])
    (hall : ∀ e ∈ (stageN (shiftSeq ξ 0) n).UL, e ∈ PrimeEdges ξ n) {e : ℕ}
    (he : e < (stageN (shiftSeq ξ 0) n).E.length) :
    e ∈ PrimeEdges ξ n ↔ e ∈ (stageN (shiftSeq ξ 0) n).UL :=
  ⟨fun h => prime_old_mem_UL hUR h he, hall e⟩

/-- the old flagged edges are upper-left edges of `T` -/
theorem betaFlagsE_old_mem_UL (hc : CmpCtx ξ n) (hUR : (stageN (shiftSeq ξ 0) n).UR = []) {e : ℕ}
    (hX : e ∈ betaFlagsE ξ n) (hold : e < (stageN (shiftSeq ξ 0) n).E.length) :
    e ∈ (stageN (shiftSeq ξ 0) n).UL := by
  rcases hX with ⟨i, hi, rfl⟩ | ⟨hP, -, -⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have := (good_stageN (shiftSeq ξ 0) n).inv.wf.active_mem
      simpa [lamId] using this
    · exact absurd hold (not_lt.2 (lamId_new_east hUR i hpos))
  · exact prime_old_mem_UL hUR hP hold

variable {Z Z' : ℕ → Step}

/-- **The per-walk facts in late stages (Stage A).** -/
theorem glueA_late (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (hR0 : ∀ c : ℤ, ∃ m, (ZwalkN Z m).2 ≤ c)
    {D X : Set ℕ} {e0 v0 : ℕ} (hDe : e0 ∈ D) (hv0 : edgeEnd Z e0 false = some v0) {n : ℕ}
    (T : KState) (hTe : stageN Z n = T)
    (hUR : T.UR = []) (hU2 : 2 ≤ T.UL.length)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ T.UL))
    (hroot : ∃ j1, ∀ j, j1 ≤ j →
      StageNext (stageN Z (n + j)) D (2 * e0) (2 * T.UL[T.UL.length - 2]'(by omega) + 1))
    (R : ℕ) :
    ∃ y : LocalMap, ballOfSub Z D X e0 = some y ∧
      ∃ j0, ∀ j, j0 ≤ j →
        GlueNext T (stageN Z (n + j)) D ∧
        (∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN Z (n + j)) D X (2 * e0) A) ∧ ballCls A R = y.1 R) ∧
        StageNext (stageN Z (n + j)) D (2 * e0) (2 * T.UL[T.UL.length - 2]'(by omega) + 1) ∧
        (∀ i (hi : i + 1 < T.UL.length), StageNext (stageN Z (n + j)) D
          (2 * T.UL[i]'(by omega) + 1) (2 * T.UL[i + 1])) ∧
        (∀ e, e < T.E.length → (((stageN Z (n + j)).E[e]?.map ERec.missing) = some true ↔
          ((T.edge e).missing = true ∧ e ∉ T.UR))) := by
  subst hTe
  obtain ⟨y, hy, hspec⟩ := ballOfSub_spec_of_root hL hR0 D X hDe hv0
  obtain ⟨kR, hkR, hcls⟩ := hspec R
  obtain ⟨j1, hj1⟩ := hroot
  refine ⟨y, hy, max (max kR (eta Z n)) j1, fun j hj => ?_⟩
  have h1 : kR ≤ n + j := by
    have := le_max_left kR (eta Z n)
    have := le_max_left (max kR (eta Z n)) j1
    omega
  have h4 : eta Z n ≤ n + j := by
    have := le_max_right kR (eta Z n)
    have := le_max_left (max kR (eta Z n)) j1
    omega
  have h5 : j1 ≤ j := by have := le_max_right (max kR (eta Z n)) j1; omega
  refine ⟨glueNext_stage _ n j D, ?_, hj1 j h5, fun i hi => stage_chain_next_ul _ n j hUR hSh hi,
    fun e he => flags_late hR0 n h4 he⟩
  · obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (good_stageN Z (n + j)) D X (r0 := 2 * e0)
      ⟨by have := stageN_E_mono Z h1; have := hkR; omega,
        by rw [show 2 * e0 / 2 = e0 by omega]; exact hDe⟩
    exact ⟨N, A, ⟨K⟩, hcls _ h1 N A K⟩

/-- **Stage A for a pair of walks** (conditional helper: the first return from the root dart of the piece in late
stages is the reverse dart of the second to last upper-left edge, `hroot`, `hroot'`). -/
theorem ballEq_glueA_of_root {r R : ℕ} {D D' X X' : Set ℕ} {e0 e0' v0 v0' : ℕ} {n : ℕ} (T : KState)
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (hR0 : ∀ c : ℤ, ∃ m, (ZwalkN Z m).2 ≤ c)
    (hL' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).1 ≤ c) (hR0' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).2 ≤ c)
    (hDe : e0 ∈ D) (hDe' : e0' ∈ D') (hv0 : edgeEnd Z e0 false = some v0)
    (hv0' : edgeEnd Z' e0' false = some v0')
    (hTe : stageN Z n = T) (hTe' : stageN Z' n = T)
    (hUR : T.UR = []) (hU2 : 2 ≤ T.UL.length)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ T.UL)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ T.UL))
    (hroot : ∃ j1, ∀ j, j1 ≤ j →
      StageNext (stageN Z (n + j)) D (2 * e0) (2 * T.UL[T.UL.length - 2]'(by omega) + 1))
    (hroot' : ∃ j1, ∀ j, j1 ≤ j →
      StageNext (stageN Z' (n + j)) D' (2 * e0') (2 * T.UL[T.UL.length - 2]'(by omega) + 1))
    (hXold : ∀ e, e < T.E.length → e ∉ T.UL → (e ∈ X' ↔ e ∈ X))
    (hRr : r + T.UL.length + 1 ≤ R)
    (hEq : BallEq R (ballOfSub Z D X e0) (ballOfSub Z' D' X' e0')) :
    BallEq r (ballOfSub Z ({e | e < T.E.length} ∪ D) X e0)
      (ballOfSub Z' ({e | e < T.E.length} ∪ D') X' e0') := by
  obtain ⟨y, hy, j0, hlate⟩ := glueA_late hL hR0 hDe hv0 T hTe hUR hU2 hSh hroot R
  obtain ⟨y', hy', j0', hlate'⟩ := glueA_late hL' hR0' hDe' hv0' T hTe' hUR hU2 hSh' hroot' R
  have hyy : y.1 R = y'.1 R := hEq y y' hy hy'
  have hT0 : Good T := hTe ▸ good_stageN Z n
  have hPlt : ∀ e ∈ T.UL, e < T.E.length := fun e he => ul_lt_E hT0 he
  have hanc := east_anchor hT0 hUR (P := {e | e ∈ T.UL}) (fun e he => he)
  have hancL : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ T.UL ∧ T.vt s = T.vt d := hanc
  have hOld : ({e | e < T.E.length} : Set ℕ) = {e | e < T.E.length} := rfl
  refine ballEq_of_eventually_restrPartIso (D := {e | e < T.E.length} ∪ D) (X := X)
    (D' := {e | e < T.E.length} ∪ D') (X' := X') ⟨n + j0, n + j0', fun k hk k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', k' = n + j' := ⟨k' - n, by omega⟩
  obtain ⟨G, ⟨N, A, ⟨K⟩, hA⟩, h0, hch, hfl⟩ := hlate j (by omega)
  obtain ⟨G', ⟨N', A', ⟨K'⟩, hA'⟩, h0', hch', hfl'⟩ := hlate' j' (by omega)
  obtain ⟨f₂, hf₂⟩ := restrPartIso_of_ksub_ballCls K K' (R := R) (by rw [hA, hA', hyy])
  refine ⟨_, restrPartIso_glue_ulchain_flagged G G' T.UL hU2 hRr hPlt hf₂ hSh hSh' h0 h0' hch hch' hancL ?_⟩
  intro e he heU
  have h1 := hfl e he
  have h2 := hfl' e he
  have hm : ((stageN Z' (n + j')).E[e]?.map ERec.missing) = some true ↔
      ((stageN Z (n + j)).E[e]?.map ERec.missing) = some true := h2.trans h1.symm
  rw [hm]
  exact or_congr (hXold e he heU) Iff.rfl

end BipolarBusemann.Internal.Section4

end
