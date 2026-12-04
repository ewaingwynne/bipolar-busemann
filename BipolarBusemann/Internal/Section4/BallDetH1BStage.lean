module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1BChain
public import BipolarBusemann.Internal.Section4.BallDetH1AStage

/-!
# `h1`, Stage A with the root on the shared path (packet H1-B)

The case `β_n(1) = λ'_0`: the root edge of the piece is the old active edge `λ_n`, the last edge of `T.UL`.

* `glueB_late`: per-walk late-stage facts, with no hypothesis on the first return from the root.
* `ballEq_glueB`: Stage A for a pair of walks, **unconditional** (apart from the data of the setting).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

variable {Z Z' : ℕ → Step}

theorem ul_getLast_eq_active {T : KState} (hT : Good T) (hne : 1 ≤ T.UL.length) :
    T.UL[T.UL.length - 1]'(by omega) = T.active := by
  unfold KState.active
  rw [List.getLast?_eq_getLast_of_ne_nil (by simpa using (by omega : T.UL.length ≠ 0))]
  simp only [Option.getD_some]
  rw [List.getLast_eq_getElem]

/-- **The per-walk facts in late stages (Stage A, root on the shared path).** -/
theorem glueB_late (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (hR0 : ∀ c : ℤ, ∃ m, (ZwalkN Z m).2 ≤ c)
    {D X : Set ℕ} {e0 v0 : ℕ} (hDe : e0 ∈ D) (hv0 : edgeEnd Z e0 false = some v0) {n : ℕ}
    (T : KState) (hTe : stageN Z n = T) (hUR : T.UR = [])
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ T.UL)) (R : ℕ) :
    ∃ y : LocalMap, ballOfSub Z D X e0 = some y ∧
      ∃ j0, ∀ j, j0 ≤ j →
        GlueNext T (stageN Z (n + j)) D ∧
        (∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN Z (n + j)) D X (2 * e0) A) ∧ ballCls A R = y.1 R) ∧
        (∀ i (hi : i + 1 < T.UL.length), StageNext (stageN Z (n + j)) D
          (2 * T.UL[i]'(by omega) + 1) (2 * T.UL[i + 1])) ∧
        (∀ e, e < T.E.length → (((stageN Z (n + j)).E[e]?.map ERec.missing) = some true ↔
          ((T.edge e).missing = true ∧ e ∉ T.UR))) := by
  subst hTe
  obtain ⟨y, hy, hspec⟩ := ballOfSub_spec_of_root hL hR0 D X hDe hv0
  obtain ⟨kR, hkR, hcls⟩ := hspec R
  refine ⟨y, hy, max kR (eta Z n), fun j hj => ?_⟩
  have h1 : kR ≤ n + j := by have := le_max_left kR (eta Z n); omega
  have h4 : eta Z n ≤ n + j := by have := le_max_right kR (eta Z n); omega
  refine ⟨glueNext_stage _ n j D, ?_, fun i hi => stage_chain_next_ul _ n j hUR hSh hi,
    fun e he => flags_late hR0 n h4 he⟩
  · obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (good_stageN Z (n + j)) D X (r0 := 2 * e0)
      ⟨by have := stageN_E_mono Z h1; have := hkR; omega,
        by rw [show 2 * e0 / 2 = e0 by omega]; exact hDe⟩
    exact ⟨N, A, ⟨K⟩, hcls _ h1 N A K⟩

/-- **Stage A for a pair of walks, root edge `λ_n`.** -/
theorem ballEq_glueB {r R : ℕ} {D D' X X' : Set ℕ} {v0 v0' : ℕ} {n : ℕ} (T : KState)
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (hR0 : ∀ c : ℤ, ∃ m, (ZwalkN Z m).2 ≤ c)
    (hL' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).1 ≤ c) (hR0' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).2 ≤ c)
    (hDe : T.active ∈ D) (hDe' : T.active ∈ D') (hv0 : edgeEnd Z T.active false = some v0)
    (hv0' : edgeEnd Z' T.active false = some v0')
    (hTe : stageN Z n = T) (hTe' : stageN Z' n = T) (hUR : T.UR = [])
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ T.UL)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ T.UL))
    (hXold : ∀ e, e < T.E.length → e ∉ T.UL → (e ∈ X' ↔ e ∈ X))
    (hRr : r + T.UL.length + 1 ≤ R)
    (hEq : BallEq R (ballOfSub Z D X T.active) (ballOfSub Z' D' X' T.active)) :
    BallEq r (ballOfSub Z ({e | e < T.E.length} ∪ D) X T.active)
      (ballOfSub Z' ({e | e < T.E.length} ∪ D') X' T.active) := by
  obtain ⟨y, hy, j0, hlate⟩ := glueB_late hL hR0 hDe hv0 T hTe hUR hSh R
  obtain ⟨y', hy', j0', hlate'⟩ := glueB_late hL' hR0' hDe' hv0' T hTe' hUR hSh' R
  have hyy : y.1 R = y'.1 R := hEq y y' hy hy'
  have hT0 : Good T := hTe ▸ good_stageN Z n
  have hne : 1 ≤ T.UL.length := List.length_pos_iff.2 hT0.inv.wf.ne
  have hPlt : ∀ e ∈ T.UL, e < T.E.length := fun e he => ul_lt_E hT0 he
  have hancL : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ T.UL ∧ T.vt s = T.vt d :=
    east_anchor hT0 hUR (P := {e | e ∈ T.UL}) (fun e he => he)
  have hlast := ul_getLast_eq_active hT0 hne
  refine ballEq_of_eventually_restrPartIso (D := {e | e < T.E.length} ∪ D) (X := X)
    (D' := {e | e < T.E.length} ∪ D') (X' := X') ⟨n + j0, n + j0', fun k hk k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', k' = n + j' := ⟨k' - n, by omega⟩
  obtain ⟨G, ⟨N, A, ⟨K⟩, hA⟩, hch, hfl⟩ := hlate j (by omega)
  obtain ⟨G', ⟨N', A', ⟨K'⟩, hA'⟩, hch', hfl'⟩ := hlate' j' (by omega)
  obtain ⟨f₂, hf₂⟩ := restrPartIso_of_ksub_ballCls K K' (R := R) (by rw [hA, hA', hyy])
  refine ⟨_, restrPartIso_glue_ulchain_root_flagged G G' T.UL hne hRr hPlt hf₂ hSh hSh'
    (by rw [hlast]) (by rw [hlast]) hch hch' hancL ?_⟩
  intro e he heU
  have hm : ((stageN Z' (n + j')).E[e]?.map ERec.missing) = some true ↔
      ((stageN Z (n + j)).E[e]?.map ERec.missing) = some true := (hfl' e he).trans (hfl e he).symm
  rw [hm]
  exact or_congr (hXold e he heU) Iff.rfl

end BipolarBusemann.Internal.Section4

end
