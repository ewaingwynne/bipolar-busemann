module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructArc

/-!
# The structure theorem for the gluing `stageN ζ (n + j) = stageN ζ n ⊕ stageN (shiftN n ζ) j` (packet G-ST)

`glue_struct` collects, for `T = stageN ζ n`, `S = stageN ζ (n + j)`, `s = stageN (shiftN n ζ) j`:

* the embedding `EmbV s S π ψ` with `Cover T s S π` (every edge of `S` is old or an image) and the first-return clause
  `NFR s S π`;
* every old dart `d` has a unique block `B` of new-only darts (`IsBlock`), every block dart is an image dart, and
  consecutive block darts are consecutive in the rotation of `s` (`block_chain`);
* the blocks are non-empty only at top darts of `T` (outer-cycle corners), at most one per vertex.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open BipolarBusemann.Infrastructure.Walk

theorem nfr_of_embV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : EmbV s S π ψ)
    (hq : QExtra s) : NFR s S π := fun d hd => h.rot_firstRet hs hS hq hd

theorem glue_struct (ζ : ℕ → Step) (n j : ℕ) :
    ∃ π ψ : ℕ → ℕ, EmbV (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ψ ∧
      Cover (stageN ζ n) (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ∧
      NFR (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ∧
      (∀ d, d < 2 * (stageN ζ n).E.length → ∃ B, IsBlock (stageN ζ n) (stageN ζ (n + j)) d B ∧
        (B ≠ [] → IsTop (stageN ζ n) d ∧ d ∈ (stageN ζ n).outerCycle) ∧
        (∀ i (hi : i < B.length), ∃ w, w < 2 * (stageN (shiftN n ζ) j).E.length ∧ pD π w = B[i])) ∧
      (∀ v d d' B B', InsAt (stageN ζ n) (stageN ζ (n + j)) v d B →
        InsAt (stageN ζ n) (stageN ζ (n + j)) v d' B' → d = d' ∧ B = B') := by
  obtain ⟨π, ψ, hV, hC⟩ := embV_run_cover ζ n j
  have hq : QExtra (stageN (shiftN n ζ) j) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  refine ⟨π, ψ, hV, hC, nfr_of_embV (good_stageN _ j) (good_stageN ζ (n + j)) hV hq, ?_,
    fun v d d' B B' h h' => insAt_unique ζ n j h h'⟩
  intro d hd
  obtain ⟨B, hB⟩ := stage_isBlock_exists ζ n j hd
  refine ⟨B, hB, fun hne => ?_, fun i hi => ?_⟩
  · have hI := (stage_insCorner_iff ζ n j hd hB).2 hne
    exact ⟨ins_isTop ζ n j hI, ins_mem_outer ζ n j hI⟩
  · exact block_mem_N (good_stageN ζ (n + j)) hC hd (stageN_E_mono ζ (Nat.le_add_right n j)) hB hi

end KState

end BipolarBusemann

end
