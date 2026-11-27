module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.NoDefault

/-!
# KMSW procedure: packet K0, citable statements

* `KState.wf_step_of_inv`, `KState.wf_runSteps`, `wf_stage` : invariant I1 (`wf` along runs);
* `lemma_2_7_lengths` : Lemma 2.7 (1);  `lemma_2_7_mono` : Lemma 2.7 (2);
* `lemma_2_7_sources`, `lemma_2_7_sinks` : Lemma 2.7 (4) at list level;
* `lemma_2_8` : Lemma 2.8 (for the stage `m_{s,t}` of the procedure of `Z|[s,t]`).

Lemma 2.7 (3) is out of scope (design Q-B).
-/

@[expose] public section

namespace BipolarBusemann

/-- Lemma 2.7 (2): for the stage maps of one run, `∂_L` grows by prepending and `∂_R` by appending. -/
theorem lemma_2_7_mono (ξ : ℤ → Step) (a : ℤ) {k k' : ℕ} (h : k ≤ k') :
    (stage ξ a k).LL <:+ (stage ξ a k').LL ∧ (stage ξ a k).LR <+: (stage ξ a k').LR :=
  ⟨lemma_2_7_mono_LL _ h, lemma_2_7_mono_LR _ h⟩

/-- Lemma 2.7 (4), lower-left boundary: every vertex of `LL` is a source (no incoming present edge). -/
theorem lemma_2_7_sources (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ∀ e ∈ (stage ξ a k).LL, ∀ f, f < (stage ξ a k).E.length →
      ((stage ξ a k).edge f).missing = false →
      ((stage ξ a k).edge f).head ≠ ((stage ξ a k).edge e).tail ∧
        ((stage ξ a k).edge f).head ≠ ((stage ξ a k).edge e).head :=
  fun _ he _ hf hfp => (inv_stage ξ a k).lowerLeft_source he hf hfp

/-- Lemma 2.7 (4), upper-right boundary: every vertex of `UR` is a sink (no outgoing present edge). -/
theorem lemma_2_7_sinks (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ∀ e ∈ (stage ξ a k).UR, ∀ f, f < (stage ξ a k).E.length →
      ((stage ξ a k).edge f).missing = false →
      ((stage ξ a k).edge f).tail ≠ ((stage ξ a k).edge e).tail ∧
        ((stage ξ a k).edge f).tail ≠ ((stage ξ a k).edge e).head :=
  fun _ he _ hf hfp => (inv_stage ξ a k).upperRight_sink he hf hfp

/-- Lemma 2.8 for `s ≤ t`: `λ_s`, `λ_t` have the same initial (resp. terminal) endpoint iff
`L(s) = L(t) = min_{[s,t]} L` (resp. the same for `R`). -/
theorem lemma_2_8 (ξ : ℤ → Step) {s t : ℤ} (hst : s ≤ t) :
    let m := stage ξ s (t - s).toNat
    ((m.edge m.active).tail = (m.edge 0).tail ↔
      ((Zwalk ξ s).1 = (Zwalk ξ t).1 ∧ (Zwalk ξ t).1 =
        (Finset.Icc s t).inf' (Finset.nonempty_Icc.mpr hst) (fun j => (Zwalk ξ j).1))) ∧
    ((m.edge m.active).head = (m.edge 0).head ↔
      ((Zwalk ξ s).2 = (Zwalk ξ t).2 ∧ (Zwalk ξ t).2 =
        (Finset.Icc s t).inf' (Finset.nonempty_Icc.mpr hst) (fun j => (Zwalk ξ j).2))) :=
  ⟨lemma_2_8_tail ξ hst, lemma_2_8_head ξ hst⟩

end BipolarBusemann

end
