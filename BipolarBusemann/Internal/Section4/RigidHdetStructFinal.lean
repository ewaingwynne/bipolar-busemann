module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructShared

/-!
# The stage-level structure theorem for the gluing in `BallDet` (packet G-ST), final assembly

`glue_struct_full` (for `T = stageN ζ n`, `S = stageN ζ (n + j)`, `s = stageN (shiftN n ζ) j`): there are the
embedding `π, ψ` of `s` into `S`, and interface parameters `k, r` such that

* `EmbV s S π ψ`, `Cover T s S π` (old ∪ new = all edges), `NFR s S π` (first return of `S` to the image darts is `s`);
* `FInv T S k r` (**boundary interface**): `S.UL = T.UL.take k ++ Y` with the old edges of `Y` in the consumed `UL`
  part `T.UL.drop k` or among the activated stubs `T.UR.take r`; `S.UR = X ++ T.UR.drop r` with `X` new; the stub flags
  change from missing to present exactly for `T.UR.take r`;
* **(a)(b)** every old dart has a unique block of new-only darts (`IsBlock`), non-empty only at insertion corners,
  which are `IsIface T k r` darts, hence top darts and outer-cycle corners of `T`; at most one per vertex (`InsAt`);
* **(c)** every block dart is an image dart and consecutive block darts are consecutive in the rotation of `s`
  (`block_chain`, `block_entry`, `block_exit`);
* shared edges lie in `T.UL.drop k` or `T.UR.take r`; **(d)** in particular the first non-activated stub `T.UR[r]`
  (the corner dart at the east tip) is not shared: its forward and reverse darts are old-only.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open BipolarBusemann.Infrastructure.Walk

theorem stub_not_shared {T : KState} (hT : Good T) {k r : ℕ} (hr : r < T.UR.length) :
    T.UR[r] ∉ T.UL.drop k ∧ T.UR[r] ∉ T.UR.take r := by
  have hw := hT.inv.wf
  constructor
  · intro h
    have h1 : T.UR[r] ∈ T.UL := (List.drop_sublist _ _).subset h
    have h2 := hw.ul _ h1
    have h3 := hw.ur _ (List.getElem_mem hr)
    rw [h2] at h3; simp at h3
  · intro h
    have hnd := hw.ur_nodup
    rw [← List.take_append_drop r T.UR, List.nodup_append] at hnd
    have : T.UR[r] ∈ T.UR.drop r := by
      rw [List.drop_eq_getElem_cons hr]; exact List.mem_cons_self ..
    exact hnd.2.2 _ h _ this rfl

theorem glue_struct_full (ζ : ℕ → Step) (n j : ℕ) :
    ∃ (π ψ : ℕ → ℕ) (k r : ℕ),
      EmbV (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ψ ∧
      Cover (stageN ζ n) (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ∧
      NFR (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ∧
      FInv (stageN ζ n) (stageN ζ (n + j)) k r ∧
      (∀ d, d < 2 * (stageN ζ n).E.length → ∃ B, IsBlock (stageN ζ n) (stageN ζ (n + j)) d B ∧
        (B ≠ [] → IsIface (stageN ζ n) k r d ∧ IsTop (stageN ζ n) d ∧
          d ∈ (stageN ζ n).outerCycle) ∧
        (∀ i (hi : i < B.length), ∃ w, w < 2 * (stageN (shiftN n ζ) j).E.length ∧ pD π w = B[i])) ∧
      (∀ v d d' B B', InsAt (stageN ζ n) (stageN ζ (n + j)) v d B →
        InsAt (stageN ζ n) (stageN ζ (n + j)) v d' B' → d = d' ∧ B = B') ∧
      (∀ w, w < (stageN (shiftN n ζ) j).E.length → π w < (stageN ζ n).E.length →
        π w ∈ (stageN ζ n).UL.drop k ∨ π w ∈ (stageN ζ n).UR.take r) ∧
      (∀ hr : r < (stageN ζ n).UR.length, ∀ w, w < (stageN (shiftN n ζ) j).E.length →
        π w ≠ (stageN ζ n).UR[r]) := by
  obtain ⟨π, ψ, k, r, hV, hC, hF, hI, hSh⟩ := glue_iface ζ n j
  have hq : QExtra (stageN (shiftN n ζ) j) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hT := good_stageN ζ n
  refine ⟨π, ψ, k, r, hV, hC, nfr_of_embV (good_stageN _ j) (good_stageN ζ (n + j)) hV hq, hF, ?_,
    fun v d d' B B' h h' => insAt_unique ζ n j h h', hSh, ?_⟩
  · intro d hd
    obtain ⟨B, hB⟩ := stage_isBlock_exists ζ n j hd
    refine ⟨B, hB, fun hne => ?_, fun i hi => ?_⟩
    · have hIc := (stage_insCorner_iff ζ n j hd hB).2 hne
      exact ⟨hI d hIc, ins_isTop ζ n j hIc, ins_mem_outer ζ n j hIc⟩
    · exact block_mem_N (good_stageN ζ (n + j)) hC hd (stageN_E_mono ζ (Nat.le_add_right n j)) hB hi
  · intro hr w hw hwe
    have hlt : π w < (stageN ζ n).E.length := by
      rw [hwe]; exact hT.inv.wf.lt _ (by simp [List.getElem_mem hr])
    have := stub_not_shared hT (k := k) hr
    rcases hSh w hw hlt with h1 | h1
    · exact this.1 (hwe ▸ h1)
    · exact this.2 (hwe ▸ h1)

end KState

end BipolarBusemann

end
