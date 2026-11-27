module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.TDStage

/-!
# Lemma 2.13, submap: stage-level facts for straddling (packet IN6)

* `faceIdx_outer_gt`: a dart on the outer cycle of the stage `N` can only get a face created after `N`;
* `outer_of_faces`: if the right face of `λ_i` exists by time `N` and the left face is created after `N`,
  then `λ_i` is an upper-left or upper-right edge of the stage `N`;
* `ul_nodup`: the upper-left boundary has no repetition.
-/

@[expose] public section

namespace BipolarBusemann

open KState

theorem ul_nodup (ζ : ℕ → Step) (k : ℕ) : (stageN ζ k).UL.Nodup := by
  have hw := (good_stageN ζ k).inv.wf
  have h1 : (stageN ζ k).cycles.flatten.Nodup := hw.perm.nodup_iff.mpr List.nodup_range
  have h2 : (stageN ζ k).outerCycle.Nodup := by
    simp only [cycles, List.flatten_cons] at h1
    exact (List.nodup_append.mp h1).1
  simp only [outerCycle, List.nodup_append] at h2
  obtain ⟨⟨⟨h3, _, _⟩, _⟩, _⟩ := h2
  exact List.Nodup.of_map _ h3

theorem faceIdx_outer_gt (ζ : ℕ → Step) {N k : ℕ} (hk : N ≤ k) {d : ℕ}
    (hd : d ∈ (stageN ζ N).outerCycle) {j : ℕ} (h : faceIdx ζ k d = some j) : N < j := by
  obtain ⟨rl, hrl, hdl, hjk, hF⟩ := faceIdx_spec h
  obtain ⟨G, hG, hGt⟩ := faces_extend ζ hk
  rw [hG, List.mem_append] at hrl
  rcases hrl with hrl | hrl
  · exact absurd hd (faceCycle_not_outer (good_stageN ζ N) hrl hdl)
  · obtain ⟨i, hNi, -, hFi⟩ := hGt rl hrl
    have h1 := hF.2.2.1
    have h2 := hFi.2.2.1
    rw [h2] at h1
    have := lamId_inj ζ (Option.some.inj h1)
    omega

theorem outer_of_faces (ζ : ℕ → Step) {N k i jr jl : ℕ} (hk : N ≤ k)
    (hr : faceIdx ζ k (2 * lamId ζ i + 1) = some jr) (hjr : jr ≤ N)
    (hl : faceIdx ζ k (2 * lamId ζ i) = some jl) (hjl : N < jl) :
    lamId ζ i ∈ (stageN ζ N).UL ∨ lamId ζ i ∈ (stageN ζ N).UR := by
  have hgood := good_stageN ζ N
  obtain ⟨rl, hrl, hdl, hjk, hF⟩ := faceIdx_spec hr
  obtain ⟨G, hG, hGt⟩ := faces_extend ζ hk
  have hrlN : rl ∈ (stageN ζ N).faces := by
    rw [hG, List.mem_append] at hrl
    rcases hrl with h | h
    · exact h
    · obtain ⟨i', hNi, -, hFi⟩ := hGt rl h
      have h1 := hF.2.2.1
      rw [hFi.2.2.1] at h1
      have := lamId_inj ζ (Option.some.inj h1)
      omega
  have hlt : 2 * lamId ζ i + 1 < 2 * (stageN ζ N).E.length := faceCycle_lt hgood hrlN hdl
  have hlt' : 2 * lamId ζ i < 2 * (stageN ζ N).E.length := by omega
  obtain ⟨l, hlc, hdl'⟩ := CycPart.exists_cyc hgood.perm hlt'
  have hout : 2 * lamId ζ i ∈ (stageN ζ N).outerCycle := by
    rw [cycles, List.mem_cons] at hlc
    rcases hlc with rfl | hlc
    · exact hdl'
    · exfalso
      obtain ⟨rl', hrl', rfl⟩ := List.mem_map.mp hlc
      obtain ⟨rl'', hrl'', hdl'', hjk'', hF''⟩ := faceIdx_spec hl
      have hrl'k : rl' ∈ (stageN ζ k).faces := by rw [hG]; exact List.mem_append_left _ hrl'
      have hc := faceCycle_eq_of_mem (good_stageN ζ k) hrl'k hrl'' hdl' hdl''
      obtain ⟨lam', T', hl', -⟩ := facesShape_stageN ζ k rl' hrl'k
      obtain ⟨lam'', T'', hl'', -⟩ := facesShape_stageN ζ k rl'' hrl''
      have hlam := faceCycle_inj_lam hl' hl'' hc
      obtain ⟨i', hi'N, hF'⟩ := faces_time ζ N rl' hrl'
      have e1 := hF'.2.2.1
      have e2 := hF''.2.2.1
      rw [hl'] at e1
      rw [hl''] at e2
      simp only [List.head?_cons, Option.some.injEq] at e1 e2
      have := lamId_inj ζ (e1.symm.trans (hlam.trans e2))
      omega
  simp only [outerCycle, List.mem_append, List.mem_map] at hout
  rcases hout with ((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩
  · left; have : lamId ζ i = a := by omega
    rw [this]; exact ha
  · right; have : lamId ζ i = a := by omega
    rw [this]; exact ha
  · omega
  · omega

end BipolarBusemann

end
