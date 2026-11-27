module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.CycMap
public import BipolarBusemann.Internal.Infinite.EmbRun

/-!
# Local structure at interior vertices is preserved by an embedding (packet LL-B1)

For `Emb s S π ψ`: `phi?` and `phiInv?` commute with `pD π` on every dart of `s` that is not on the outer
cycle of `s`; darts at a vertex that is not on the outer cycle of `s` are not on the outer cycle of `S`
after embedding, and no new darts appear at the image vertex.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- A vertex id that is not the start of any dart of the outer cycle. -/
def IntV (s : KState) (v : ℕ) : Prop := ∀ d ∈ s.outerCycle, s.vt d ≠ v

theorem vt_pD {s S : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) {d : ℕ} (hd : d < 2 * s.E.length) :
    S.vt (pD π d) = ψ (s.vt d) := by
  unfold vt
  rw [pD_mod, pD_div]
  split_ifs
  · exact h.tail _ (by omega)
  · exact h.head _ (by omega)

theorem Emb.face_dart {s : KState} (hs : Good s) {d : ℕ} (hd : d < 2 * s.E.length)
    (hno : d ∉ s.outerCycle) : ∃ rl ∈ s.faces, d ∈ faceCycle rl := by
  obtain ⟨l, hl, hdl⟩ := CycPart.exists_cyc hs.perm hd
  rw [cycles, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact absurd hdl hno
  · obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp hl
    exact ⟨rl, hrl, hdl⟩

theorem Loc.phi_transport {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) {d : ℕ} (hd : d < 2 * s.E.length) (hno : d ∉ s.outerCycle) :
    pD π d < 2 * S.E.length ∧ pD π d ∉ S.outerCycle ∧
      S.phi? (pD π d) = (s.phi? d).map (pD π) ∧
      S.phiInv? (pD π d) = (s.phiInv? d).map (pD π) := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs hd hno
  obtain ⟨F, G, hF⟩ := h.faces
  have hrl' : mapFace π rl ∈ S.faces := by
    rw [hF]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩))
  have hcyc : faceCycle rl ∈ s.cycles := by
    simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have hcyc' : faceCycle (mapFace π rl) ∈ S.cycles := by
    simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨_, hrl', rfl⟩)
  have hndS : S.cycles.flatten.Nodup := hS.perm.nodup_iff.mpr List.nodup_range
  have hnds : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  have hmapnd : ((faceCycle rl).map (pD π)).Nodup := by
    have := (List.nodup_flatten.mp hndS).1 _ hcyc'
    rwa [faceCycle_map] at this
  have hdl' : pD π d ∈ faceCycle (mapFace π rl) := by
    rw [faceCycle_map]; exact List.mem_map_of_mem hdl
  refine ⟨pD_lt h.lt hd, outer_disjoint_face hS hrl' hdl', ?_, ?_⟩
  · show CycPart.succIn S.cycles (pD π d) = _
    show _ = (CycPart.succIn s.cycles d).map _
    rw [CycPart.succIn_of_mem hndS hcyc' hdl', CycPart.succIn_of_mem hnds hcyc hdl,
      faceCycle_map, CycPart.nxt_map hmapnd hdl]
    rfl
  · rw [phiInv?_of_mem hndS hcyc' hdl', phiInv?_of_mem hnds hcyc hdl, faceCycle_map,
      CycPart.prv_map hmapnd hdl]
    rfl

end KState

end BipolarBusemann

end
