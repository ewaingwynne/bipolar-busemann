module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.OrbitVtx
public import BipolarBusemann.Internal.Infinite.EmbDef

/-!
# Transport of the face permutation along an embedding (packet LL-B1)

If a face cycle `l` of `s` is mapped by `pD π` onto a face cycle of `S`, then `phi?` and `phiInv?` commute with
`pD π` on the darts of `l`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace CycPart

theorem nxt_map {l : List ℕ} {f : ℕ → ℕ} (hnd : (l.map f).Nodup) {d : ℕ} (hd : d ∈ l) :
    nxt (l.map f) (f d) = f (nxt l d) := by
  have hl : l.Nodup := List.Nodup.of_map _ hnd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < (l.map f).length := by simpa using hi
  have e1 : f l[i] = (l.map f)[i]'hi' := by simp
  rw [e1, nxt_getElem hnd hi', nxt_getElem hl hi]
  simp

theorem prv_map {l : List ℕ} {f : ℕ → ℕ} (hnd : (l.map f).Nodup) {d : ℕ} (hd : d ∈ l) :
    prv (l.map f) (f d) = f (prv l d) := by
  have hl : l.Nodup := List.Nodup.of_map _ hnd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < (l.map f).length := by simpa using hi
  have e1 : f l[i] = (l.map f)[i]'hi' := by simp
  have hL : 0 < l.length := by omega
  rw [e1]
  unfold prv
  rw [hnd.idxOf_getElem i hi', hl.idxOf_getElem i hi]
  have hk : (i + l.length - 1) % l.length < l.length := Nat.mod_lt _ hL
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

end CycPart

namespace KState

theorem phiInv?_of_mem {s : KState} (hnd : s.cycles.flatten.Nodup) {l : List ℕ} (hl : l ∈ s.cycles)
    {d : ℕ} (hd : d ∈ l) : s.phiInv? d = some (CycPart.prv l d) := by
  have hs : (s.cycles.find? (fun c => decide (d ∈ c))).isSome :=
    List.find?_isSome.mpr ⟨l, hl, by simpa using hd⟩
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hs
  have hl'mem := List.mem_of_find?_eq_some hl'
  have hl'p := List.find?_some hl'
  have hdl' : d ∈ l' := by simpa using hl'p
  have hll := CycPart.cyc_unique hnd hl hl'mem hd hdl'
  subst hll
  have hlt : (l.idxOf d + l.length - 1) % l.length < l.length :=
    Nat.mod_lt _ (List.length_pos_of_mem hd)
  unfold phiInv?
  rw [hl']
  simp only [Option.bind_some, List.head?_drop, CycPart.prv, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]

theorem faceCycle_map (π : ℕ → ℕ) (rl : List ℕ × List ℕ) :
    faceCycle (mapFace π rl) = (faceCycle rl).map (pD π) := by
  unfold faceCycle mapFace
  simp only [List.map_append, List.map_map, List.map_reverse]
  congr 1
  · apply List.map_congr_left; intro e _; simp [pD_fwd]
  · congr 1; apply List.map_congr_left; intro e _; simp [pD_bwd]

/-- Outer-cycle darts and the darts of the recorded faces are disjoint. -/
theorem outer_disjoint_face {S : KState} (hS : Good S) {rl : List ℕ × List ℕ} (hrl : rl ∈ S.faces)
    {d : ℕ} (hd : d ∈ faceCycle rl) : d ∉ S.outerCycle := by
  have hnd : S.cycles.flatten.Nodup := hS.perm.nodup_iff.mpr List.nodup_range
  simp only [cycles, List.flatten_cons] at hnd
  have hdis := (List.nodup_append.mp hnd).2.2
  intro ho
  exact hdis d ho d (List.mem_flatten.mpr ⟨faceCycle rl, List.mem_map.mpr ⟨rl, hrl, rfl⟩, hd⟩) rfl

end KState

end BipolarBusemann

end
