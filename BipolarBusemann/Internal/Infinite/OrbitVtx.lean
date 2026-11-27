module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Frozen.KMSW.KState_phiInv_opt
public import BipolarBusemann.Frozen.KMSW.KState_leftNb
public import BipolarBusemann.Frozen.KMSW.KState_rightNb
public import BipolarBusemann.Frozen.KMSW.KState_isLeftOut
public import BipolarBusemann.Frozen.KMSW.KState_isRightOut
public import BipolarBusemann.Frozen.KMSW.KState_leftOut
public import BipolarBusemann.Frozen.KMSW.KState_rightOut
public import BipolarBusemann.Frozen.KMSW.KState_outDarts
public import BipolarBusemann.Frozen.KMSW.KState_presentFwd

/-!
# Rotation and `phiInv?` of a reachable stage (packet LL-B1)

`leftNb` is the rotation `rot = α ∘ φ⁻¹` of the abstract map `kmapCM`, read through `phiInv?`.
(That vertex ids are the rotation orbits is `Good.vt_eq_iff`, packet K4a.)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace CycPart

/-- The cyclic predecessor of `d` in `l` (default `0`). -/
def prv (l : List ℕ) (d : ℕ) : ℕ := l.getD ((l.idxOf d + l.length - 1) % l.length) 0

theorem prv_nxt {l : List ℕ} (hnd : l.Nodup) {e : ℕ} (he : e ∈ l) : prv l (nxt l e) = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hL : 0 < l.length := by omega
  rw [nxt_getElem hnd hi]
  unfold prv
  have hj : (i + 1) % l.length < l.length := Nat.mod_lt _ hL
  rw [hnd.idxOf_getElem _ hj]
  have : ((i + 1) % l.length + l.length - 1) % l.length = i := by
    by_cases h : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt h]
      have : i + 1 + l.length - 1 = i + l.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h2 : i + 1 = l.length := by omega
      rw [h2, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [this]
  simp [List.getD_eq_getElem?_getD, hi]

end CycPart

namespace KState

theorem phiInv?_eq {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.phiInv? d.1 = some (((phiOf h)⁻¹ d).1) := by
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  set e := (phiOf h)⁻¹ d with he
  have hde : phiOf h e = d := by simp [he]
  obtain ⟨l, hl, hel⟩ := CycPart.exists_cyc h.perm e.2
  have h1 : d.1 = CycPart.nxt l e.1 := by
    rw [← hde, phiOf, CycPart.phiPerm_val h.perm hl e hel]
  have hdl : d.1 ∈ l := h1 ▸ CycPart.nxt_mem hel
  have hs : (s.cycles.find? (fun c => decide (d.1 ∈ c))).isSome :=
    List.find?_isSome.mpr ⟨l, hl, by simpa using hdl⟩
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hs
  have hl'mem := List.mem_of_find?_eq_some hl'
  have hl'p := List.find?_some hl'
  have hdl' : d.1 ∈ l' := by simpa using hl'p
  have hll := CycPart.cyc_unique hnd hl hl'mem hdl hdl'
  subst hll
  have hcn : l.Nodup := (List.nodup_flatten.mp hnd).1 l hl
  have hP := CycPart.prv_nxt hcn hel
  rw [← h1] at hP
  unfold CycPart.prv at hP
  have hlt : (l.idxOf d.1 + l.length - 1) % l.length < l.length :=
    Nat.mod_lt _ (List.length_pos_of_mem hdl)
  unfold phiInv?
  rw [hl']
  simp only [Option.bind_some, List.head?_drop]
  rw [List.getElem?_eq_getElem hlt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hP
  rw [hP]

theorem leftNb_eq_rot {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.leftNb d.1 = some ((kmapCM s h).rot d).1 := by
  unfold leftNb
  rw [phiInv?_eq h d]
  simp only [Option.map_some]
  congr 1

end KState

end BipolarBusemann

end
