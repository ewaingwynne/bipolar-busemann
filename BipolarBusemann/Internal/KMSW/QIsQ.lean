module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QKMap

/-!
# Invariant I9: `kmapQ s` lies in the class `Q` (packet K4a)

For a reachable state `s` with the extra invariants `QExtra s` (proved along runs in `QExtra.lean`,
`QExtraFace.lean`) the marked map `kmapQ s` satisfies every clause of `QMap.IsQ`: the clauses are read on the
vertex ids using `Good.vt_eq_iff` (vertex ids are the rotation cycles).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

theorem getElem_of_map_eq {α β : Type*} {f : α → β} {l' : List α} {l : List β} (h : l'.map f = l)
    (i : ℕ) (hi : i < l'.length) : f l'[i] = l[i]'(h ▸ by simpa using hi) := by
  subst h; simp

/-! ### The classification of edges and vertex facts -/

theorem edge_cls (h : Good s) {e : ℕ} (he : e < s.E.length) :
    ((s.edge e).missing = false) ∨ e ∈ s.UR ∨ e ∈ s.LL := by
  by_cases hm : (s.edge e).missing = false
  · exact Or.inl hm
  · rcases h.geo.miss e he (by simpa using hm) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

theorem a0_mem_ssV (s : KState) : a0 s ∈ ssV s := by simp [ssV_eq]

theorem head_ne_a0 (h : Good s) (hq : QExtra s) {e : ℕ} (he : e < s.E.length) :
    (s.edge e).head ≠ a0 s := by
  intro heq
  have hdis := h.inv.ur_ss
  rcases edge_cls h he with hm | hu | hl
  · exact h.inv.src_pres e he hm (heq ▸ a0_mem_ssV s)
  · exact hdis _ (Inv.head_mem_urV hu) (heq ▸ a0_mem_ssV s)
  · have hnd := hq.ssnd
    rw [ssV_eq, List.nodup_cons] at hnd
    exact hnd.1 (by rw [← heq]; exact List.mem_map_of_mem hl)

theorem tz_mem (s : KState) : tz s ∈ urV s := by
  have : urV s ≠ [] := by simp [urV]
  unfold tz
  rw [List.getLast?_eq_getLast_of_ne_nil this]
  simpa using List.getLast_mem this

theorem tz_not_mem_dropLast (h : Good s) : tz s ∉ (urV s).dropLast := by
  have hne : urV s ≠ [] := by simp [urV]
  have hnd := h.inv.ur_nodup
  have hsplit := List.dropLast_append_getLast hne
  have : tz s = (urV s).getLast hne := by
    unfold tz; rw [List.getLast?_eq_getLast_of_ne_nil hne]; rfl
  rw [this]
  intro hmem
  rw [← hsplit] at hnd
  have := (List.nodup_append.mp hnd).2.2
  exact this _ hmem _ (by simp) rfl

theorem tail_ne_tz (h : Good s) {e : ℕ} (he : e < s.E.length) : (s.edge e).tail ≠ tz s := by
  intro heq
  have hdis := h.inv.ur_ss
  rcases edge_cls h he with hm | hu | hl
  · exact h.inv.snk_pres e he hm (heq ▸ tz_mem s)
  · apply tz_not_mem_dropLast h
    rw [← heq, ← h.inv.ur_chain]
    exact List.mem_map_of_mem hu
  · exact hdis _ (heq ▸ tz_mem s) (h.inv.src_ll e hl).1

theorem tz_eq_t2 {s : KState} (hi : Inv s) {t1 t2 : ℕ} (h1 : ∃ a, s.FW a s.UL t1)
    (h2 : s.FW t1 s.UR t2) : tz s = t2 := by
  obtain ⟨a, h1⟩ := h1
  have htold : (s.edge s.active).head = t1 := FW.head_active hi.wf.ne h1
  cases hUR : s.UR with
  | nil =>
    rw [hUR, FW_nil_iff] at h2
    subst h2
    simp [tz, urV, hUR, htold]
  | cons e UR' =>
    rw [hUR] at h2
    have hl := FW.head_last h2 (by simp)
    have : urV s = (s.edge s.active).head :: (s.edge e).head :: UR'.map (fun f => (s.edge f).head) := by
      simp [urV, hUR]
    unfold tz
    rw [this, List.getLast?_cons_cons]
    have hne : (e :: UR') ≠ [] := by simp
    have hmap : ((e :: UR').map (fun f => (s.edge f).head)).getLast? =
        some ((s.edge ((e :: UR').getLast hne)).head) := by
      rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
    rw [List.map_cons] at hmap
    rw [hmap, ← hl]
    rfl

end KState

end BipolarBusemann

end
