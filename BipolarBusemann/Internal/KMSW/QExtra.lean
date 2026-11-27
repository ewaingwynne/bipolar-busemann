module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.KMSW.GeoAcyc

/-!
# Extra list-level invariants for the marked-map class `Q` (packet K4a)

`QExtra s` records, for a reachable state, what the invariant `Inv` lacks for the completed map to have a
*unique* source and sink: the lower-left vertex chain `ssV` is `Nodup`, and every vertex other than the
initial vertex `a0` of the boundary (resp. the terminal vertex `tz`) has an incoming (resp. outgoing)
edge, counting missing edges.  Proved by induction along `KState.step`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The initial vertex of the boundary paths. -/
def a0 (s : KState) : ℕ := (s.edge (s.UL.headD 0)).tail

/-- The terminal vertex of the boundary paths (the last entry of `urV`). -/
def tz (s : KState) : ℕ := (urV s).getLast?.getD 0

theorem ssV_eq (s : KState) : ssV s = a0 s :: s.LL.map (fun e => (s.edge e).head) := rfl

/-- Extra invariants of reachable states. -/
structure QExtra (s : KState) : Prop where
  ssnd : (ssV s).Nodup
  inc : ∀ v < s.nv, v ≠ a0 s → ∃ e < s.E.length, (s.edge e).head = v
  out : ∀ v < s.nv, v ≠ tz s → ∃ e < s.E.length, (s.edge e).tail = v

theorem QExtra.init : QExtra KState.init := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ssV, KState.init, edge_def]
  · intro v hv hne
    refine ⟨0, by simp [KState.init], ?_⟩
    simp only [KState.init] at hv
    simp only [a0, KState.init, edge_def] at hne ⊢
    interval_cases v <;> simp_all
  · intro v hv hne
    refine ⟨0, by simp [KState.init], ?_⟩
    simp only [KState.init] at hv
    simp only [tz, urV, active, KState.init, edge_def] at hne ⊢
    interval_cases v <;> simp_all

theorem urV_stepEast_nil {s : KState} (hUR : s.UR = []) :
    urV s.stepEast = [s.nv] ∧ urV s = [ft s] := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  constructor
  · have : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
      simp [edge_def, hE]
    simp [urV, active, hUL, hUR', this]
  · simp [urV, hUR, ft]

theorem QExtra.stepEast_nil {s : KState} (hi : Inv s) (hq : QExtra s) (hUR : s.UR = []) :
    QExtra s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  have hold : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    simp [edge_def, hE, List.getElem?_append_left hf]
  have hnew : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    simp [edge_def, hE]
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
  obtain ⟨hu1, hu2⟩ := urV_stepEast_nil hUR
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hw.ne
  have hUL0 : s.stepEast.UL.headD 0 = s.UL.headD 0 := by simp [hUL, hl]
  have ha0 : a0 s.stepEast = a0 s := by
    unfold a0; rw [hUL0, hold _ (hw.ul_lt _ (by simp [hl]))]
  have hssV : ssV s.stepEast = ssV s := by
    rw [ssV_eq, ssV_eq, ha0, hLL]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [hold e (hw.ll_lt e he)]
  have htz : tz s.stepEast = s.nv := by simp [tz, hu1]
  have htz' : tz s = ft s := by simp [tz, hu2]
  refine ⟨by rw [hssV]; exact hq.ssnd, ?_, ?_⟩
  · intro v hv hne
    rw [hnv] at hv
    by_cases hvl : v < s.nv
    · rw [ha0] at hne
      obtain ⟨f, hf, hfv⟩ := hq.inc v hvl hne
      exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩
    · have : v = s.nv := by omega
      subst this
      exact ⟨s.E.length, by omega, by rw [hnew]⟩
  · intro v hv hne
    rw [htz, hnv] at *
    have hvl : v < s.nv := by omega
    by_cases hvt : v = ft s
    · refine ⟨s.E.length, by omega, ?_⟩
      rw [hnew, hvt]; rfl
    · obtain ⟨f, hf, hfv⟩ := hq.out v hvl (by rw [htz']; exact hvt)
      exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩

theorem QExtra.stepEast_cons {s : KState} (hi : Inv s) (hq : QExtra s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : QExtra s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hw.ne
  have hUL0 : s.stepEast.UL.headD 0 = s.UL.headD 0 := by simp [hUL, hl]
  have ha0 : a0 s.stepEast = a0 s := by
    unfold a0; rw [hUL0, (hth _).1]
  have hssV : ssV s.stepEast = ssV s := by
    rw [ssV_eq, ssV_eq, ha0, hLL]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [(hth e).2]
  have htz : tz s.stepEast = tz s := by
    have h1 : urV s.stepEast = (s.edge e).head :: UR'.map (fun f => (s.edge f).head) := by
      simp [urV, active, hUL, hUR', (hth _).2]
    have h2 : urV s = ft s :: (s.edge e).head :: UR'.map (fun f => (s.edge f).head) := by
      simp [urV, hUR, ft]
    unfold tz
    rw [h1, h2, List.getLast?_cons_cons]
  refine ⟨by rw [hssV]; exact hq.ssnd, ?_, ?_⟩
  · intro v hv hne
    rw [hnv] at hv
    rw [ha0] at hne
    obtain ⟨f, hf, hfv⟩ := hq.inc v hv hne
    exact ⟨f, by rw [hlen]; exact hf, by rw [(hth f).2]; exact hfv⟩
  · intro v hv hne
    rw [hnv] at hv
    rw [htz] at hne
    obtain ⟨f, hf, hfv⟩ := hq.out v hv hne
    exact ⟨f, by rw [hlen]; exact hf, by rw [(hth f).1]; exact hfv⟩

end KState

end BipolarBusemann

end
