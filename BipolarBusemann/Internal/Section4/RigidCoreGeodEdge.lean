module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeodClosed

/-!
# Rigidity core (packet RIGID-CORE), round 2, geodesic part 4: edges at a vertex off the geodesic

`side_edge_closed`: in `M_{0,∞}` (regular walk), let `v` be a vertex that is not the tail of an edge of the
infinite geodesic `pm`.  If an edge of the closed side `SideEdgesHalf ζ (range pm) side` has an end at `v`,
then every edge with an end at `v` belongs to the closed side.  Hence a directed path of `M_{0,∞}` leaves a
closed side of `P_m` only at a vertex of `P_m` (the input of the distance exchange).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- An edge with an end exists in some stage. -/
theorem edge_lt_of_edgeEnd {ζ : ℕ → Step} {e v : ℕ} {σ : Bool} (h : edgeEnd ζ e σ = some v) :
    ∃ K, e < (stageN ζ K).E.length := by
  unfold edgeEnd at h
  obtain ⟨K, hK⟩ := (evLim_some_ev h).exists
  refine ⟨K, ?_⟩
  by_contra hlt
  rw [List.getElem?_eq_none (by omega)] at hK
  simp at hK

/-- **Edges at a vertex off the geodesic.** -/
theorem side_edge_closed {X : XDPKind} {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {x : ℕ} {pm : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x pm) {side : Bool} {v e0 e : ℕ} {σ0 σ : Bool}
    (he0 : edgeEnd ζ e0 σ0 = some v) (he : edgeEnd ζ e σ = some v)
    (hD0 : e0 ∈ SideEdgesHalf ζ (Set.range pm) side)
    (hoff : ∀ t, edgeEnd ζ (pm t) false ≠ some v) : e ∈ SideEdgesHalf ζ (Set.range pm) side := by
  obtain ⟨K0, hK0⟩ := edge_lt_of_edgeEnd he0
  obtain ⟨K1, hK1⟩ := edge_lt_of_edgeEnd he
  -- the vertex of a dart of an existing edge
  have hvt : ∀ (K a : ℕ) (τ : Bool), a < (stageN ζ K).E.length → edgeEnd ζ a τ = some v →
      (stageN ζ K).vt (2 * a + if τ then 1 else 0) = v := by
    intro K a τ ha hav
    cases τ
    · rw [edgeEnd_tail_eq ζ ha] at hav
      simpa [vt_fwd] using Option.some.inj hav
    · rw [edgeEnd_head_eq ζ ha] at hav
      simpa [vt_bwd] using Option.some.inj hav
  have hvlt : v < (stageN ζ K0).nv := by
    have hw := (good_stageN ζ K0).inv.wf.edge_lt hK0
    cases σ0
    · rw [edgeEnd_tail_eq ζ hK0] at he0
      rw [← Option.some.inj he0]; exact hw.1
    · rw [edgeEnd_head_eq ζ hK0] at he0
      rw [← Option.some.inj he0]; exact hw.2
  obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hvlt
  set K := max (max K0 K1) kf with hKd
  have h0 : e0 < (stageN ζ K).E.length := lt_of_lt_of_le hK0 (stageN_E_mono ζ (by omega))
  have h1 : e < (stageN ζ K).E.length := lt_of_lt_of_le hK1 (stageN_E_mono ζ (by omega))
  have hfzK := p41_fz_stageN ζ (show kf ≤ K by omega) hfz
  have hP : ∀ E, E < 2 * (stageN ζ K).E.length → (stageN ζ K).vt E = v → E / 2 ∉ Set.range pm := by
    rintro E hE hvE ⟨s, hs⟩
    have hps : pm s < (stageN ζ K).E.length := by omega
    rcases Nat.even_or_odd' E with ⟨c, rfl | rfl⟩
    · have hc : c = pm s := by omega
      subst hc
      rw [vt_fwd] at hvE
      exact hoff s (by rw [edgeEnd_tail_eq ζ hps, hvE])
    · have hc : c = pm s := by omega
      subst hc
      rw [vt_bwd] at hvE
      exact hoff (s + 1) (by rw [← (hp.2.1 s).2, edgeEnd_head_eq ζ hps, hvE])
  have key := side_vertex_closed hR hfzK hP (d0 := 2 * e0 + if σ0 then 1 else 0)
    (by split <;> omega) (hvt K e0 σ0 h0 he0)
    (by rw [show (2 * e0 + if σ0 then 1 else 0) / 2 = e0 by split <;> omega]; exact hD0)
    (2 * e + if σ then 1 else 0) (by split <;> omega) (hvt K e σ h1 he)
  rwa [show (2 * e + if σ then 1 else 0) / 2 = e by split <;> omega] at key

end BipolarBusemann.Internal.Section4

end
