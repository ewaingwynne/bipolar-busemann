module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodStable
public import BipolarBusemann.Internal.Infinite.LocalOut
public import BipolarBusemann.Internal.Infinite.OrbitVtx

/-!
# Stability of the leftmost out-edge at the vertices of a bead (packet G4c, part 13)

The mirror of `InfGeodStable`: `leftOut_persist`, `leftOutHalf_of_stage`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

theorem phiInv_stable {s : KState} (hs : KState.Good s) (t : Step) {d : ℕ}
    (hd : d < 2 * s.E.length) (hno : d ∉ s.outerCycle) :
    d ∉ (s.step t).outerCycle ∧ (s.step t).phiInv? d = s.phiInv? d := by
  obtain ⟨_, h2, h3, h4⟩ := KState.Loc.phi_transport hs (hs.step t) (KState.Loc.step hs t) hd hno
  rw [KState.pD_id] at h2 h4
  exact ⟨h2, by rw [h4]; cases s.phiInv? d <;> simp [KState.pD_id]⟩

section Stable

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))

include hL hA hB

omit hB in
theorem phiInv_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1))
    (hno : d ∉ (stageN ζ m).outerCycle) :
    d ∉ (stageN ζ k).outerCycle ∧ (stageN ζ k).phiInv? d = (stageN ζ m).phiInv? d := by
  have hEm := E_length_at_cut hL hA
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hno, rfl⟩
  | succ k hk ih =>
    have hEk := KState.stageN_E_mono ζ hk
    have := phiInv_stable (KState.good_stageN ζ k) (ζ k) (d := d) (by omega) ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

theorem isLeftOut_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1)) :
    (stageN ζ k).isLeftOut d = (stageN ζ m).isLeftOut d := by
  have hEm := E_length_at_cut hL hA
  unfold KState.isLeftOut
  rw [presentFwd_persist hL hA hB hk hd]
  by_cases hp : (stageN ζ m).presentFwd d = true
  · by_cases ho : d ∈ (stageN ζ m).outerCycle
    · have ho' := (outer_persist hL hA hB hk hd).mp ho
      simp [hp, ho, ho']
    · obtain ⟨ho', hphi⟩ := phiInv_persist hL hA hk hd ho
      obtain ⟨n0, hn0, hn0lt⟩ : ∃ n0, (stageN ζ m).phiInv? d = some n0 ∧ n0 < 2 * (m + 1) := by
        have := KState.phiInv?_eq (KState.good_stageN ζ m) ⟨d, by omega⟩
        exact ⟨_, this, by have := ((KState.phiOf (KState.good_stageN ζ m))⁻¹ ⟨d, by omega⟩).2; omega⟩
      have hn : (stageN ζ m).leftNb d = some (n0 ^^^ 1) := by
        unfold KState.leftNb; rw [hn0]; rfl
      have hn' : (stageN ζ k).leftNb d = some (n0 ^^^ 1) := by
        unfold KState.leftNb; rw [hphi, hn0]; rfl
      have hlt : n0 ^^^ 1 < 2 * (m + 1) := KState.xor1_lt (n := m + 1) hn0lt
      have hpn := presentFwd_persist hL hA hB hk hlt
      simp [hp, ho, ho', hn, hn', hpn]
  · simp [hp]

/-- The leftmost outgoing dart at a bead vertex other than the cut vertex is the same in all later
stages. -/
theorem leftOut_persist {v e : ℕ} (hv : v < (stageN ζ m).nv) (hvc : v ≠ endId ζ (m + 1) false)
    (h : (stageN ζ m).leftOut v = some e) {k : ℕ} (hk : m ≤ k) :
    (stageN ζ k).leftOut v = some e := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  have hEm := E_length_at_cut hL hA
  have hEk := KState.stageN_E_mono ζ hk
  have key : ∀ d, ((stageN ζ m).outDarts v).filter (stageN ζ m).isLeftOut = [d] →
      ((stageN ζ k).outDarts v).filter (stageN ζ k).isLeftOut = [d] := by
    intro d hl
    have hmemm : ∀ x, x ∈ ((stageN ζ m).outDarts v).filter (stageN ζ m).isLeftOut ↔ x = d := by
      intro x; rw [hl]; simp
    have transfer : ∀ x, x < 2 * (m + 1) →
        (x ∈ ((stageN ζ k).outDarts v).filter (stageN ζ k).isLeftOut ↔
          x ∈ ((stageN ζ m).outDarts v).filter (stageN ζ m).isLeftOut) := by
      intro x hx
      simp only [List.mem_filter, KState.mem_outDarts]
      rw [presentFwd_persist hL hA hB hk hx, vt_persist hL hA hB hk hx,
        isLeftOut_persist hL hA hB hk hx]
      constructor
      · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
      · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
    have hmemk : ∀ x, x ∈ ((stageN ζ k).outDarts v).filter (stageN ζ k).isLeftOut ↔ x = d := by
      intro x
      constructor
      · intro hx
        have hx' := hx
        rw [List.mem_filter] at hx'
        obtain ⟨hlt, hp, hvt⟩ := KState.mem_outDarts.mp hx'.1
        by_cases hxm : x < 2 * (m + 1)
        · exact (hmemm x).mp ((transfer x hxm).mp hx)
        · exfalso
          have hev : x % 2 = 0 := ((KState.presentFwd_iff hlt).mp hp).1
          have hkm : m + 1 ≤ k := by
            by_contra hnk
            have : k = m := by omega
            subst this
            omega
          have hCI := cutInv_all hL hUR hz hB hkm
          have h1 := hCI.e1 (x / 2) (by omega) (by omega)
          have h2 : (stageN ζ k).vt x = ((stageN ζ k).edge (x / 2)).tail := by
            unfold KState.vt; rw [if_pos hev]
          have h3 : ((stageN ζ k).edge (x / 2)).tail = v := h2.symm.trans hvt
          rw [h3] at h1
          rcases h1 with h1 | h1
          · exact hvc (h1.trans (endId_succ_east_nil hUR hz).symm)
          · omega
      · rintro rfl
        have hd := (hmemm x).mpr rfl
        have hd' := hd
        rw [List.mem_filter] at hd'
        obtain ⟨hlt, -, -⟩ := KState.mem_outDarts.mp hd'.1
        exact (transfer x (by omega)).mpr hd
    have hnd : (((stageN ζ k).outDarts v).filter (stageN ζ k).isLeftOut).Nodup :=
      (KState.outDarts_nodup _ v).filter _
    generalize ((stageN ζ k).outDarts v).filter (stageN ζ k).isLeftOut = L at hmemk hnd
    rcases L with _ | ⟨a, t⟩
    · exact absurd ((hmemk d).mpr rfl) (by simp)
    · have ha : a = d := (hmemk a).mp (by simp)
      subst ha
      have : t = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        have := (hmemk x).mp (by simp [hx])
        subst this
        exact (List.nodup_cons.mp hnd).1 hx
      rw [this]
  unfold KState.leftOut at h ⊢
  generalize hl : ((stageN ζ m).outDarts v).filter (stageN ζ m).isLeftOut = L at h
  rcases L with _ | ⟨d, _ | ⟨d2, t⟩⟩ <;> simp at h
  rw [key d hl]
  simp [h]



theorem leftOutHalf_of_stage {v e : ℕ} (hv : v < (stageN ζ m).nv) (hvc : v ≠ endId ζ (m + 1) false)
    (h : (stageN ζ m).leftOut v = some e) : leftOutHalf ζ v = some e := by
  apply evLim_eq_some
  filter_upwards [Filter.eventually_ge_atTop m] with k hk
  exact leftOut_persist hL hA hB hv hvc h hk

end Stable

end BipolarBusemann.Internal.Quadrant

end
