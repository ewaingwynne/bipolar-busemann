module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodLink
public import BipolarBusemann.Internal.Quadrant.InfGeodFaceDict
public import BipolarBusemann.Internal.Quadrant.BeadFacePersist
public import BipolarBusemann.Internal.Boundary.SelRStep

/-!
# Stability of the rightmost out-edge at the vertices of a bead (packet G4c, part 8)

For a cut stage `m` and a vertex `v` of the bead other than the cut vertex, the rightmost outgoing
dart of the stage `m` is also the rightmost outgoing dart of every later stage
(`rightOut_persist`), so `rightOutHalf ζ v` is the rightmost outgoing edge of the stage `m`
(`rightOutHalf_of_stage`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

theorem outer_iff_fid_none {s : KState} (hs : KState.Good s) (hsh : KState.FacesShape s) {d : ℕ}
    (hd : d < 2 * s.E.length) : d ∈ s.outerCycle ↔ faceIdOfDart s d = none := by
  constructor
  · intro h
    unfold faceIdOfDart
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro rl hrl hc
      exact KState.faceCycle_not_outer hs hrl (by simpa using hc) h
  · intro h
    by_contra hno
    obtain ⟨rl, hrl, hc⟩ := exists_face_of_not_outer hs hd hno
    obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
    have := KState.faceIdOfDart_eq hs hsh hrl h1 hc
    rw [this] at h
    exact absurd h (by simp)

section Stable

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))

include hL hA hB

theorem outer_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1)) :
    d ∈ (stageN ζ m).outerCycle ↔ d ∈ (stageN ζ k).outerCycle := by
  have hEm := E_length_at_cut hL hA
  have hEk := KState.stageN_E_mono ζ hk
  rw [outer_iff_fid_none (KState.good_stageN ζ m) (KState.facesShape_stageN ζ m) (by omega),
    outer_iff_fid_none (KState.good_stageN ζ k) (KState.facesShape_stageN ζ k) (by omega),
    faceId_persist hL hA hB hk hd]

omit hB in
theorem phi_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1))
    (hno : d ∉ (stageN ζ m).outerCycle) :
    d ∉ (stageN ζ k).outerCycle ∧ (stageN ζ k).phi? d = (stageN ζ m).phi? d := by
  have hEm := E_length_at_cut hL hA
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hno, rfl⟩
  | succ k hk ih =>
    have hEk := KState.stageN_E_mono ζ hk
    have := KState.phi_stable (KState.good_stageN ζ k) (ζ k) (d := d) (by omega) ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

theorem presentFwd_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1)) :
    (stageN ζ k).presentFwd d = (stageN ζ m).presentFwd d := by
  have hEm := E_length_at_cut hL hA
  have hEk := KState.stageN_E_mono ζ hk
  obtain ⟨-, -, -, -, hpres', -⟩ := lemma_3_8_second hL hA
  have hpres : ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false :=
    fun e he => (hpres' e he).1
  have hmk : ∀ e, e < (stageN ζ m).E.length →
      ((stageN ζ k).edge e).missing = false :=
    fun e he => (stageN_edge_old ζ hk he).2.2.2 (hpres e he)
  have h1 := KState.presentFwd_iff (s := stageN ζ m) (d := d) (by omega)
  have h2 := KState.presentFwd_iff (s := stageN ζ k) (d := d) (by omega)
  by_cases hev : d % 2 = 0
  · have a1 : (stageN ζ m).presentFwd d = true := h1.mpr ⟨hev, hpres _ (by omega)⟩
    have a2 : (stageN ζ k).presentFwd d = true := h2.mpr ⟨hev, hmk _ (by omega)⟩
    rw [a1, a2]
  · have a1 : (stageN ζ m).presentFwd d = false := by
      by_contra h
      exact hev (h1.mp (by simpa using h)).1
    have a2 : (stageN ζ k).presentFwd d = false := by
      by_contra h
      exact hev (h2.mp (by simpa using h)).1
    rw [a1, a2]

theorem isRightOut_persist {k : ℕ} (hk : m ≤ k) {d : ℕ} (hd : d < 2 * (m + 1)) :
    (stageN ζ k).isRightOut d = (stageN ζ m).isRightOut d := by
  have hEm := E_length_at_cut hL hA
  have hd1 : d ^^^ 1 < 2 * (m + 1) := by
    have := KState.xor1_lt (n := m + 1) (x := d) hd
    omega
  unfold KState.isRightOut
  rw [presentFwd_persist hL hA hB hk hd]
  by_cases hp : (stageN ζ m).presentFwd d = true
  · by_cases ho : (d ^^^ 1) ∈ (stageN ζ m).outerCycle
    · have ho' := (outer_persist hL hA hB hk hd1).mp ho
      simp [hp, ho, ho']
    · obtain ⟨ho', hphi⟩ := phi_persist hL hA hk hd1 ho
      obtain ⟨n, hn, hnlt⟩ := KState.phi_some_of_not_outer (KState.good_stageN ζ m)
        (d := d ^^^ 1) (by omega)
      have hrn : (stageN ζ m).rightNb d = some n := hn
      have hrn' : (stageN ζ k).rightNb d = some n := by
        unfold KState.rightNb; rw [hphi]; exact hn
      have hpn := presentFwd_persist hL hA hB hk (by omega : n < 2 * (m + 1))
      simp [hp, ho, ho', hrn, hrn', hpn]
  · simp [hp]

theorem vt_persist {k : ℕ} (hk : m ≤ k) {x : ℕ} (hx : x < 2 * (m + 1)) :
    (stageN ζ k).vt x = (stageN ζ m).vt x := by
  have hEm := E_length_at_cut hL hA
  have he : x / 2 < (stageN ζ m).E.length := by omega
  obtain ⟨-, h2, h3, -⟩ := stageN_edge_old ζ hk he
  unfold KState.vt
  split_ifs
  · exact h2
  · exact h3

/-- The rightmost outgoing dart at a bead vertex other than the cut vertex is the same in all later
stages. -/
theorem rightOut_persist {v e : ℕ} (hv : v < (stageN ζ m).nv) (hvc : v ≠ endId ζ (m + 1) false)
    (h : (stageN ζ m).rightOut v = some e) {k : ℕ} (hk : m ≤ k) :
    (stageN ζ k).rightOut v = some e := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  have hEm := E_length_at_cut hL hA
  have hEk := KState.stageN_E_mono ζ hk
  have key : ∀ d, ((stageN ζ m).outDarts v).filter (stageN ζ m).isRightOut = [d] →
      ((stageN ζ k).outDarts v).filter (stageN ζ k).isRightOut = [d] := by
    intro d hl
    have hmemm : ∀ x, x ∈ ((stageN ζ m).outDarts v).filter (stageN ζ m).isRightOut ↔ x = d := by
      intro x; rw [hl]; simp
    have transfer : ∀ x, x < 2 * (m + 1) →
        (x ∈ ((stageN ζ k).outDarts v).filter (stageN ζ k).isRightOut ↔
          x ∈ ((stageN ζ m).outDarts v).filter (stageN ζ m).isRightOut) := by
      intro x hx
      simp only [List.mem_filter, KState.mem_outDarts]
      rw [presentFwd_persist hL hA hB hk hx, vt_persist hL hA hB hk hx,
        isRightOut_persist hL hA hB hk hx]
      constructor
      · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
      · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
    have hmemk : ∀ x, x ∈ ((stageN ζ k).outDarts v).filter (stageN ζ k).isRightOut ↔ x = d := by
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
    have hnd : (((stageN ζ k).outDarts v).filter (stageN ζ k).isRightOut).Nodup :=
      (KState.outDarts_nodup _ v).filter _
    generalize ((stageN ζ k).outDarts v).filter (stageN ζ k).isRightOut = L at hmemk hnd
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
  unfold KState.rightOut at h ⊢
  generalize hl : ((stageN ζ m).outDarts v).filter (stageN ζ m).isRightOut = L at h
  rcases L with _ | ⟨d, _ | ⟨d2, t⟩⟩ <;> simp at h
  rw [key d hl]
  simp [h]


end Stable

end BipolarBusemann.Internal.Quadrant

end
