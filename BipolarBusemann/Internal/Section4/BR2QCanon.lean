module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QDict

/-!
# BR2 at the quiver level (packet BR2+), part 2: consequences of the canonical dictionary

For `ζ` with `L`, `R` unbounded below (the hypotheses of `lemma413_BR2`), the `i`-th active edge `λ̂_i` of `Ẑ`
corresponds to `λ_{jdict ζ i}`, and the endpoints correspond:

* `canon_lam_S1c`: `λ_{jdict ζ i}` is an `S_1`-created edge;
* `canon_endId_iff`: `endId ζ (jdict ζ i) σ = endId ζ (jdict ζ i') σ'` iff `endId (Zhat ζ) i σ = endId (Zhat ζ) i' σ'`;
* `canon_surj`: every `S_1`-created active edge of `ζ` is some `λ_{jdict ζ i}`;
* `canon_jdict_inj`: `jdict ζ` is injective.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem canon_at {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (M N : ℕ) :
    ∃ k ι ν, DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν ∧ CanonQ ζ k ι ∧
      M ≤ nS ζ k ∧ N ≤ k := by
  obtain ⟨k0, hk0⟩ := nS_unbounded hL hR M
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR (max k0 N)
  exact ⟨max k0 N, ι, ν, hd, hC, hk0.trans (nS_mono ζ (le_max_left _ _)), le_max_right _ _⟩

theorem canon_endId {ζ : ℕ → Step} {k : ℕ} {ι ν : ℕ → ℕ}
    (hd : DictB (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι ν) (hC : CanonQ ζ k ι)
    {i : ℕ} (hi : i ≤ nS ζ k) (hj : jdict ζ i ≤ k) (σ : Bool) :
    endId ζ (jdict ζ i) σ = ν (endId (Zhat ζ) i σ) := by
  have ha : lamId (Zhat ζ) i < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (KState.lamId_lt _ i) (KState.stageN_E_mono _ hi)
  have erec := hd.erec _ ha
  rw [hC i hi] at erec
  rw [endId_eq_edge_ends ζ hj σ, endId_eq_edge_ends (Zhat ζ) hi σ, erec]
  cases σ <;> rfl

theorem canon_endId_lt {ζ : ℕ → Step} (m i : ℕ) (hi : i ≤ m) (σ : Bool) :
    endId (Zhat ζ) i σ < (stageN (Zhat ζ) m).nv := by
  have ha : lamId (Zhat ζ) i < (stageN (Zhat ζ) m).E.length :=
    lt_of_lt_of_le (KState.lamId_lt _ i) (KState.stageN_E_mono _ hi)
  have h := ((KState.good_stageN (Zhat ζ) m).inv.wf.edge_lt ha)
  rw [endId_eq_edge_ends (Zhat ζ) hi σ]
  cases σ
  · exact h.1
  · exact h.2

theorem canon_endId_iff {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (i i' : ℕ) (σ σ' : Bool) :
    endId ζ (jdict ζ i) σ = endId ζ (jdict ζ i') σ' ↔
      endId (Zhat ζ) i σ = endId (Zhat ζ) i' σ' := by
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR (max i i') (max (jdict ζ i) (jdict ζ i'))
  have hi : i ≤ nS ζ k := (le_max_left _ _).trans hM
  have hi' : i' ≤ nS ζ k := (le_max_right _ _).trans hM
  have hj : jdict ζ i ≤ k := (le_max_left _ _).trans hN
  have hj' : jdict ζ i' ≤ k := (le_max_right _ _).trans hN
  rw [canon_endId hd hC hi hj, canon_endId hd hC hi' hj']
  constructor
  · intro h
    exact hd.νinj _ _ (canon_endId_lt _ _ hi σ) (canon_endId_lt _ _ hi' σ') h
  · intro h; rw [h]

theorem canon_lam_S1c {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (i : ℕ) : S1c ζ (lamId ζ (jdict ζ i)) := by
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR i 0
  have ha : lamId (Zhat ζ) i < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (KState.lamId_lt _ i) (KState.stageN_E_mono _ hM)
  have := (hd.rng _ ha).2
  rwa [hC i hM] at this

theorem canon_surj {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {e : ℕ} (he : IsActiveEdge ζ e) (hs : S1c ζ e) :
    ∃ i, lamId ζ (jdict ζ i) = e := by
  obtain ⟨j, rfl⟩ := he
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR 0 j
  have hlt := KState.lamId_lt ζ j
  have hlt' : lamId ζ j < (stageN ζ k).E.length := lt_of_lt_of_le hlt (KState.stageN_E_mono _ hN)
  obtain ⟨a, ha, hia⟩ := hd.surj _ hlt' hs
  have hflag := hd.erec a ha
  have hpres : ((stageN ζ k).edge (lamId ζ j)).missing = false :=
    KState.stageN_present ζ hN hlt (KState.lamId_present ζ j)
  rw [hia] at hflag
  have hm : ((stageN (Zhat ζ) (nS ζ k)).edge a).missing = false := by
    have := congrArg (fun r => r.missing) hflag
    simp only at this
    rw [← this]; exact hpres
  obtain ⟨i, hi, rfl⟩ := KState.present_is_lam (Zhat ζ) (nS ζ k) a ha hm
  exact ⟨i, by rw [← hia, hC i hi]⟩

theorem canon_jdict_inj {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {i i' : ℕ} (h : jdict ζ i = jdict ζ i') : i = i' := by
  obtain ⟨k, ι, ν, hd, hC, hM, hN⟩ := canon_at hL hR (max i i') 0
  have hi : i ≤ nS ζ k := (le_max_left _ _).trans hM
  have hi' : i' ≤ nS ζ k := (le_max_right _ _).trans hM
  have e1 := hC i hi
  have e2 := hC i' hi'
  rw [h, ← e2] at e1
  have ha : lamId (Zhat ζ) i < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (KState.lamId_lt _ i) (KState.stageN_E_mono _ hi)
  have ha' : lamId (Zhat ζ) i' < (stageN (Zhat ζ) (nS ζ k)).E.length :=
    lt_of_lt_of_le (KState.lamId_lt _ i') (KState.stageN_E_mono _ hi')
  exact KState.lamId_inj _ (hd.inj _ _ ha ha' e1)

end BipolarBusemann.Internal.Section4

end
