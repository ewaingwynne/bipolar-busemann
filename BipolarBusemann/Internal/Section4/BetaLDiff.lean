module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaLShift
public import BipolarBusemann.Internal.Section4.BetaLBasic

/-!
# Lemma 4.2 helpers (packet B2-pre): finite symmetric difference of `β_n^L` and `β_m^L`

Mirror of `rightTimes_finite_diff` (IN7): for `n ≤ m`, `β_m^L(k) ∈ β_n^L` for `k > m - n` and
`β_n^L(k) ∈ β_m^L` for `k > ulW ξ n m`; hence the two differences are finite (`betaL_symmDiff_finite`).
-/

@[expose] public section

namespace BipolarBusemann

open Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem betaL_of_eventually {ξ : ℤ → Step} (hO : OscZ ξ) {n : ℤ} {k : ℕ} (hk : 0 < k) {t : ℤ}
    (h : ∀ᶠ a in atBot, ulT ξ n a k = some t) : betaL ξ n ⟨k, hk⟩ = some t := by
  obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO n ⟨k, hk⟩
  obtain ⟨a, ha, ha'⟩ := (h.and h2).exists
  simp only [PNat.mk_coe] at ha'
  rw [ha] at ha'
  rw [h1, Option.some.inj ha']

/-- `β_m^L(k) ∈ β_n^L` for `k > m - n`. -/
theorem betaL_mem_of_large {ξ : ℤ → Step} (hO : OscZ ξ) {n m : ℤ} (hnm : n ≤ m) {k : ℕ+}
    (hk : (m - n).toNat < (k : ℕ)) {t : ℤ} (h : betaL ξ m k = some t) :
    ∃ j : ℕ+, betaL ξ n j = some t := by
  choose g hg using ulT_eventually ξ hO n
  obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO m k
  rw [h1] at h
  have ht : t' = t := Option.some.inj h
  subst ht
  have hS : ∀ᶠ a in atBot, ∀ k' ∈ Finset.range ((k : ℕ) + ulW ξ n m + 1), ulT ξ n a k' = some (g k') :=
    (Filter.eventually_all_finset _).2 (fun k' _ => hg k')
  obtain ⟨a, ⟨hS', h2'⟩, han⟩ := ((hS.and h2).and (eventually_le_atBot n)).exists
  obtain ⟨x, q, hx, hq, hA, -⟩ := ul_shift ξ han hnm
  have hkx : x ≤ (k : ℕ) := by omega
  have hk' : q + ((k : ℕ) - x) ∈ Finset.range ((k : ℕ) + ulW ξ n m + 1) := by
    rw [Finset.mem_range]; omega
  have e1 := hS' _ hk'
  rw [← hA _ hkx, h2'] at e1
  have hpos : 0 < q + ((k : ℕ) - x) := by omega
  have := betaL_of_eventually hO hpos (hg (q + ((k : ℕ) - x)))
  exact ⟨⟨_, hpos⟩, by rw [this, ← Option.some.inj e1]⟩

/-- `β_n^L(k) ∈ β_m^L` for `k > ulW ξ n m`. -/
theorem betaL_mem_of_large' {ξ : ℤ → Step} (hO : OscZ ξ) {n m : ℤ} (hnm : n ≤ m) {k : ℕ+}
    (hk : ulW ξ n m < (k : ℕ)) {t : ℤ} (h : betaL ξ n k = some t) :
    ∃ j : ℕ+, betaL ξ m j = some t := by
  choose g hg using ulT_eventually ξ hO m
  obtain ⟨t', h1, h2⟩ := betaL_eq ξ hO n k
  rw [h1] at h
  have ht : t' = t := Option.some.inj h
  subst ht
  have hS : ∀ᶠ a in atBot, ∀ k' ∈ Finset.range ((k : ℕ) + (m - n).toNat + 1),
      ulT ξ m a k' = some (g k') :=
    (Filter.eventually_all_finset _).2 (fun k' _ => hg k')
  obtain ⟨a, ⟨hS', h2'⟩, han⟩ := ((hS.and h2).and (eventually_le_atBot n)).exists
  obtain ⟨x, q, hx, hq, -, hB⟩ := ul_shift ξ han hnm
  have hkq : q ≤ (k : ℕ) := by omega
  have hk' : x + ((k : ℕ) - q) ∈ Finset.range ((k : ℕ) + (m - n).toNat + 1) := by
    rw [Finset.mem_range]; omega
  have e1 := hS' _ hk'
  rw [← hB _ hkq, h2'] at e1
  have hpos : 0 < x + ((k : ℕ) - q) := by omega
  have := betaL_of_eventually hO hpos (hg (x + ((k : ℕ) - q)))
  exact ⟨⟨_, hpos⟩, by rw [this, ← Option.some.inj e1]⟩

theorem finite_pnat_le (b : ℕ) : {k : ℕ+ | (k : ℕ) ≤ b}.Finite :=
  (Set.finite_Iic b.succPNat).subset (fun k hk => by
    simp only [Set.mem_setOf_eq] at hk
    simp only [Set.mem_Iic, ← PNat.coe_le_coe, Nat.succPNat_coe]; omega)

/-- (R-L3) the specific pair: finite symmetric difference of the edge sets of `β_m^L` and `β_n^L`. -/
theorem betaL_symmDiff_finite {ξ : ℤ → Step} (hO : OscZ ξ) {n m : ℤ} (hnm : n ≤ m) :
    {t | (∃ k : ℕ+, betaL ξ n k = some t) ∧ ¬ ∃ k : ℕ+, betaL ξ m k = some t}.Finite ∧
    {t | (∃ k : ℕ+, betaL ξ m k = some t) ∧ ¬ ∃ k : ℕ+, betaL ξ n k = some t}.Finite := by
  constructor
  · refine ((finite_pnat_le (ulW ξ n m)).image (fun k => (betaL ξ n k).getD 0)).subset ?_
    rintro t ⟨⟨k, hk⟩, hn⟩
    refine ⟨k, ?_, by simp only [hk]; rfl⟩
    by_contra hlt
    exact hn (betaL_mem_of_large' hO hnm (by simpa using hlt) hk)
  · refine ((finite_pnat_le (m - n).toNat).image (fun k => (betaL ξ m k).getD 0)).subset ?_
    rintro t ⟨⟨k, hk⟩, hn⟩
    refine ⟨k, ?_, by simp only [hk]; rfl⟩
    by_contra hlt
    exact hn (betaL_mem_of_large hO hnm (by simpa using hlt) hk)

end BipolarBusemann

end
