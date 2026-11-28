module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QDict
public import BipolarBusemann.Internal.Section4.ZhatLawRec
public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.Section4.Lemma413UL

/-!
# `prop_1_8_iv`: the first edge of `β_0` as a hat edge (packet B12b), part 1

For `ζ` with `L`, `R` unbounded below and `T = N^L_0 - 1`:

* `p18b_zhat_prefix`: `Ẑ` and `ζ` agree on `[0, T)`, so `ZwalkN (Ẑ ζ) T = ZwalkN ζ T`;
* `p18b_time_ge`: if the walk `Ẑ ζ` has first coordinate `0` at time `b` and every excursion walk is nonnegative, then
  `b ≤ T` (the first excursion of `Ẑ` is long enough to contain the first `b` steps);
* `p18b_bedge_zero`: if the first edge of the upper-left boundary of the stage of `Ẑ ζ` at time `T` is `λ̂_g` with
  `g ≤ T`, then the first edge of `β_0` is `λ_{jdict ζ g}` (canonical BR2 dictionary).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant

theorem p18b_zwalk_prefix {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) {n : ℕ} (hn : n ≤ NLk ζ 0 - 1) :
    ZwalkN (Zhat ζ) n = ZwalkN ζ n := by
  unfold ZwalkN
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [zl_zhat_lt hG (by omega)]

theorem p18b_lw1_nonneg {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {n : ℕ} (hn : n ≤ NLk ζ 0 - 1) :
    0 ≤ Lw1 ζ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [Lw1, ZwalkN]
  · have := (NLk_spec hL 0).2.2 n (by rw [NRk_zero]; exact hpos) (by omega)
    rw [NRk_zero] at this
    simpa [Lw1, ZwalkN] using this

/-- The first excursion of `Ẑ` has length at least `b` when `L̂(b) = 0`. -/
theorem p18b_time_ge {ζ : ℕ → Step} (hG : ZlGoodSeq ζ)
    (hnn : ∀ j, 0 ≤ (ZwalkN (Zhat (shiftN (NRk ζ 1) ζ)) j).1) {b : ℕ}
    (hb : (ZwalkN (Zhat ζ) b).1 = 0) : b ≤ NLk ζ 0 - 1 := by
  by_contra hlt
  push Not at hlt
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  have hsh : shiftN (NLk ζ 0 - 1 + 1) (Zhat ζ) = Zhat (shiftN (NRk ζ 1) ζ) := by
    funext m
    unfold shiftN
    exact zl_zhat_add hG m
  have hsplit := ZlZwalkN_shiftN (NLk ζ 0 - 1 + 1) (b - (NLk ζ 0 - 1 + 1)) (Zhat ζ)
  rw [hsh, show NLk ζ 0 - 1 + 1 + (b - (NLk ζ 0 - 1 + 1)) = b by omega] at hsplit
  have h1 := hnn (b - (NLk ζ 0 - 1 + 1))
  have h2 : ZwalkN (Zhat ζ) (NLk ζ 0 - 1 + 1) = ZwalkN ζ (NLk ζ 0 - 1) + (1, -1) := by
    rw [ZwalkN_succ, p18b_zwalk_prefix hG le_rfl, zl_zhat_eq hG]
    rfl
  have h3 := p18b_lw1_nonneg hG.1 (n := NLk ζ 0 - 1) le_rfl
  have h4 := congrArg Prod.fst hsplit
  have h5 := congrArg Prod.fst h2
  simp only [Prod.fst_sub, Prod.fst_add] at h4 h5
  change 0 ≤ (ZwalkN ζ (NLk ζ 0 - 1)).1 at h3
  omega

theorem p18b_stage_zero_UL : (stageN (fun _ : ℕ => Step.east) 0).UL = [0] := by
  simp [stageN, KState.init]

/-- **The first edge of `β_0`.** -/
theorem p18b_bedge_zero {ζ : ℕ → Step} (hG : ZlGoodSeq ζ)
    (hnn : ∀ j, 0 ≤ (ZwalkN (Zhat ζ) j).1) {g : ℕ} (hg : g ≤ NLk ζ 0 - 1)
    (hhead : (stageN (Zhat ζ) (NLk ζ 0 - 1)).UL.head? = some (lamId (Zhat ζ) g)) :
    bedge ζ 0 = lamId ζ (jdict ζ g) := by
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  set T := NLk ζ 0 - 1 with hT
  have hnS : ∀ k, k ≤ T → nS ζ k = k := by
    intro k
    induction k with
    | zero => intro _; exact nS_zero ζ
    | succ k ih =>
      intro hk
      have hT1 : T1 ζ (k + 1) := ⟨0, by rw [NRk_zero]; omega, by omega⟩
      rw [(nS_succ_of_T1 hT1).1, ih (by omega)]
  have hM1 := (matchQ_all hG.1 hG.2 0).1 T (by rw [NRk_zero]; omega) (by omega)
  obtain ⟨ι, ν, hd, hUR, P, Ph, Zh, hUL, hULh, hlen, hC⟩ := hM1
  rw [hnS T le_rfl] at hULh
  have hC' : ∀ i ≤ T, ι (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i) := fun i hi => hC i (by rw [hnS T le_rfl]; exact hi)
  -- lengths
  have hst0 : (stageN ζ 0).UL = [0] := by simp [stageN, KState.init]
  have hLw0 : Lw1 ζ 0 = 0 := by simp [Lw1, ZwalkN]
  obtain ⟨Z, hZ, hZl⟩ := ul_stack ζ 0 T (fun m _ hm => by
    have := p18b_lw1_nonneg hG.1 (n := m) (by omega)
    rw [hLw0]; exact this)
  rw [zero_add, hst0] at hZ
  rw [zero_add] at hZl
  simp only [List.length_singleton, Nat.sub_self, List.take_zero, List.nil_append] at hZ
  rw [NRk_zero] at hlen
  have hPl : P.length = 0 := by
    have h1 := congrArg List.length hUL
    rw [hZ] at h1
    simp only [List.length_append, List.length_map] at h1
    have : (Zh.length : ℤ) = Z.length := by rw [hlen, hZl]
    omega
  have hP : P = [] := List.length_eq_zero_iff.mp hPl
  have hLw0' : Lw1 (Zhat ζ) 0 = 0 := by simp [Lw1, ZwalkN]
  obtain ⟨Zh', hZh', hZhl'⟩ := ul_stack (Zhat ζ) 0 T (fun m _ hm => by
    have := hnn m
    rw [hLw0']; exact this)
  have hst0' : (stageN (Zhat ζ) 0).UL = [0] := by simp [stageN, KState.init]
  rw [zero_add, hst0'] at hZh'
  rw [zero_add] at hZhl'
  simp only [List.length_singleton, Nat.sub_self, List.take_zero, List.nil_append] at hZh'
  have hPhl : Ph.length = 0 := by
    have h1 := congrArg List.length hULh
    rw [hZh'] at h1
    simp only [List.length_append] at h1
    have e1 : Lw1 (Zhat ζ) T = Lw1 ζ T := by simp only [Lw1]; rw [p18b_zwalk_prefix hG le_rfl]
    have : (Zh.length : ℤ) = Zh'.length := by
      rw [hlen, hZhl', e1, hLw0, hLw0']
    omega
  have hPh : Ph = [] := List.length_eq_zero_iff.mp hPhl
  rw [hP, List.nil_append] at hUL
  rw [hPh, List.nil_append] at hULh
  -- first element
  rw [hULh] at hhead
  obtain ⟨Zt, rfl⟩ : ∃ Zt, Zh = lamId (Zhat ζ) g :: Zt := by
    cases Zh with
    | nil => simp at hhead
    | cons x xs => simp at hhead; exact ⟨xs, by rw [hhead]⟩
  have hZb : Zblk ζ 0 = (stageN ζ T).UL := by
    unfold Zblk
    rw [NRk_zero, hst0]
    simp [hT]
  have hbe : bedge ζ 0 = ι (lamId (Zhat ζ) g) := by
    unfold bedge
    have : bst ζ 0 = (0, 0) := rfl
    rw [this]
    simp only
    rw [hZb, hUL]
    simp
  rw [hbe, hC' g hg]

end BipolarBusemann.Internal.Section4

end
