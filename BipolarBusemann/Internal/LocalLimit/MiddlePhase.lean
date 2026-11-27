/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.MiddleTransfer
public import BipolarBusemann.Internal.LocalLimit.PathsPhases5
public import BipolarBusemann.Internal.LocalLimit.ConnectorRoute

/-!
# Middle phase of Lemma A.1, step (M6): the free segment followed by the exact-length connector

Fix `W : Weights`, `P : PathNums` supported by `W`, and `α, γ` in the window
(`MiddleWindow W.η α γ`).  For `n = m + k d` with `n ≥ n₂`, `q = ⌊n^α⌋`, `z = zpt P q`:

* `middle_phase`: `k ≥ q` and there is `T ≤ C₄ √n` with
  `P_ν[z + S(j) ∈ ℤ²_{≥1} for all j ≤ i, z + S(i) = z] ≥ (40 K₁² n)⁻¹ · q_m^T`,
  `i = (k - q) d` (the walk is the free segment of `i' = i - T` steps from `z` to `z + x*` inside
  the ball of radius `q/2`, then the exact connector of `T` steps of `A₀` back to `z`), where
  `q_m = min_{A₀} ν > 0`;
* `middle_phase_exp`: the same with `q_m^T ≥ exp(-C'' √n)`.

The constants `n₂`, `C₄`, `C''`, `q_m` depend on `W`, `P`, `α`, `γ` only, never on `k` or `n`.
Components: `freeEvent` (the free segment, via `truncated_transfer`), `exists_support_list_of_freeEvent`
(a list of support steps realising `x*`), the connector `stepConnector_back` (LL-A1),
`free_connector_subset_pathEvent` (cone containment via `ball_zpt_subset`, LL-A2) and
`lawN_free_connector` (independence of the first `i'` steps and the next `T` steps).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory BipolarBusemann BipolarBusemann.Internal.Walk
open BipolarBusemann.Infrastructure.Probability BipolarBusemann.Infrastructure.Arith
open BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

theorem ae_nu_mem_stepSupport (W : Weights) : ∀ᵐ s ∂W.nu, s ∈ stepSupport W := by
  rw [ae_iff]
  have : {a | ¬ a ∈ stepSupport W} = ⋃ i ∈ {a | ¬ a ∈ stepSupport W}, {i} := by
    ext; simp
  rw [this, measure_biUnion_null_iff (Set.to_countable _)]
  intro i hi
  rw [nu_singleton]
  by_contra hne
  exact hi hne

theorem ae_lawN_mem_stepSupport (W : Weights) : ∀ᵐ ζ ∂W.lawN, ∀ t, ζ t ∈ stepSupport W := by
  rw [ae_all_iff]
  intro t
  have hmeas : Measurable (fun ζ : ℕ → Step => ζ t) := measurable_pi_apply t
  refine ae_of_ae_map hmeas.aemeasurable (p := fun s => s ∈ stepSupport W) ?_
  have : W.lawN.map (fun ζ : ℕ → Step => ζ t) = W.nu :=
    Measure.infinitePi_map_eval (fun _ : ℕ => W.nu) t
  rw [this]
  exact ae_nu_mem_stepSupport W

theorem listSum_range_map (ζ : ℕ → Step) (N : ℕ) :
    listSum ((List.range N).map ζ) = ZwalkN ζ N := by
  induction N with
  | zero => simp [ZwalkN]
  | succ N ih =>
    rw [List.range_succ, List.map_append, listSum_append, ih]
    simp [ZwalkN, Finset.sum_range_succ]

/-- **Lemma A.** A free event of positive probability contains a list of support steps. -/
theorem exists_support_list_of_freeEvent (W : Weights) {q N : ℕ} {x : ℤ × ℤ}
    (h : W.lawN (freeEvent q N x) ≠ 0) :
    ∃ l : List Step, l.length = N ∧ (∀ s ∈ l, s ∈ stepSupport W) ∧ listSum l = x := by
  have h2 : W.lawN (freeEvent q N x ∩ {ζ | ∀ t, ζ t ∈ stepSupport W}) ≠ 0 := by
    intro h0
    apply h
    refine nonpos_iff_eq_zero.1 ?_
    have hae := ae_lawN_mem_stepSupport W
    rw [ae_iff] at hae
    calc W.lawN (freeEvent q N x) ≤ W.lawN (freeEvent q N x ∩ {ζ | ∀ t, ζ t ∈ stepSupport W} ∪
        {ζ | ¬ ∀ t, ζ t ∈ stepSupport W}) := by
          refine measure_mono fun ζ hζ => ?_
          by_cases hc : ∀ t, ζ t ∈ stepSupport W
          · exact Or.inl ⟨hζ, hc⟩
          · exact Or.inr hc
      _ ≤ 0 := by
          refine (measure_union_le _ _).trans ?_
          rw [h0, hae]; simp
  obtain ⟨ζ, ⟨hζ1, hζ2⟩⟩ := nonempty_of_measure_ne_zero h2
  refine ⟨(List.range N).map ζ, by simp, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    exact hζ2 t
  · rw [listSum_range_map]; exact hζ1.1

theorem norm_listSum_le (l : List Step) (M : ℝ) (h : ∀ s ∈ l, ‖s.vec‖ ≤ M) :
    ‖listSum l‖ ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listSum_cons, List.length_cons]
    calc ‖a.vec + listSum l‖ ≤ ‖a.vec‖ + ‖listSum l‖ := norm_add_le _ _
      _ ≤ M + (l.length * M) := add_le_add (h a (by simp)) (ih fun s hs => h s (by simp [hs]))
      _ = _ := by push_cast; ring

theorem norm_partSum_le (l : List Step) (M : ℝ) (hM : 0 ≤ M) (h : ∀ s ∈ l, ‖s.vec‖ ≤ M)
    (t : ℕ) : ‖partSum l t‖ ≤ t * M := by
  have h1 : partSum l t = listSum (l.take t) := rfl
  rw [h1]
  refine (norm_listSum_le _ M fun s hs => h s (List.mem_of_mem_take hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast List.length_take_le t l) hM

/-- **Lemma B.** The free segment followed by the connector is a path of the cone. -/
theorem free_connector_subset_pathEvent (P : PathNums) {q N : ℕ} {x : ℤ × ℤ} {l' : List Step}
    (M : ℝ) (hM : 0 ≤ M) (hl' : ∀ s ∈ l', ‖s.vec‖ ≤ M) (hsum : x + listSum l' = 0)
    (hx : ‖x‖ + l'.length * M ≤ ((q * (P.m / 4) : ℕ) : ℝ))
    (hq : (q : ℝ) / 2 ≤ ((q * (P.m / 4) : ℕ) : ℝ)) :
    freeEvent q N x ∩ shiftN N ⁻¹' fixedCyl l' ⊆
      pathEvent (P.zpt q) (N + l'.length) (P.zpt q) := by
  rintro ζ ⟨⟨hζ1, hζ2⟩, hζ3⟩
  have hZ : ∀ t ≤ l'.length, ZwalkN ζ (N + t) = x + partSum l' t := fun t ht => by
    rw [ZwalkN_add, hζ1, ZwalkN_eq_partSum hζ3 t ht]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hZ _ le_rfl, partSum_length_eq_listSum, hsum, add_zero]
  · apply P.ball_zpt_subset q
    rw [dist_eq_norm, add_sub_cancel_left]
    by_cases hjN : j ≤ N
    · exact ((hζ2 j hjN).le).trans hq
    · obtain ⟨t, rfl⟩ : ∃ t, j = N + t := ⟨j - N, by omega⟩
      have ht : t ≤ l'.length := by omega
      rw [hZ t ht]
      calc ‖x + partSum l' t‖ ≤ ‖x‖ + ‖partSum l' t‖ := norm_add_le _ _
        _ ≤ ‖x‖ + t * M := by
            gcongr
            exact norm_partSum_le l' M hM hl' t
        _ ≤ ‖x‖ + l'.length * M := by
            gcongr
        _ ≤ _ := hx

/-- **Lemma C.** Independence of the free segment and the connector cylinder. -/
theorem lawN_free_connector (W : Weights) {q N : ℕ} {x : ℤ × ℤ} {l' : List Step} (qm : ℝ≥0∞)
    (hl' : ∀ s ∈ l', qm ≤ W.nuMass s) :
    W.lawN (freeEvent q N x) * qm ^ l'.length ≤
      W.lawN (freeEvent q N x ∩ shiftN N ⁻¹' fixedCyl l') := by
  have h1 := prob_inter_shiftN W.nu (depsBelow_freeEvent q N x) (measurableSet_freeEvent q N x)
    Step.east (measurableSet_fixedCyl l')
  have h2 := pow_length_le_fixedCyl W.nu qm l' fun a ha => by
    rw [nu_singleton]; exact hl' a ha
  change W.lawN _ = _ at h1
  rw [h1]
  exact mul_le_mul_right h2 _

/-! ### Eventual inequalities -/

open Filter in
theorem eventually_mul_sqrt_le_rpow (C : ℝ) {β : ℝ} (hβ : 1 / 2 < β) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ (n : ℝ) ^ β / 2 := by
  have ev := eventually_const_mul_rpow_neg_le (b := β - 1 / 2) (by linarith) (2 * C) 1 one_pos
  filter_upwards [ev, eventually_ge_atTop 1] with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have e : C * Real.sqrt n = (2 * C * (n : ℝ) ^ (-(β - 1 / 2))) * ((n : ℝ) ^ β / 2) := by
    have h1 : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(β - 1 / 2)) * (n : ℝ) ^ β := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [hsq, h1]; ring
  rw [e]
  calc (2 * C * (n : ℝ) ^ (-(β - 1 / 2))) * ((n : ℝ) ^ β / 2) ≤ 1 * ((n : ℝ) ^ β / 2) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := one_mul _

open Filter in
theorem eventually_mul_sqrt_le_self (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ (n : ℝ) / 4 := by
  have ev := eventually_const_mul_rpow_neg_le (b := 1 / 2) (by norm_num) (4 * C) 1 one_pos
  filter_upwards [ev, eventually_ge_atTop 1] with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have e : C * Real.sqrt n = (4 * C * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) / 4) := by
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn0.ne']; norm_num
    rw [hsq, h2]; ring
  rw [e]
  calc (4 * C * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) / 4) ≤ 1 * ((n : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := one_mul _

open Filter in
theorem eventually_mul_rpow_le_self (C : ℝ) {β : ℝ} (hβ : β < 1) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ β ≤ (n : ℝ) / 4 := by
  have ev := eventually_const_mul_rpow_neg_le (b := 1 - β) (by linarith) (4 * C) 1 one_pos
  filter_upwards [ev, eventually_ge_atTop 1] with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : C * (n : ℝ) ^ β = (4 * C * (n : ℝ) ^ (-(1 - β))) * ((n : ℝ) / 4) := by
    have h2 : (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
    rw [h2]; ring
  rw [e]
  calc (4 * C * (n : ℝ) ^ (-(1 - β))) * ((n : ℝ) / 4) ≤ 1 * ((n : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := one_mul _

theorem PathNums.d_pos (P : PathNums) : 0 < P.d := by
  have h1 := P.four_le_u
  have h2 := P.d_eq
  have : 2 * P.u ≤ P.d := by omega
  omega

open Filter in
/-- **(M6) The middle phase of Lemma A.1.** -/
theorem middle_phase (W : Weights) (P : PathNums) (hP : P.Supported W) {α γ : ℝ}
    (hw : MiddleWindow W.η α γ) :
    ∃ (qm : ℝ≥0∞) (C₄ : ℝ) (n₂ : ℕ), 0 < qm ∧ qm ≤ 1 ∧
      ∀ n k : ℕ, n = P.m + k * P.d → n₂ ≤ n →
        qOf α n ≤ k ∧ ∃ T : ℕ, (T : ℝ) ≤ C₄ * Real.sqrt n ∧
          ENNReal.ofReal (1 / (40 * (K1 W ^ 2 * n))) * qm ^ T ≤
            W.lawN (pathEvent (P.zpt (qOf α n)) ((k - qOf α n) * P.d) (P.zpt (qOf α n))) := by
  obtain ⟨A₀, C₀, hYA, hAS, hconn⟩ := stepConnector_back W {Step.east}
    (by simpa using east_mem_stepSupport W)
  have heastA : Step.east ∈ A₀ := hYA (by simp)
  have hK1 := K1_pos W
  set a : ℝ := K1 W + driftC W with ha
  have ha0 : 0 ≤ a := add_nonneg hK1.le (driftC_nonneg W)
  set M₀ : ℝ := ((A₀.sup fun s => supNat s.vec : ℕ) : ℝ) with hM₀
  have hM₀0 : 0 ≤ M₀ := Nat.cast_nonneg _
  have hM₀le : ∀ s ∈ A₀, ‖s.vec‖ ≤ M₀ := fun s hs => by
    rw [norm_vec_eq]
    exact Nat.cast_le.2 (Finset.le_sup (f := fun s : Step => supNat s.vec) hs)
  set qm : ℝ≥0∞ := A₀.inf W.nuMass with hqm
  have hqm_mem : ∃ s ∈ A₀, qm = W.nuMass s := Finset.exists_mem_eq_inf A₀ ⟨_, heastA⟩ _
  have hqm0 : 0 < qm := by
    obtain ⟨s, hs, hqs⟩ := hqm_mem
    rw [hqs]
    exact pos_iff_ne_zero.2 (hAS hs)
  have hqm1 : qm ≤ 1 := by
    have : qm ≤ W.nuMass Step.east := Finset.inf_le heastA
    refine this.trans ?_
    rw [← nu_singleton]; exact prob_le_one
  have hqmle : ∀ s ∈ A₀, qm ≤ W.nuMass s := fun s hs => Finset.inf_le hs
  set C₄ : ℝ := C₀ * (a + 1) + 1 with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  set C₃ : ℝ := a + C₄ * M₀ with hC₃
  obtain ⟨n₁, htr⟩ := truncated_transfer W hw
  have hev : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 4 * P.m ≤ n ∧ 4 ≤ K1 W ^ 2 * n ∧
      (P.d : ℝ) * (n : ℝ) ^ α ≤ n / 4 ∧ C₄ * Real.sqrt n ≤ n / 4 ∧
      C₃ * Real.sqrt n ≤ (n : ℝ) ^ α / 2 := by
    have hK2 : 0 < K1 W ^ 2 := by positivity
    filter_upwards [eventually_ge_atTop (max 4 (4 * P.m)), eventually_ge_atTop ⌈4 / K1 W ^ 2⌉₊,
      eventually_mul_rpow_le_self (P.d : ℝ) hw.alpha_lt_one, eventually_mul_sqrt_le_self C₄,
      eventually_mul_sqrt_le_rpow C₃ hw.alpha_gt_half] with n h1 h2 h3 h4 h5
    refine ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, ?_, h3, h4, h5⟩
    have : 4 / K1 W ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [div_le_iff₀ hK2] at this
    linarith
  obtain ⟨n₅, hev⟩ := eventually_atTop.1 hev
  refine ⟨qm, C₄, max n₁ n₅, hqm0, hqm1, fun n k hnk hn => ?_⟩
  have hnn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hn4, hnm, hKn, hdα, hC4, hC3⟩ := hev n (le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  set q := qOf α n with hq
  have hqle : (q : ℝ) ≤ (n : ℝ) ^ α := qOf_le hw.alpha_pos.le n
  have hqlow : (n : ℝ) ^ α / 2 ≤ q := half_rpow_le_qOf hw.alpha_pos.le (by omega)
  have hd0 : 0 < P.d := P.d_pos
  have hdR : (0 : ℝ) < P.d := by exact_mod_cast hd0
  have hnR : (n : ℝ) = P.m + k * P.d := by exact_mod_cast hnk
  have hmR : (P.m : ℝ) ≤ n / 4 := by
    have : (4 * P.m : ℝ) ≤ n := by exact_mod_cast hnm
    linarith
  have hqd : (q : ℝ) * P.d ≤ n / 4 := by
    calc (q : ℝ) * P.d ≤ (n : ℝ) ^ α * P.d := mul_le_mul_of_nonneg_right hqle hdR.le
      _ = P.d * (n : ℝ) ^ α := by ring
      _ ≤ _ := hdα
  have hkd : 3 * (n : ℝ) / 4 ≤ k * P.d := by linarith
  have hqk : q ≤ k := by
    by_contra hcon
    have h1 : k < q := not_le.1 hcon
    have h2 : k * P.d < q * P.d := Nat.mul_lt_mul_of_pos_right h1 hd0
    have h3 : (k : ℝ) * P.d < q * P.d := by exact_mod_cast h2
    linarith
  refine ⟨hqk, ?_⟩
  -- the lengths
  set i : ℕ := (k - q) * P.d with hi
  have hiR : (i : ℝ) = k * P.d - q * P.d := by
    rw [hi, Nat.sub_mul]
    push_cast [Nat.cast_sub (Nat.mul_le_mul_right P.d hqk)]
    ring
  have hi_low : (n : ℝ) / 2 ≤ i := by rw [hiR]; linarith
  have hi_le : (i : ℝ) ≤ n := by
    rw [hiR]
    have : (0 : ℝ) ≤ P.m := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ q * P.d := by positivity
    linarith
  set T : ℕ := ⌈(C₀ : ℝ) * (a * Real.sqrt n + 1)⌉₊ with hT
  have hTle : (T : ℝ) ≤ C₄ * Real.sqrt n := by
    have h1 : (T : ℝ) < (C₀ : ℝ) * (a * Real.sqrt n + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (C₀ : ℝ) * (a * Real.sqrt n + 1) + 1 ≤ C₄ * Real.sqrt n := by
      rw [hC₄]
      have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
      nlinarith
    linarith
  have hTi : T ≤ i := by
    have : (T : ℝ) ≤ i := by linarith
    exact_mod_cast this
  obtain ⟨N, hNdef⟩ : ∃ N, N = i - T := ⟨_, rfl⟩
  have hNT : N + T = i := by omega
  have hNR : (N : ℝ) = i - T := by
    have := hNT
    have h' : (N : ℝ) + T = i := by exact_mod_cast hNT
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by rw [hNR]; linarith
    exact_mod_cast this
  have hNn : N ≤ n := by
    have : (N : ℝ) ≤ n := by rw [hNR]; linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    exact_mod_cast this
  have hKN : 1 ≤ K1 W ^ 2 * N := by
    have : (n : ℝ) / 4 ≤ N := by rw [hNR]; linarith
    have hK2 : 0 < K1 W ^ 2 := by positivity
    nlinarith
  obtain ⟨x, hxnorm, hxmass⟩ := htr n hnn₁ N hN1 hNn hKN
  have hmass0 : W.lawN (freeEvent q N x) ≠ 0 := by
    intro h0
    rw [h0] at hxmass
    have hpos : (0 : ℝ) < 1 / (40 * (K1 W ^ 2 * n)) := by positivity
    exact absurd (ENNReal.ofReal_pos.2 hpos) (not_lt.2 (le_of_le_of_eq hxmass rfl))
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_support_list_of_freeEvent W hmass0
  -- the connector
  have hsupx : (supNat x : ℝ) ≤ a * Real.sqrt n := by
    rw [← norm_eq_supNat]; exact hxnorm
  have hCT : C₀ * (supNat (l.map Step.vec).sum + 1) ≤ T := by
    have : (l.map Step.vec).sum = x := hl3
    rw [this]
    have h1 : (C₀ : ℝ) * ((supNat x : ℝ) + 1) ≤ T := by
      refine le_trans ?_ (Nat.le_ceil _)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hdvd : P.d ∣ l.length + T := by
    rw [hl1, hNT]; exact Dvd.intro_left _ rfl
  obtain ⟨l', hl'1, hl'2, hl'3⟩ := hconn l hl2 (P.stepPeriod_dvd_d hP) hdvd hCT
  have hsum : x + listSum l' = 0 := by
    have : (l.map Step.vec).sum = x := hl3
    rw [this] at hl'3; exact hl'3
  refine ⟨T, hTle, ?_⟩
  -- the cone condition
  have hmq : q ≤ q * (P.m / 4) := by
    have := P.four_mul_le q; omega
  have hmqR : (q : ℝ) ≤ ((q * (P.m / 4) : ℕ) : ℝ) := by exact_mod_cast hmq
  have hqpos : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hcone : ‖x‖ + (l'.length : ℝ) * M₀ ≤ ((q * (P.m / 4) : ℕ) : ℝ) := by
    rw [hl'1]
    have h1 : (T : ℝ) * M₀ ≤ C₄ * Real.sqrt n * M₀ := mul_le_mul_of_nonneg_right hTle hM₀0
    calc ‖x‖ + (T : ℝ) * M₀ ≤ a * Real.sqrt n + C₄ * Real.sqrt n * M₀ := add_le_add hxnorm h1
      _ = C₃ * Real.sqrt n := by rw [hC₃]; ring
      _ ≤ (n : ℝ) ^ α / 2 := hC3
      _ ≤ q := hqlow
      _ ≤ _ := hmqR
  have hsubset := free_connector_subset_pathEvent P (q := q) (N := N) (x := x) (l' := l') M₀ hM₀0
    (fun s hs => hM₀le s (hl'2 s hs)) hsum hcone ((by linarith : (q : ℝ) / 2 ≤ q).trans hmqR)
  have hprob := lawN_free_connector W (q := q) (N := N) (x := x) (l' := l') qm
    (fun s hs => hqmle s (hl'2 s hs))
  rw [hl'1] at hprob hsubset
  rw [← hNT]
  calc ENNReal.ofReal (1 / (40 * (K1 W ^ 2 * n))) * qm ^ T
      ≤ W.lawN (freeEvent q N x) * qm ^ T := by gcongr
    _ ≤ _ := hprob
    _ ≤ _ := measure_mono hsubset

/-- **(M6), exponential form.**  For `n = m + k d ≥ n₂` (so `k ≥ q = ⌊n^α⌋`), the walk started at
`z = zpt q` returns to `z` after `i = n - m - q d = (k - q) d` steps inside the cone with
probability at least `exp(-C'' √n) / (40 K₁² n)`. -/
theorem middle_phase_exp (W : Weights) (P : PathNums) (hP : P.Supported W) {α γ : ℝ}
    (hw : MiddleWindow W.η α γ) :
    ∃ (C'' : ℝ) (n₂ : ℕ), 0 ≤ C'' ∧ ∀ n k : ℕ, n = P.m + k * P.d → n₂ ≤ n →
      qOf α n ≤ k ∧
        ENNReal.ofReal (Real.exp (-(C'' * Real.sqrt n)) / (40 * (K1 W ^ 2 * n))) ≤
          W.lawN (pathEvent (P.zpt (qOf α n)) ((k - qOf α n) * P.d) (P.zpt (qOf α n))) := by
  obtain ⟨qm, C₄, n₂, hqm0, hqm1, h⟩ := middle_phase W P hP hw
  have hqmne : qm ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqm1
  set r : ℝ := qm.toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hqm0.ne' hqmne
  have hr1 : r ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hqm1
    simpa using this
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  refine ⟨max (C₄ * (-Real.log r)) 0, n₂, le_max_right _ _, fun n k hnk hn => ?_⟩
  obtain ⟨hqk, T, hT, hP'⟩ := h n k hnk hn
  refine ⟨hqk, le_trans ?_ hP'⟩
  set C'' : ℝ := max (C₄ * (-Real.log r)) 0 with hC''
  have hC''ge : C₄ * (-Real.log r) ≤ C'' := le_max_left _ _
  have hqmeq : qm = ENNReal.ofReal r := (ENNReal.ofReal_toReal hqmne).symm
  have hpow : ENNReal.ofReal (Real.exp (-(C'' * Real.sqrt n))) ≤ qm ^ T := by
    rw [hqmeq, ← ENNReal.ofReal_pow hr0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : r ^ T = Real.exp (T * Real.log r) := by
      rw [← Real.exp_log hr0, ← Real.exp_nat_mul, Real.log_exp]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hT (neg_nonneg.2 hlog), mul_le_mul_of_nonneg_right hC''ge hs]
  calc ENNReal.ofReal (Real.exp (-(C'' * Real.sqrt n)) / (40 * (K1 W ^ 2 * n)))
      = ENNReal.ofReal (1 / (40 * (K1 W ^ 2 * n))) *
          ENNReal.ofReal (Real.exp (-(C'' * Real.sqrt n))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := by gcongr

end BipolarBusemann.Internal.LocalLimit

end
