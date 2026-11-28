module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusLimVtx
public import BipolarBusemann.Internal.Section4.QBusAe
public import BipolarBusemann.Frozen.Infinite.shiftSeq

/-!
# QB2: the measurable Busemann function `busLim` and its uniqueness (packet QB2)

The Busemann function along a boundary family `u` of the quiver `HalfPlane ζ`, as an explicit
(`ecLim`-style) functional of the walk `ζ`: `busAlong X ζ e a b` is the eventually constant value of
`XDP(a, e_{m+1}) - XDP(b, e_{m+1})` (both distances finite), `e : ℕ → Option ℕ` the vertex ids of a
target sequence (`eastVtx ζ` for `busLim`, `busLimY`, `busLimZ`; the cut vertices `qbCutSeq ζ` for the
quadrant map), and `0` if there is no such value.  Every distance is taken in the named carrier
`V := HalfPlane ζ` (ERRATA R6, F7).

* `measurable_busAlong`, `measurable_busLim`, `measurable_busLimY`, `measurable_busLimZ`,
  `measurable_busLim_shift`, `measurable_busLimY_shift`, `measurable_busLimZ_shift`:
  measurability (everywhere, no a.s. input), via the EC lemma `Meas.measurable_ecLim`.
* `busAlong_eq_of_isBusemann`: **uniqueness**.  If the target sequence `seqOf ζ e` is an admissible
  sequence for the family `u` and `U` is a Busemann function of `u` (`IsBusemann`), then
  `U k = busAlong X ζ e (u k) (u 0)`.  `isBusemann_busAlong` repackages: `busAlong` is a Busemann function
  as soon as one exists.
* `busAlong_cut_eq_qbBus`, `ae_busAlong_cut_east`, `ae_busAlong_cut_left`: for a quadrant walk, the
  cut vertex target gives the QB1 function `qbBus`, hence `busAlong` is the Busemann function of every
  boundary family, almost surely, with `qbSeq ζ` an admissible sequence.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-! ### The functional -/

/-- One step of the limit: `XDP(a, w) - XDP(b, w)` for `w = e (m + 1)` (junk `0` if `e (m+1) = none`),
if both distances in `HalfPlane ζ` are finite. -/
def qbStepAlong (X : XDPKind) (ζ : ℕ → Step) (e : ℕ → Option ℕ) (a b m : ℕ) : Option ℤ :=
  match XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ ((e (m + 1)).getD 0)),
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ b) (hpOf ζ ((e (m + 1)).getD 0)) with
    | some p, some q => some ((p : ℤ) - q)
    | _, _ => none

/-- The Busemann increment `U(a) - U(b)` along the target sequence `e`: the eventually constant value of
`qbStepAlong`, and `0` if there is none. -/
def busAlong (X : XDPKind) (ζ : ℕ → Step) (e : ℕ → Option ℕ) (a b : ℕ) : ℤ :=
  if h : ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e a b m = some c then h.choose else 0

theorem qbStepAlong_eq_some_iff {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {a b m : ℕ}
    {c : ℤ} : qbStepAlong X ζ e a b m = some c ↔ ∃ p q : ℕ,
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ ((e (m + 1)).getD 0)) = some p ∧
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ b) (hpOf ζ ((e (m + 1)).getD 0)) = some q ∧
        (p : ℤ) - q = c := by
  unfold qbStepAlong
  cases h1 : XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ ((e (m + 1)).getD 0)) with
  | none => simp
  | some p =>
    cases h2 : XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ b) (hpOf ζ ((e (m + 1)).getD 0)) with
    | none => simp
    | some q => simp

theorem busAlong_eq_of_eventually {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {a b : ℕ}
    {c : ℤ} (h : ∀ᶠ m in atTop, qbStepAlong X ζ e a b m = some c) : busAlong X ζ e a b = c := by
  have hex : ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e a b m = some c := ⟨c, h⟩
  unfold busAlong
  rw [dif_pos hex]
  obtain ⟨m, h1, h2⟩ := (hex.choose_spec.and h).exists
  exact Option.some.inj (h1.symm.trans h2)

theorem busAlong_eq_zero {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {a b : ℕ}
    (h : ¬ ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e a b m = some c) : busAlong X ζ e a b = 0 := by
  unfold busAlong
  rw [dif_neg h]

theorem busAlong_self (X : XDPKind) (ζ : ℕ → Step) (e : ℕ → Option ℕ) (a : ℕ) :
    busAlong X ζ e a a = 0 := by
  by_cases hex : ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e a a m = some c
  · obtain ⟨m, hm⟩ := hex.choose_spec.exists
    rw [qbStepAlong_eq_some_iff] at hm
    obtain ⟨p, q, h1, h2, h3⟩ := hm
    have : p = q := Option.some.inj (h1.symm.trans h2)
    subst this
    refine busAlong_eq_of_eventually (c := 0) ?_
    have := hex.choose_spec
    filter_upwards [this] with m hm
    rw [qbStepAlong_eq_some_iff] at hm ⊢
    obtain ⟨p, q, h1, h2, h3⟩ := hm
    have : p = q := Option.some.inj (h1.symm.trans h2)
    subst this
    exact ⟨p, p, h1, h1, by simp⟩
  · exact busAlong_eq_zero hex

/-! ### Measurability -/

theorem qbMeasOpt_stepAlong (X : XDPKind) {E : (ℕ → Step) → ℕ → Option ℕ}
    (hE : ∀ m, QbMeasOpt fun ζ => E ζ m) {a b : (ℕ → Step) → ℕ} (ha : Measurable a)
    (hb : Measurable b) (m : ℕ) :
    QbMeasOpt fun ζ => qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m := by
  intro c
  have hw : Measurable fun ζ => (E ζ (m + 1)).getD 0 := (hE (m + 1)).measurable_getD
  have h1 := qbMeasOpt_fin_comp X ha hw
  have h2 := qbMeasOpt_fin_comp X hb hw
  have : {ζ | qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m = some c} =
      ⋃ p : ℕ, ⋃ q : ℕ, ({ζ | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ (a ζ))
          (hpOf ζ ((E ζ (m + 1)).getD 0)) = some p} ∩
        {ζ | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ (b ζ))
          (hpOf ζ ((E ζ (m + 1)).getD 0)) = some q}) ∩ {_ζ | (p : ℤ) - q = c} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, qbStepAlong_eq_some_iff]
    constructor
    · rintro ⟨p, q, h1, h2, h3⟩; exact ⟨p, q, ⟨h1, h2⟩, h3⟩
    · rintro ⟨p, q, ⟨h1, h2⟩, h3⟩; exact ⟨p, q, h1, h2, h3⟩
  rw [this]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    ((h1 p).inter (h2 q)).inter (MeasurableSet.const _)

/-- **Measurability of `busAlong`** (the EC pattern): for measurable families of target ids `E` and
measurable vertex ids `a`, `b`, the map `ζ ↦ busAlong X ζ (E ζ) (a ζ) (b ζ)` is measurable. -/
theorem measurable_busAlong (X : XDPKind) {E : (ℕ → Step) → ℕ → Option ℕ}
    (hE : ∀ m, QbMeasOpt fun ζ => E ζ m) {a b : (ℕ → Step) → ℕ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun ζ => busAlong X ζ (E ζ) (a ζ) (b ζ) := by
  have hf : ∀ (m : ℕ) (o : Option ℤ),
      MeasurableSet {ζ | qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m = o} := by
    intro m o
    have h := qbMeasOpt_stepAlong X hE ha hb m
    cases o with
    | none => exact h.none_set
    | some c => exact h c
  have hec := Meas.measurable_ecLim (f := fun m ζ => qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m) hf
  let g : Option (Option ℤ) → ℤ := fun o => match o with | some (some c) => c | _ => 0
  have key : (fun ζ => busAlong X ζ (E ζ) (a ζ) (b ζ)) =
      g ∘ Meas.ecLim (fun m ζ => qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m) := by
    funext ζ
    by_cases hex : ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m = some c
    · obtain ⟨c, hc⟩ := hex
      rw [busAlong_eq_of_eventually hc]
      have := Meas.ecLim_eq_some (f := fun m ζ => qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m) hc
      simp [g, this]
    · rw [busAlong_eq_zero hex]
      simp only [Function.comp]
      cases h : Meas.ecLim (fun m ζ => qbStepAlong X ζ (E ζ) (a ζ) (b ζ) m) ζ with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some c =>
          exfalso
          exact hex ⟨c, Meas.ecLim_eq_some_iff.1 h⟩
  rw [key]
  exact (measurable_from_top (f := g)).comp hec

theorem measurable_eastVtx_seq : ∀ m, QbMeasOpt fun ζ => eastVtx ζ m := qbMeasOpt_eastVtx

/-! ### `busLim`, `busLimY`, `busLimZ` -/

/-- The Busemann function `U(k) = XDP(x_k, ·) - XDP(x_0, ·)` of the half-plane map `M_{0,∞}` built from
`ζ` along the boundary vertices `x_k`, `k ∈ ℤ`, as an explicit functional (design §3.8): the eventually
constant value along the right boundary `eastVtx ζ (m + 1)`, distances in the quiver `HalfPlane ζ`. -/
def busLim (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : ℤ :=
  busAlong X ζ (eastVtx ζ) ((xk ζ k).getD 0) ((xk ζ 0).getD 0)

/-- The same along the vertices `y_k` of the leftmost path `β_0^V`, `k ∈ ℕ`. -/
def busLimY (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : ℤ :=
  busAlong X ζ (eastVtx ζ) ((yVtx ζ k).getD 0) ((yVtx ζ 0).getD 0)

/-- The same along the vertices `z_k` of the leftmost path `β_{-1}^V`, `k ∈ ℕ`. -/
def busLimZ (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : ℤ :=
  busAlong X ζ (eastVtx ζ) ((zVtx ζ k).getD 0) ((zVtx ζ 0).getD 0)

theorem measurable_busLim (X : XDPKind) (k : ℤ) : Measurable fun ζ => busLim X ζ k :=
  measurable_busAlong X (E := eastVtx) qbMeasOpt_eastVtx (measurable_xkId k) (measurable_xkId 0)

theorem measurable_busLimY (X : XDPKind) (k : ℕ) : Measurable fun ζ => busLimY X ζ k :=
  measurable_busAlong X (E := eastVtx) qbMeasOpt_eastVtx (measurable_yVtxId k)
    (measurable_yVtxId 0)

theorem measurable_busLimZ (X : XDPKind) (k : ℕ) : Measurable fun ζ => busLimZ X ζ k :=
  measurable_busAlong X (E := eastVtx) qbMeasOpt_eastVtx (measurable_zVtxId k)
    (measurable_zVtxId 0)

theorem measurable_shiftSeq (a : ℤ) : Measurable fun ξ : ℤ → Step => shiftSeq ξ a :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (a + i + 1)

/-- The measurable version of `thm_1_6`: `ξ ↦ (k ↦ busLim X (shiftSeq ξ a) k)` is measurable. -/
theorem measurable_busLim_shift (X : XDPKind) (a : ℤ) :
    Measurable fun ξ : ℤ → Step => fun k : ℤ => busLim X (shiftSeq ξ a) k :=
  measurable_pi_iff.2 fun k => (measurable_busLim X k).comp (measurable_shiftSeq a)

/-- The measurable version of `prop_1_8_exists_y`. -/
theorem measurable_busLimY_shift (X : XDPKind) (a : ℤ) :
    Measurable fun ξ : ℤ → Step => fun k : ℕ => busLimY X (shiftSeq ξ a) k :=
  measurable_pi_iff.2 fun k => (measurable_busLimY X k).comp (measurable_shiftSeq a)

/-- The measurable version of `prop_1_8_exists_z`. -/
theorem measurable_busLimZ_shift (X : XDPKind) (a : ℤ) :
    Measurable fun ξ : ℤ → Step => fun k : ℕ => busLimZ X (shiftSeq ξ a) k :=
  measurable_pi_iff.2 fun k => (measurable_busLimZ X k).comp (measurable_shiftSeq a)

/-! ### Uniqueness -/

/-- The `ℕ+`-indexed sequence of vertices of `HalfPlane ζ` given by the target ids `e`. -/
def seqOf (ζ : ℕ → Step) (e : ℕ → Option ℕ) : ℕ+ → HalfPlane ζ := fun j => hpOf ζ ((e j).getD 0)

/-- **Uniqueness (S16.4 / S17.0).**  If the target sequence of `e` is an admissible sequence for the
family `u` and `U` is a Busemann function of `u` in the quiver `HalfPlane ζ`, then `U` is the explicit
functional `busAlong`. -/
theorem busAlong_eq_of_isBusemann {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {K : Set ℤ}
    {h0 : (0 : ℤ) ∈ K} {u : ℤ → HalfPlane ζ} {U : K → ℤ}
    (hadm : Admissible K u (seqOf ζ e)) (hU : IsBusemann (V := HalfPlane ζ) X K h0 u U) (k : K) :
    U k = busAlong X ζ e (hpNat (u k)) (hpNat (u 0)) := by
  have hev := hU.2 (seqOf ζ e) hadm ⟨0, h0⟩ k
  have hU0 := hU.1
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (busAlong_eq_of_eventually (c := U k) ?_).symm
  rw [eventually_atTop]
  refine ⟨(N : ℕ), fun m hm => ?_⟩
  obtain ⟨p, q, h1, h2, h3⟩ := hN m.succPNat (by
    rw [← PNat.coe_le_coe]; simp only [Nat.succPNat_coe]; have := N.pos; omega)
  rw [qbStepAlong_eq_some_iff]
  refine ⟨p, q, h1, h2, ?_⟩
  have : U ⟨0, h0⟩ = 0 := hU0
  omega

/-- The explicit functional is a Busemann function as soon as a Busemann function exists and the
target sequence is admissible. -/
theorem isBusemann_busAlong {X : XDPKind} {ζ : ℕ → Step} {e : ℕ → Option ℕ} {K : Set ℤ}
    {h0 : (0 : ℤ) ∈ K} {u : ℤ → HalfPlane ζ} (hadm : Admissible K u (seqOf ζ e))
    (hex : ∃ U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U) :
    IsBusemann (V := HalfPlane ζ) X K h0 u
      (fun k : K => busAlong X ζ e (hpNat (u k)) (hpNat (u 0))) := by
  obtain ⟨U, hU⟩ := hex
  have : U = fun k : K => busAlong X ζ e (hpNat (u k)) (hpNat (u 0)) :=
    funext fun k => busAlong_eq_of_isBusemann hadm hU k
  rw [← this]; exact hU

/-- Uniqueness for two Busemann functions, via the explicit functional. -/
theorem busLim_eq_of_isBusemann {X : XDPKind} {ζ : ℕ → Step} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K}
    {u : ℤ → HalfPlane ζ} {U : K → ℤ} (hadm : Admissible K u (seqOf ζ (eastVtx ζ)))
    (hU : IsBusemann (V := HalfPlane ζ) X K h0 u U) (k : K) :
    U k = busAlong X ζ (eastVtx ζ) (hpNat (u k)) (hpNat (u 0)) :=
  busAlong_eq_of_isBusemann hadm hU k

/-! ### Quadrant walks: the cut vertex target -/

/-- The cut vertex ids as a target sequence: `qbCutSeq ζ j = some (qbCutId ζ j)`. -/
def qbCutSeq (ζ : ℕ → Step) : ℕ → Option ℕ := fun j => some (qbCutId ζ j)

theorem qbMeasOpt_cutSeq (j : ℕ) : QbMeasOpt fun ζ => qbCutSeq ζ j :=
  qbMeasOpt_some (measurable_qbCutId j)

theorem seqOf_cut_eq {ζ : ℕ → Step} (hg : QbGood ζ) : seqOf ζ (qbCutSeq ζ) = qbSeq ζ := by
  funext j
  simp only [seqOf, qbCutSeq, Option.getD_some, qbSeq]
  exact (qbCutVtx_eq_qbCutId hg j).symm

theorem busAlong_cut_eq_qbBus {ζ : ℕ → Step} (hg : QbGood ζ) (X : XDPKind) {a b : ℕ}
    (ha : QbCreated ζ a) (hb : QbCreated ζ b) :
    busAlong X ζ (qbCutSeq ζ) a b = qbBus ζ X (hpOf ζ a) (hpOf ζ b) := by
  obtain ⟨j₁, hj₁⟩ := qb_eventually_lt_bead hg ha
  obtain ⟨j₂, hj₂⟩ := qb_eventually_lt_bead hg hb
  refine busAlong_eq_of_eventually ?_
  filter_upwards [eventually_ge_atTop (max j₁ j₂)] with m hm
  have hxa : hpNat (hpOf ζ a) < qbBead ζ (m + 1) := hj₁ _ (by omega)
  have hxb : hpNat (hpOf ζ b) < qbBead ζ (m + 1) := hj₂ _ (by omega)
  rw [qbStepAlong_eq_some_iff]
  have hc : hpOf ζ (((qbCutSeq ζ) (m + 1)).getD 0) = qbCutVtx ζ (m + 1) :=
    (qbCutVtx_eq_qbCutId hg (m + 1)).symm
  rw [hc]
  refine ⟨qbA X (m + 1) (hpOf ζ a), qbA X (m + 1) (hpOf ζ b), qbA_spec hg X hxa, qbA_spec hg X hxb,
    ?_⟩
  rw [qbBus_eq hg X hxa hxb]; rfl

/-- **QB2 for the right boundary of a quadrant map.** Almost surely, for both XDP kinds and every
family of right boundary vertices: `qbSeq ζ` is an admissible sequence, a Busemann function exists, is
unique, and equals the explicit functional `busAlong` along the cut vertices. -/
theorem ae_busAlong_cut_east (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane ζ),
      (∀ k ∈ K, ∃ i, eastVtx ζ i = some (hpNat (u k))) →
        Admissible K u (seqOf ζ (qbCutSeq ζ)) ∧
          IsBusemann (V := HalfPlane ζ) X K h0 u
            (fun k : K => busAlong X ζ (qbCutSeq ζ) (hpNat (u k)) (hpNat (u 0))) ∧
          ∀ U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U →
            U = fun k : K => busAlong X ζ (qbCutSeq ζ) (hpNat (u k)) (hpNat (u 0)) := by
  filter_upwards [ae_qbGood W hμ, ae_qb_existsUnique_east W hμ] with ζ hg hex X K h0 u hu
  have hadm : Admissible K u (seqOf ζ (qbCutSeq ζ)) := by
    rw [seqOf_cut_eq hg]; exact qb_admissible_east hg hu
  refine ⟨hadm, isBusemann_busAlong hadm ?_, fun U hU => funext fun k =>
    busAlong_eq_of_isBusemann hadm hU k⟩
  exact ⟨_, (hex X K h0 u hu).2.choose_spec.1⟩

/-- **QB2 for the left boundary of a quadrant map.** -/
theorem ae_busAlong_cut_left (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → HalfPlane ζ),
      (∀ k ∈ K, ∃ i, leftBdyVtx ζ i = some (hpNat (u k))) →
        Admissible K u (seqOf ζ (qbCutSeq ζ)) ∧
          IsBusemann (V := HalfPlane ζ) X K h0 u
            (fun k : K => busAlong X ζ (qbCutSeq ζ) (hpNat (u k)) (hpNat (u 0))) ∧
          ∀ U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U →
            U = fun k : K => busAlong X ζ (qbCutSeq ζ) (hpNat (u k)) (hpNat (u 0)) := by
  filter_upwards [ae_qbGood W hμ, ae_qb_existsUnique_left W hμ] with ζ hg hex X K h0 u hu
  have hadm : Admissible K u (seqOf ζ (qbCutSeq ζ)) := by
    rw [seqOf_cut_eq hg]; exact qb_admissible_left hg hu
  refine ⟨hadm, isBusemann_busAlong hadm ?_, fun U hU => funext fun k =>
    busAlong_eq_of_isBusemann hadm hU k⟩
  exact ⟨_, (hex X K h0 u hu).2.choose_spec.1⟩

/-- **Measurability of the quadrant functional**: `ζ ↦ busAlong X ζ (qbCutSeq ζ) (a ζ) (b ζ)`. -/
theorem measurable_busAlong_cut (X : XDPKind) {a b : (ℕ → Step) → ℕ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun ζ => busAlong X ζ (qbCutSeq ζ) (a ζ) (b ζ) :=
  measurable_busAlong X (E := qbCutSeq) qbMeasOpt_cutSeq ha hb

end BipolarBusemann.Internal.Section4

end
