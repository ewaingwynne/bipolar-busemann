module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QBusFin
public import BipolarBusemann.Frozen.Infinite.llEntry
public import BipolarBusemann.Frozen.Infinite.lrEntry
public import BipolarBusemann.Frozen.Infinite.ulEntry
public import BipolarBusemann.Frozen.Infinite.leftOutHalf
public import BipolarBusemann.Frozen.Infinite.HasOut
public import BipolarBusemann.Frozen.Infinite.IsActiveEdge
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# QB2: measurability of the distances in the quiver `HalfPlane ζ` (packet QB2)

For a quadrant (or half-plane) walk `ζ : ℕ → Step` the vertex set of `HalfPlane ζ` is `ℕ`; only the
quiver depends on `ζ`.  Every distance statement names the carrier `V := HalfPlane ζ` (ERRATA R6, F7).

* `QbMeasOpt g`: an `Option α`-valued function of the walk with measurable level sets `{g = some c}`.
  Closed under `bind` (`QbMeasOpt.bind`) and under eventual limits of stage readings
  (`qbMeasOpt_evLim`, the EC pattern of `Meas.measurableSet_eventually`).
* `qbMeasOpt_edgeEnd`: the edge endpoints `edgeEnd ζ e σ`; `measurableSet_qbAdj`: adjacency in
  `HalfPlane ζ` is a measurable event, for each pair of vertices.
* `measurableSet_qbWalk`: "there is a directed path of length `n`" is measurable.
* `measurableSet_fin_eq`: `ζ ↦ XDPKind.fin? (V := HalfPlane ζ) X a b` has measurable level sets, for
  both XDP kinds.  The proof needs no a.s. input: both `LDP = n` and `SDP = n` are determined by the
  countably many events "there is a path of length `m`".
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-! ### Option-valued measurable functions of the walk -/

/-- An `Option`-valued function of the walk all of whose level sets `{g = some c}` are measurable. -/
def QbMeasOpt {α : Type*} (g : (ℕ → Step) → Option α) : Prop :=
  ∀ c : α, MeasurableSet {ζ | g ζ = some c}

theorem QbMeasOpt.none_set {α : Type*} [Countable α] {g : (ℕ → Step) → Option α}
    (h : QbMeasOpt g) : MeasurableSet {ζ | g ζ = none} := by
  have : {ζ | g ζ = none} = (⋃ c : α, {ζ | g ζ = some c})ᶜ := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h c hc; rw [h] at hc; exact absurd hc (by simp)
    · intro h
      cases hg : g ζ with
      | none => rfl
      | some c => exact absurd hg (h c)
  rw [this]
  exact (MeasurableSet.iUnion fun c => h c).compl

theorem QbMeasOpt.bind {α β : Type*} [Countable α] {g : (ℕ → Step) → Option α}
    {h : α → (ℕ → Step) → Option β} (hg : QbMeasOpt g) (hh : ∀ u, QbMeasOpt (h u)) :
    QbMeasOpt fun ζ => (g ζ).bind fun u => h u ζ := by
  intro c
  have : {ζ | (g ζ).bind (fun u => h u ζ) = some c} =
      ⋃ u : α, {ζ | g ζ = some u} ∩ {ζ | h u ζ = some c} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    cases hg' : g ζ with
    | none => simp
    | some u =>
      simp only [Option.bind_some, Option.some.injEq]
      constructor
      · intro hc; exact ⟨u, rfl, hc⟩
      · rintro ⟨u', hu', hc⟩; subst hu'; exact hc
  rw [this]
  exact MeasurableSet.iUnion fun u => (hg u).inter (hh u c)

/-- A measurable `ℕ`-valued function of the walk, as an `Option`. -/
theorem qbMeasOpt_some {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : (ℕ → Step) → α} (hf : Measurable f) : QbMeasOpt fun ζ => some (f ζ) := by
  intro c
  have : {ζ | some (f ζ) = some c} = f ⁻¹' {c} := by ext ζ; simp
  rw [this]; exact hf (measurableSet_singleton c)

theorem qbMeasOpt_const {α : Type*} (o : Option α) : QbMeasOpt fun _ => o := fun _ =>
  MeasurableSet.const _

/-- A stage reading `F (stageN ζ k)` is measurable (the stage depends on finitely many steps). -/
theorem qbMeasOpt_stage {α : Type*} (F : KState → Option α) (k : ℕ) :
    QbMeasOpt fun ζ => F (stageN ζ k) := fun c =>
  Meas.measurableSet_stage_dep (fun s _ => F s = some c) (fun _ => MeasurableSet.const _) k

theorem evLim_eq_some_iff {α : Type*} {f : ℕ → Option α} {c : α} :
    evLim f = some c ↔ ∀ᶠ k in atTop, f k = some c := by
  unfold evLim
  by_cases hex : ∃ c, ∀ᶠ k in atTop, f k = some c
  · rw [dif_pos hex]
    constructor
    · intro h; rw [← Option.some.inj h]; exact hex.choose_spec
    · intro h
      congr 1
      obtain ⟨k, h1, h2⟩ := (hex.choose_spec.and h).exists
      exact Option.some.inj (h1.symm.trans h2)
  · rw [dif_neg hex]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd ⟨c, h⟩ hex

/-- The eventual value `evLim` of stage readings is measurable. -/
theorem qbMeasOpt_evLim {α : Type*} (F : ℕ → KState → Option α) :
    QbMeasOpt fun ζ => evLim fun k => F k (stageN ζ k) := by
  intro c
  have : {ζ | (evLim fun k => F k (stageN ζ k)) = some c} =
      {ζ | ∀ᶠ k in atTop, ζ ∈ {ζ | F k (stageN ζ k) = some c}} := by
    ext ζ; exact evLim_eq_some_iff
  rw [this]
  exact Meas.measurableSet_eventually fun k =>
    Meas.measurableSet_stage_dep (fun s _ => F k s = some c) (fun _ => MeasurableSet.const _) k

/-! ### Edge endpoints, boundary entries -/

theorem qbMeasOpt_edgeEnd (e : ℕ) (σ : Bool) : QbMeasOpt fun ζ => edgeEnd ζ e σ :=
  qbMeasOpt_evLim fun _ s => s.E[e]?.map fun (r : ERec) => if σ then r.head else r.tail

theorem qbMeasOpt_lrEntry (m : ℕ) : QbMeasOpt fun ζ => lrEntry ζ m :=
  qbMeasOpt_evLim fun _ s => s.LR[m]?

theorem qbMeasOpt_ulEntry (m : ℕ) : QbMeasOpt fun ζ => ulEntry ζ m :=
  qbMeasOpt_evLim fun _ s => s.UL[m]?

theorem qbMeasOpt_llEntry (m : ℕ) : QbMeasOpt fun ζ => llEntry ζ m :=
  qbMeasOpt_evLim fun _ s => s.LL.reverse[m]?

theorem qbMeasOpt_leftOutHalf (v : ℕ) : QbMeasOpt fun ζ => leftOutHalf ζ v :=
  qbMeasOpt_evLim fun _ s => s.leftOut v

theorem measurable_endId (k : ℕ) (σ : Bool) : Measurable fun ζ => endId ζ k σ := by
  refine measurable_to_countable' fun n => ?_
  have := Meas.measurableSet_stage_dep
    (fun s _ => (if σ then (s.edge s.active).head else (s.edge s.active).tail) = n)
    (fun _ => MeasurableSet.const _) k
  exact this

theorem measurableSet_isActiveEdge (e : ℕ) : MeasurableSet {ζ | IsActiveEdge ζ e} := by
  have : {ζ | IsActiveEdge ζ e} = ⋃ k : ℕ, {ζ | (stageN ζ k).active = e} := by
    ext ζ; simp [IsActiveEdge, lamId]
  rw [this]
  exact MeasurableSet.iUnion fun k =>
    Meas.measurableSet_stage_dep (fun s _ => s.active = e) (fun _ => MeasurableSet.const _) k

theorem measurableSet_hasOut (v : ℕ) : MeasurableSet {ζ | HasOut ζ v} := by
  have : {ζ | HasOut ζ v} = ⋃ k : ℕ, {ζ | endId ζ k false = v} := by
    ext ζ; simp [HasOut]
  rw [this]
  exact MeasurableSet.iUnion fun k => measurable_endId k false (measurableSet_singleton v)

/-! ### Adjacency and paths in `HalfPlane ζ` -/

/-- `v → w` is an edge of the quiver `HalfPlane ζ`. -/
def QbAdj (ζ : ℕ → Step) (v w : ℕ) : Prop :=
  ∃ e, IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w

theorem measurableSet_qbAdj (v w : ℕ) : MeasurableSet {ζ | QbAdj ζ v w} := by
  have : {ζ | QbAdj ζ v w} = ⋃ e : ℕ, {ζ | IsActiveEdge ζ e} ∩ ({ζ | edgeEnd ζ e false = some v} ∩
      {ζ | edgeEnd ζ e true = some w}) := by
    ext ζ; simp [QbAdj]
  rw [this]
  exact MeasurableSet.iUnion fun e => (measurableSet_isActiveEdge e).inter
    ((qbMeasOpt_edgeEnd e false v).inter (qbMeasOpt_edgeEnd e true w))

/-- There is a directed walk of length `n` from `a` to `b` along `QbAdj`. -/
def QbWalk (ζ : ℕ → Step) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, QbWalk ζ n a c ∧ QbAdj ζ c b

theorem measurableSet_qbWalk (n a b : ℕ) : MeasurableSet {ζ | QbWalk ζ n a b} := by
  induction n generalizing b with
  | zero => exact MeasurableSet.const _
  | succ n ih =>
    have : {ζ | QbWalk ζ (n + 1) a b} = ⋃ c : ℕ, {ζ | QbWalk ζ n a c} ∩ {ζ | QbAdj ζ c b} := by
      ext ζ; simp [QbWalk]
    rw [this]
    exact MeasurableSet.iUnion fun c => (ih c).inter (measurableSet_qbAdj c b)

/-- A directed path of length `n` in `HalfPlane ζ` exists iff there is a `QbAdj`-walk of length `n`. -/
theorem qb_path_exists_iff (ζ : ℕ → Step) (n : ℕ) (a b : HalfPlane ζ) :
    (∃ p : Quiver.Path (V := HalfPlane ζ) a b, p.length = n) ↔ QbWalk ζ n (hpNat a) (hpNat b) := by
  induction n generalizing b with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩; exact p.eq_of_length_zero hp
    · intro h
      have h' : a = b := h
      subst h'
      exact ⟨Quiver.Path.nil, rfl⟩
  | succ n ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | @cons c _ q e =>
        refine ⟨hpNat c, (ih c).1 ⟨q, by simpa using hp⟩, ?_⟩
        exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
    · rintro ⟨c, hc, e, he1, he2, he3⟩
      obtain ⟨q, hq⟩ := (ih (hpOf ζ c)).2 hc
      exact ⟨q.cons ⟨e, he1, he2, he3⟩, by simp [hq]⟩

/-! ### Distances -/

theorem ldp_eq_nat_iff {V : Type*} [Quiver V] (a b : V) (n : ℕ) :
    DirectedDistances.ldp a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ↔
      (∃ p : Quiver.Path a b, p.length = n) ∧ ∀ p : Quiver.Path a b, p.length ≤ n := by
  constructor
  · intro h
    have hb : ∀ p : Quiver.Path a b, p.length ≤ n := fun p => by
      have := DirectedDistances.length_le_ldp p
      rw [h] at this
      exact_mod_cast this
    have hr : Quiver.Reachable a b := by
      by_contra hn
      have := DirectedDistances.ldp_eq_bot_iff_not_reachable.2 hn
      rw [h] at this
      exact absurd this (by simp)
    obtain ⟨p, hp, hmax⟩ := DirectedDistances.exists_ldp_max_of_bounded hr ⟨n, hb⟩
    refine ⟨⟨p, ?_⟩, hb⟩
    rw [h] at hp
    exact_mod_cast hp.symm
  · rintro ⟨⟨p, hp⟩, hb⟩
    apply le_antisymm
    · unfold DirectedDistances.ldp
      refine iSup_le fun q => ?_
      exact_mod_cast hb q
    · have := DirectedDistances.length_le_ldp p
      rw [hp] at this
      exact this

theorem sdp_eq_nat_iff {V : Type*} [Quiver V] (a b : V) (n : ℕ) :
    (((DirectedDistances.sdp a b : ℕ∞)) : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ↔
      (∃ p : Quiver.Path a b, p.length = n) ∧ ∀ p : Quiver.Path a b, n ≤ p.length := by
  rw [WithBot.coe_inj]
  constructor
  · intro h
    have hr : Quiver.Reachable a b := by
      by_contra hn
      have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hn
      rw [h] at this
      exact absurd this (by simp)
    obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hr
    refine ⟨⟨p, ?_⟩, fun q => ?_⟩
    · rw [h] at hp; exact_mod_cast hp
    · have := DirectedDistances.sdp_le_length q
      rw [h] at this; exact_mod_cast this
  · rintro ⟨⟨p, hp⟩, hb⟩
    apply le_antisymm
    · have := DirectedDistances.sdp_le_length p
      rw [hp] at this; exact this
    · unfold DirectedDistances.sdp
      refine le_iInf fun q => ?_
      exact_mod_cast hb q

/-- The event `XDP(a, b) = n` in the quiver `HalfPlane ζ` is measurable in `ζ`. -/
theorem measurableSet_dist_eq (X : XDPKind) (a b n : ℕ) :
    MeasurableSet {ζ : ℕ → Step | XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ b) =
      (((n : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  cases X with
  | ldp =>
    have : {ζ : ℕ → Step | XDPKind.dist (V := HalfPlane ζ) .ldp (hpOf ζ a) (hpOf ζ b) =
        (((n : ℕ) : ℕ∞) : WithBot ℕ∞)} =
        {ζ | QbWalk ζ n a b} ∩ ⋂ m : ℕ, ⋂ (_ : n < m), {ζ | QbWalk ζ m a b}ᶜ := by
      ext ζ
      simp only [XDPKind.dist, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      rw [ldp_eq_nat_iff]
      constructor
      · rintro ⟨⟨p, hp⟩, hb⟩
        refine ⟨(qb_path_exists_iff ζ n _ _).1 ⟨p, hp⟩, fun m hm hw => ?_⟩
        obtain ⟨q, hq⟩ := (qb_path_exists_iff ζ m (hpOf ζ a) (hpOf ζ b)).2 hw
        have := hb q; omega
      · rintro ⟨hw, hb⟩
        refine ⟨(qb_path_exists_iff ζ n (hpOf ζ a) (hpOf ζ b)).2 hw, fun q => ?_⟩
        by_contra hlt
        exact hb q.length (by omega) ((qb_path_exists_iff ζ _ _ _).1 ⟨q, rfl⟩)
    rw [this]
    exact (measurableSet_qbWalk n a b).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter
      fun _ => (measurableSet_qbWalk m a b).compl)
  | sdp =>
    have : {ζ : ℕ → Step | XDPKind.dist (V := HalfPlane ζ) .sdp (hpOf ζ a) (hpOf ζ b) =
        (((n : ℕ) : ℕ∞) : WithBot ℕ∞)} =
        {ζ | QbWalk ζ n a b} ∩ ⋂ m : ℕ, ⋂ (_ : m < n), {ζ | QbWalk ζ m a b}ᶜ := by
      ext ζ
      simp only [XDPKind.dist, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      rw [sdp_eq_nat_iff]
      constructor
      · rintro ⟨⟨p, hp⟩, hb⟩
        refine ⟨(qb_path_exists_iff ζ n _ _).1 ⟨p, hp⟩, fun m hm hw => ?_⟩
        obtain ⟨q, hq⟩ := (qb_path_exists_iff ζ m (hpOf ζ a) (hpOf ζ b)).2 hw
        have := hb q; omega
      · rintro ⟨hw, hb⟩
        refine ⟨(qb_path_exists_iff ζ n (hpOf ζ a) (hpOf ζ b)).2 hw, fun q => ?_⟩
        by_contra hlt
        exact hb q.length (by omega) ((qb_path_exists_iff ζ _ _ _).1 ⟨q, rfl⟩)
    rw [this]
    exact (measurableSet_qbWalk n a b).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter
      fun _ => (measurableSet_qbWalk m a b).compl)

/-- `ζ ↦ XDP.fin? (V := HalfPlane ζ) X a b` has measurable level sets `{= some n}`. -/
theorem measurableSet_fin_eq (X : XDPKind) (a b n : ℕ) :
    MeasurableSet {ζ : ℕ → Step | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ b) =
      some n} := by
  have : {ζ : ℕ → Step | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ b) = some n} =
      {ζ | XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ b) =
        (((n : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    ext ζ; exact qb_fin_eq_some_iff X
  rw [this]; exact measurableSet_dist_eq X a b n

theorem qbMeasOpt_fin (X : XDPKind) (a b : ℕ) :
    QbMeasOpt fun ζ => XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (hpOf ζ b) :=
  measurableSet_fin_eq X a b

/-- The vertices may depend measurably on the walk. -/
theorem qbMeasOpt_fin_comp (X : XDPKind) {a b : (ℕ → Step) → ℕ} (ha : Measurable a)
    (hb : Measurable b) :
    QbMeasOpt fun ζ => XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ (a ζ)) (hpOf ζ (b ζ)) := by
  intro n
  have : {ζ : ℕ → Step | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ (a ζ)) (hpOf ζ (b ζ)) =
      some n} = ⋃ u : ℕ, ⋃ v : ℕ, (a ⁻¹' {u} ∩ b ⁻¹' {v}) ∩
        {ζ : ℕ → Step | XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ u) (hpOf ζ v) = some n} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨a ζ, b ζ, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨u, v, ⟨rfl, rfl⟩, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    ((ha (measurableSet_singleton u)).inter (hb (measurableSet_singleton v))).inter
      (measurableSet_fin_eq X u v n)

end BipolarBusemann.Internal.Section4

end
