module

public import Mathlib
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic
public import BipolarBusemann.Internal.Section4.SliceMeasGeod

/-!
# C3b-factor: König's lemma for infinite geodesics

`GeodPre X ζ x n p`: the first `n` edges of `p` form a geodesic path from `x` (the clauses of
`IsInfGeodesic` restricted to the indices below `n`).  If every vertex of `M_{0,∞}` has finitely many
outgoing edges (`LocFinOut ζ`), a prefix that extends to a geodesic path of every length extends to an
infinite geodesic (`exists_isInfGeodesic_of_extendible`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- Every vertex of the half-plane map built from `ζ` has finitely many outgoing edges. -/
def LocFinOut (ζ : ℕ → Step) : Prop := ∀ v : ℕ, {e : ℕ | edgeEnd ζ e false = some v}.Finite

/-- The first `n` edges of `p` form a geodesic path from `x`. -/
def GeodPre (X : XDPKind) (ζ : ℕ → Step) (x n : ℕ) (p : ℕ → ℕ) : Prop :=
  (0 < n → edgeEnd ζ (p 0) false = some x) ∧ (∀ i, i < n → IsActiveEdge ζ (p i)) ∧
  (∀ i, i + 1 < n → edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) ∧
  ∀ a b : ℕ, a ≤ b → b < n → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
    XDPKind.dist (V := HalfPlane ζ) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)

variable {X : XDPKind} {ζ : ℕ → Step} {x : ℕ}

theorem geodPre_congr {n : ℕ} {p q : ℕ → ℕ} (h : ∀ i, i < n → p i = q i) :
    GeodPre X ζ x n p ↔ GeodPre X ζ x n q := by
  have key : ∀ {p q : ℕ → ℕ}, (∀ i, i < n → p i = q i) → GeodPre X ζ x n p → GeodPre X ζ x n q := by
    intro p q h ⟨h0, h1, h2, h3⟩
    refine ⟨fun hn => by rw [← h 0 hn]; exact h0 hn, fun i hi => by rw [← h i hi]; exact h1 i hi,
      fun i hi => ?_, fun a b hab hb => ?_⟩
    · rw [← h i (by omega), ← h (i + 1) hi]; exact h2 i hi
    · rw [← h a (by omega), ← h b hb]; exact h3 a b hab hb
  exact ⟨key h, key fun i hi => (h i hi).symm⟩

theorem geodPre_mono {m n : ℕ} {p : ℕ → ℕ} (hmn : m ≤ n) (h : GeodPre X ζ x n p) :
    GeodPre X ζ x m p := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨fun hm => h0 (by omega), fun i hi => h1 i (by omega), fun i hi => h2 i (by omega),
    fun a b hab hb => h3 a b hab (by omega)⟩

theorem isInfGeodesic_iff_geodPre {p : ℕ → ℕ} :
    IsInfGeodesic X ζ x p ↔ ∀ n, GeodPre X ζ x n p := by
  constructor
  · rintro ⟨h0, h1, h2⟩ n
    exact ⟨fun _ => h0, fun i _ => (h1 i).1, fun i _ => (h1 i).2, fun a b hab _ => h2 a b hab⟩
  · intro h
    refine ⟨(h 1).1 (by omega), fun i => ⟨(h (i + 1)).2.1 i (by omega), (h (i + 2)).2.2.1 i (by omega)⟩,
      fun a b hab => (h (b + 1)).2.2.2 a b hab (by omega)⟩

/-- Extendibility of a prefix of length `n` to geodesic paths of every length. -/
def GeodExt (X : XDPKind) (ζ : ℕ → Step) (x n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ N, n ≤ N → ∃ q, GeodPre X ζ x N q ∧ ∀ i, i < n → q i = p i

theorem geodExt_step (hLF : LocFinOut ζ) {n : ℕ} {p : ℕ → ℕ} (h : GeodExt X ζ x n p) :
    ∃ e, GeodExt X ζ x (n + 1) (Function.update p n e) := by
  choose q hq using h
  let q' : ℕ → ℕ → ℕ := fun j => q (n + 1 + j) (by omega)
  have hq' : ∀ j, GeodPre X ζ x (n + 1 + j) (q' j) ∧ ∀ i, i < n → q' j i = p i := fun j => hq _ _
  -- the common start vertex of the next edge
  have htail : ∀ j, edgeEnd ζ (q' j n) false =
      (if n = 0 then some x else edgeEnd ζ (p (n - 1)) true) := by
    intro j
    by_cases hn : n = 0
    · subst hn
      simpa using (hq' j).1.1 (by omega)
    · simp only [hn, ↓reduceIte]
      have := (hq' j).1.2.2.1 (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      rw [← this, (hq' j).2 (n - 1) (by omega)]
  obtain ⟨w, hw⟩ : ∃ w : ℕ, ∀ j, edgeEnd ζ (q' j n) false = some w := by
    obtain ⟨u0, -, hu0, -⟩ := (hq' 0).1.2.2.2 n n le_rfl (by omega)
    exact ⟨u0, fun j => (htail j).trans ((htail 0).symm.trans hu0)⟩
  let f : ℕ → {e : ℕ | edgeEnd ζ e false = some w} := fun j => ⟨q' j n, hw j⟩
  have : Finite {e : ℕ | edgeEnd ζ e false = some w} := (hLF w).to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hyinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
  refine ⟨y.1, fun N hN => ?_⟩
  obtain ⟨j, hj, hjN⟩ := hyinf.exists_gt N
  have hjy : q' j n = y.1 := congrArg Subtype.val (Set.mem_singleton_iff.1 hj)
  refine ⟨q' j, geodPre_mono (by omega) (hq' j).1, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [Function.update_of_ne (by omega), (hq' j).2 i hi]
  · subst hi; rw [Function.update_self, hjy]

/-- **König's lemma for geodesic paths.** -/
theorem exists_isInfGeodesic_of_extendible (hLF : LocFinOut ζ) {n : ℕ} {p : ℕ → ℕ}
    (h : GeodExt X ζ x n p) : ∃ P, IsInfGeodesic X ζ x P ∧ ∀ i, i < n → P i = p i := by
  have hstep : ∀ (m : ℕ) (r : {r : ℕ → ℕ // GeodExt X ζ x (n + m) r}),
      ∃ r' : {r : ℕ → ℕ // GeodExt X ζ x (n + (m + 1)) r}, r'.1 = Function.update r.1 (n + m)
        (geodExt_step hLF r.2).choose := by
    intro m r
    exact ⟨⟨Function.update r.1 (n + m) (geodExt_step hLF r.2).choose,
      (geodExt_step hLF r.2).choose_spec⟩, rfl⟩
  choose nxt hnxt using hstep
  let s : (m : ℕ) → {r : ℕ → ℕ // GeodExt X ζ x (n + m) r} := fun m =>
    Nat.rec ⟨p, h⟩ (fun m r => nxt m r) m
  have hs0 : s 0 = ⟨p, h⟩ := rfl
  have hss : ∀ m, s (m + 1) = nxt m (s m) := fun m => rfl
  have hstab : ∀ m j, j < n + m → ∀ k, (s (m + k)).1 j = (s m).1 j := by
    intro m j hj k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : (s (m + (k + 1))).1 j = (nxt (m + k) (s (m + k))).1 j := rfl
      rw [e, hnxt, Function.update_of_ne (by omega), ih]
  refine ⟨fun i => (s (i + 1)).1 i, ?_, ?_⟩
  · rw [isInfGeodesic_iff_geodPre]
    intro N
    have hP : ∀ i, i < N → (s (i + 1)).1 i = (s N).1 i := by
      intro i hi
      have := hstab (i + 1) i (by omega) (N - (i + 1))
      rw [show i + 1 + (N - (i + 1)) = N by omega] at this
      exact this.symm
    obtain ⟨q, hq, hqa⟩ := (s N).2 (n + N) le_rfl
    have h1 : GeodPre X ζ x (n + N) (s N).1 := (geodPre_congr (fun i hi => hqa i hi)).1 hq
    exact (geodPre_congr (n := N) (fun i hi => hP i hi)).2 (geodPre_mono (by omega) h1)
  · intro i hi
    have := hstab 0 i (by omega) (i + 1)
    rw [zero_add] at this
    show (s (i + 1)).1 i = p i
    rw [this]; rfl

/-! ### Measurability of the extendibility events -/

section MeasPart

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℕ → Step}

theorem measurableSet_imp_const (A : Prop) {s : Set Ω} (hs : MeasurableSet s) :
    MeasurableSet {ω | A → ω ∈ s} := by
  by_cases hA : A
  · simpa [hA] using hs
  · simp [hA]

theorem measurableSet_geodPre_gen (hw : Measurable w) (X : XDPKind) (x n : ℕ) {p : Ω → ℕ → ℕ}
    (hp : Measurable p) : MeasurableSet {ω | GeodPre X (w ω) x n (p ω)} := by
  have hpi : ∀ i, Measurable fun ω => p ω i := fun i => (measurable_pi_apply i).comp hp
  have h1 : MeasurableSet {ω | 0 < n → edgeEnd (w ω) (p ω 0) false = some x} :=
    measurableSet_imp_const (0 < n) (measurableSet_edgeEnd_comp hw (hpi 0) false x)
  have h2 : MeasurableSet {ω | ∀ i, i < n → IsActiveEdge (w ω) (p ω i)} := by
    have : {ω | ∀ i, i < n → IsActiveEdge (w ω) (p ω i)} =
        ⋂ i : ℕ, {ω | i < n → ω ∈ {ω | IsActiveEdge (w ω) (p ω i)}} := by ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_imp_const _ ?_
    have : {ω | IsActiveEdge (w ω) (p ω i)} = ⋃ e : ℕ, {ω | p ω i = e} ∩ w ⁻¹' {ζ | IsActiveEdge ζ e} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun e => ((hpi i) (measurableSet_singleton e)).inter
      (hw (measurableSet_isActiveEdge e))
  have h3 : MeasurableSet {ω | ∀ i, i + 1 < n →
      edgeEnd (w ω) (p ω i) true = edgeEnd (w ω) (p ω (i + 1)) false} := by
    have : {ω | ∀ i, i + 1 < n → edgeEnd (w ω) (p ω i) true = edgeEnd (w ω) (p ω (i + 1)) false} =
        ⋂ i : ℕ, {ω | i + 1 < n → ω ∈ {ω | edgeEnd (w ω) (p ω i) true =
          edgeEnd (w ω) (p ω (i + 1)) false}} := by ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_imp_const _ ?_
    have : {ω | edgeEnd (w ω) (p ω i) true = edgeEnd (w ω) (p ω (i + 1)) false} =
        ⋃ e : ℕ, ⋃ e' : ℕ, {ω | p ω i = e} ∩ {ω | p ω (i + 1) = e'} ∩
          w ⁻¹' {ζ | edgeEnd ζ e true = edgeEnd ζ e' false} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun e' =>
      (((hpi i) (measurableSet_singleton e)).inter ((hpi (i + 1)) (measurableSet_singleton e'))).inter
        (hw (measurableSet_optEq_qb (qbMeasOpt_edgeEnd e true) (qbMeasOpt_edgeEnd e' false)))
  have h4 : MeasurableSet {ω | ∀ a b : ℕ, a ≤ b → b < n → ∃ u v : ℕ, edgeEnd (w ω) (p ω a) false = some u ∧
      edgeEnd (w ω) (p ω b) true = some v ∧
      XDPKind.dist (V := HalfPlane (w ω)) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    have : {ω | ∀ a b : ℕ, a ≤ b → b < n → ∃ u v : ℕ, edgeEnd (w ω) (p ω a) false = some u ∧
        edgeEnd (w ω) (p ω b) true = some v ∧
        XDPKind.dist (V := HalfPlane (w ω)) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} =
        ⋂ a : ℕ, ⋂ b : ℕ, {ω | a ≤ b ∧ b < n → ω ∈ {ω | ∃ u v : ℕ, edgeEnd (w ω) (p ω a) false = some u ∧
          edgeEnd (w ω) (p ω b) true = some v ∧
          XDPKind.dist (V := HalfPlane (w ω)) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)}} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h a b hab; exact h a b hab.1 hab.2
      · intro h a b hab hb; exact h a b ⟨hab, hb⟩
    rw [this]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_imp_const _ ?_
    have : {ω | ∃ u v' : ℕ, edgeEnd (w ω) (p ω a) false = some u ∧ edgeEnd (w ω) (p ω b) true = some v' ∧
        XDPKind.dist (V := HalfPlane (w ω)) X u v' = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} =
        ⋃ u : ℕ, ⋃ v' : ℕ, {ω | edgeEnd (w ω) (p ω a) false = some u} ∩
          {ω | edgeEnd (w ω) (p ω b) true = some v'} ∩
          w ⁻¹' {ζ : ℕ → Step | XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ u) (hpOf ζ v') =
            (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, v', h1, h2, h3⟩; exact ⟨u, v', ⟨h1, h2⟩, h3⟩
      · rintro ⟨u, v', ⟨h1, h2⟩, h3⟩; exact ⟨u, v', h1, h2, h3⟩
    rw [this]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v' =>
      ((measurableSet_edgeEnd_comp hw (hpi a) false u).inter
        (measurableSet_edgeEnd_comp hw (hpi b) true v')).inter (hw (measurableSet_dist_eq X u v' _))
  exact h1.inter (h2.inter (h3.inter h4))

end MeasPart

end BipolarBusemann.Internal.Section4
