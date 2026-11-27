module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceBallClass
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Internal.Infinite.StageSel
public import BipolarBusemann.Infrastructure.Probability.BlockHoeffding

/-!
# The window event `G_{K,r}`, the window ball `B`, and Lemma DC (i), (iii) (packet LL-B2)

For `p : Fin (2K) → Step` let `m_p := stageN (extSeq p) (2K)` (edges `λ_{-K}, …, λ_K`) rooted at the tail
dart of `λ_0`, i.e. at the dart `2 * lamId (extSeq p) K`.

* `GPat K r p` (`G_{K,r}(p)`): every dart at distance `≤ r` (all edges, missing ones included) from
  the root vertex lies at a vertex off the outer cycle of `m_p`;
* `BPat K r p`: the radius-`r` ball class of `m_p`;
* `GEv K r ⊆ (ℤ → Step)`, `BFun K r`: their pull-backs along `window (2K) (-K)`; both are measurable
  (`measurableSet_GEv`, `measurable_BFun`) and depend only on the window;
* `exists_loc_embed`: the stage `m_{a,a+k}` embeds locally into `m_{a',a'+k'}` for `a' ≤ a`,
  `a + k ≤ a' + k'`;
* `ball_stage_of_interior`: the deterministic comparison;
* `dc_stage` (Lemma DC (i)) and `dc_finite` (Lemma DC (iii)).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Ball

open KState

theorem stageN_congr {ζ ζ' : ℕ → Step} :
    ∀ k : ℕ, (∀ i < k, ζ i = ζ' i) → stageN ζ k = stageN ζ' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [stageN_succ, stageN_succ, stageN_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem lamId_congr {ζ ζ' : ℕ → Step} {K k : ℕ} (hKk : K ≤ k) (h : ∀ i < k, ζ i = ζ' i) :
    lamId ζ K = lamId ζ' K := by
  unfold lamId
  rw [stageN_congr K (fun i hi => h i (by omega))]

theorem loc_comp_id {s S S' : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) (h' : Loc S S' id id) :
    Loc s S' π ψ := by
  obtain ⟨F, G, hF⟩ := h.faces
  obtain ⟨F', G', hF'⟩ := h'.faces
  refine ⟨⟨F' ++ F, G ++ G', ?_⟩, fun e he => h'.lt _ (h.lt e he), fun e he => ?_, fun e he => ?_,
    fun e he hm => h'.pres _ (h.lt e he) (h.pres e he hm)⟩
  · rw [hF', hF, map_mapFace_id]; simp [List.append_assoc]
  · exact (h'.tail _ (h.lt e he)).trans (h.tail e he)
  · exact (h'.head _ (h.lt e he)).trans (h.head e he)

theorem loc_stageN_ext (ζ : ℕ → Step) {m n : ℕ} (h : m ≤ n) :
    Loc (stageN ζ m) (stageN ζ n) id id := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨⟨[], [], by simp [map_mapFace_id]⟩, fun e he => he, fun e he => rfl, fun e he => rfl,
      fun e he hm => hm⟩
  | succ n hn ih =>
    exact loc_comp_id ih (Loc.step (good_stageN ζ n) (ζ n))

theorem good_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Good (stage ξ a k) := good_stageN _ _

theorem lamId_lt_ext (ζ : ℕ → Step) {t k : ℕ} (h : t ≤ k) : lamId ζ t < (stageN ζ k).E.length :=
  lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ h)

/-- The tail dart of `λ_t` as a dart of `stageN ζ k`. -/
def rootFin (ζ : ℕ → Step) (k t : ℕ) (h : t ≤ k) : Fin (2 * (stageN ζ k).E.length) :=
  ⟨2 * lamId ζ t, by have := lamId_lt_ext ζ h; omega⟩

/-- Interior of the radius-`r` ball: all darts of `Reach r` are at vertices off the outer cycle. -/
def GS (s : KState) (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ) : Prop :=
  ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)

/-- The radius-`r` ball class of the stage. -/
def BS (s : KState) (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ) : BallClass :=
  ballCls (kRF s hs r0) r

theorem GS_congr {s s' : KState} (hs : Good s) (hs' : Good s') {r0 : Fin (2 * s.E.length)}
    {r0' : Fin (2 * s'.E.length)} (h : s = s') (h0 : r0.1 = r0'.1) (r : ℕ) :
    GS s hs r0 r ↔ GS s' hs' r0' r := by
  subst h
  have : r0 = r0' := Fin.ext h0
  subst this
  rfl

theorem BS_congr {s s' : KState} (hs : Good s) (hs' : Good s') {r0 : Fin (2 * s.E.length)}
    {r0' : Fin (2 * s'.E.length)} (h : s = s') (h0 : r0.1 = r0'.1) (r : ℕ) :
    BS s hs r0 r = BS s' hs' r0' r := by
  subst h
  have : r0 = r0' := Fin.ext h0
  subst this
  rfl

/-- The stage `m_{a,a+k}` embeds locally into the stage `m_{a',a'+k'}` for `a' ≤ a`,
`a + k ≤ a' + k'`, sending `λ_{a+t}` to `λ_{a+t}`. -/
theorem exists_loc_embed (ξ : ℤ → Step) {a a' : ℤ} {k k' : ℕ} (h : a' ≤ a)
    (hk : a + k ≤ a' + k') :
    ∃ π ψ : ℕ → ℕ, Loc (stage ξ a k) (stage ξ a' k') π ψ ∧ InjPres (stage ξ a k) π ∧
      ∀ t ≤ k, π (lamId (shiftSeq ξ a) t) = lamId (shiftSeq ξ a') ((a - a').toNat + t) := by
  obtain ⟨π, ψ, hE, hlam, -⟩ := embed_run (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a')
    (a - a').toNat (shiftSeq_shift ξ h) k
  have hle : (a - a').toNat + k ≤ k' := by omega
  exact ⟨π, ψ, loc_comp_id hE.loc (loc_stageN_ext _ hle), injPres_run hlam, hlam⟩

/-- **The deterministic comparison.**  If the radius-`r` ball of `m_{a,a+k}` around `λ_{a+t}` has all its
vertices off the outer cycle, then the radius-`r` ball of every larger stage `m_{a',a'+k'}` around the
same edge is the same class. -/
theorem ball_stage_of_interior (ξ : ℤ → Step) {a a' : ℤ} {k k' : ℕ} (h : a' ≤ a)
    (hk : a + k ≤ a' + k') {t : ℕ} (ht : t ≤ k) {r : ℕ}
    (hG : GS (stage ξ a k) (good_stage ξ a k) (rootFin (shiftSeq ξ a) k t ht) r) (c : BallClass) :
    IsBallAtSub r (stage ξ a' k') Set.univ ∅ (2 * lamId (shiftSeq ξ a') ((a - a').toNat + t)) c ↔
      c = BS (stage ξ a k) (good_stage ξ a k) (rootFin (shiftSeq ξ a) k t ht) r := by
  obtain ⟨π, ψ, hL, hinj, hlam⟩ := exists_loc_embed ξ h hk
  have ht' : (a - a').toNat + t ≤ k' := by omega
  rw [isBallAtSub_univ_iff (good_stage ξ a' k')]
  have key : ballCls (kRF (stage ξ a' k') (good_stage ξ a' k')
      (rootFin (shiftSeq ξ a') k' ((a - a').toNat + t) ht') ) r =
      BS (stage ξ a k) (good_stage ξ a k) (rootFin (shiftSeq ξ a) k t ht) r := by
    refine ballCls_kRF_eq_of_loc (good_stage ξ a k) (good_stage ξ a' k') hL hinj _ _ ?_ r hG
    show 2 * lamId (shiftSeq ξ a') ((a - a').toNat + t) = pD π (2 * lamId (shiftSeq ξ a) t)
    rw [pD_fwd, hlam t ht]
  constructor
  · rintro ⟨hr, rfl⟩
    exact key
  · rintro rfl
    exact ⟨by have := (rootFin (shiftSeq ξ a') k' _ ht').2; exact this, key⟩

/-! ### Patterns, windows, and the events -/

/-- Extend a pattern to a step sequence (the padding is irrelevant). -/
def extSeq {w : ℕ} (p : Fin w → Step) : ℕ → Step := fun i => if h : i < w then p ⟨i, h⟩ else Step.east

open BipolarBusemann.Infrastructure.BlockHoeffding (window measurable_window)

theorem extSeq_window (ξ : ℤ → Step) (a : ℤ) (K : ℕ) :
    ∀ i < 2 * K, extSeq (window (2 * K) a ξ) i = shiftSeq ξ a i := by
  intro i hi
  simp only [extSeq, hi, dite_true, window, shiftSeq]
  congr 1
  omega

/-- `G_{K,r}(p)`. -/
def GPat (K r : ℕ) (p : Fin (2 * K) → Step) : Prop :=
  GS (stageN (extSeq p) (2 * K)) (good_stageN _ _) (rootFin (extSeq p) (2 * K) K (by omega)) r

/-- `B(p)`: the radius-`r` ball class of the window map. -/
def BPat (K r : ℕ) (p : Fin (2 * K) → Step) : BallClass :=
  BS (stageN (extSeq p) (2 * K)) (good_stageN _ _) (rootFin (extSeq p) (2 * K) K (by omega)) r

/-- The window event `G_{K,r}` on the path space. -/
def GEv (K r : ℕ) : Set (ℤ → Step) := {ξ | GPat K r (window (2 * K) (-(K : ℤ)) ξ)}

/-- The window ball. -/
def BFun (K r : ℕ) (ξ : ℤ → Step) : BallClass := BPat K r (window (2 * K) (-(K : ℤ)) ξ)

theorem stage_eq_ext (ξ : ℤ → Step) (a : ℤ) (K : ℕ) :
    stage ξ a (2 * K) = stageN (extSeq (window (2 * K) a ξ)) (2 * K) :=
  (stageN_congr _ (fun i hi => (extSeq_window ξ a K i hi).symm))

theorem lamId_ext (ξ : ℤ → Step) (a : ℤ) (K : ℕ) :
    lamId (extSeq (window (2 * K) a ξ)) K = lamId (shiftSeq ξ a) K :=
  lamId_congr (by omega) (extSeq_window ξ a K)

theorem GS_stage_iff (ξ : ℤ → Step) (a : ℤ) (K r : ℕ) :
    GS (stage ξ a (2 * K)) (good_stage ξ a _) (rootFin (shiftSeq ξ a) (2 * K) K (by omega)) r ↔
      GPat K r (window (2 * K) a ξ) :=
  GS_congr _ _ (stage_eq_ext ξ a K) (by simp [rootFin, lamId_ext]) r

theorem BS_stage_eq (ξ : ℤ → Step) (a : ℤ) (K r : ℕ) :
    BS (stage ξ a (2 * K)) (good_stage ξ a _) (rootFin (shiftSeq ξ a) (2 * K) K (by omega)) r =
      BPat K r (window (2 * K) a ξ) :=
  BS_congr _ _ (stage_eq_ext ξ a K) (by simp [rootFin, lamId_ext]) r

/-- `G_{K,r}` and `B` depend only on the window. -/
theorem GEv_congr {K r : ℕ} {ξ ξ' : ℤ → Step}
    (h : window (2 * K) (-(K : ℤ)) ξ = window (2 * K) (-(K : ℤ)) ξ') : ξ ∈ GEv K r ↔ ξ' ∈ GEv K r := by
  simp only [GEv, Set.mem_ofPred_eq, h]

theorem BFun_congr {K r : ℕ} {ξ ξ' : ℤ → Step}
    (h : window (2 * K) (-(K : ℤ)) ξ = window (2 * K) (-(K : ℤ)) ξ') : BFun K r ξ = BFun K r ξ' := by
  simp only [BFun, h]

theorem measurableSet_GEv (K r : ℕ) : MeasurableSet (GEv K r) := by
  have : GEv K r = window (2 * K) (-(K : ℤ)) ⁻¹' {p | GPat K r p} := rfl
  rw [this]
  exact measurable_window _ _ (Set.to_countable _).measurableSet

theorem measurable_BFun (K r : ℕ) : Measurable (BFun K r) := by
  have : BFun K r = BPat K r ∘ window (2 * K) (-(K : ℤ)) := rfl
  rw [this]
  exact (measurable_of_countable (BPat K r)).comp (measurable_window _ _)

/-- **Lemma DC (i).**  On `G_{K,r}`, every stage `m_{a,a+k}` with `a ≤ -K` and `a + k ≥ K` has radius-`r`
ball (around `λ_0`) equal to `B(ξ|window)`. -/
theorem dc_stage (ξ : ℤ → Step) {K r : ℕ} (hG : ξ ∈ GEv K r) {a : ℤ} {k : ℕ}
    (ha : a ≤ -(K : ℤ)) (hk : (K : ℤ) ≤ a + k) (c : BallClass) :
    IsBallAtSub r (stage ξ a k) Set.univ ∅ (2 * lamId (shiftSeq ξ a) (0 - a).toNat) c ↔
      c = BFun K r ξ := by
  have hG' : GS (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)
      (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)) r := (GS_stage_iff ξ _ K r).2 hG
  have := ball_stage_of_interior ξ (a := -(K : ℤ)) (a' := a) (k := 2 * K) (k' := k) ha
    (by omega) (t := K) (by omega) hG' c
  have e : ((-(K : ℤ)) - a).toNat + K = (0 - a).toNat := by omega
  rw [e] at this
  rw [this, BS_stage_eq]
  rfl

/-- **Lemma DC (iii).**  The finite version: `K ≤ j`, `j + K + 1 ≤ n`, and `G_{K,r}` for the window of `ζ`
around `j`: the radius-`r` ball of the cone map `M_n = stage ζ 0 (n-1)` around `λ_j` is `B(window)`. -/
theorem dc_finite (ζ : ℤ → Step) {n j K r : ℕ} (hKj : K ≤ j) (hjn : j + K + 1 ≤ n)
    (hG : GPat K r (window (2 * K) ((j : ℤ) - K) ζ)) (c : BallClass) :
    IsBallAtSub r (stage ζ 0 (n - 1)) Set.univ ∅ (2 * lamId (shiftSeq ζ 0) j) c ↔
      c = BPat K r (window (2 * K) ((j : ℤ) - K) ζ) := by
  have hG' : GS (stage ζ ((j : ℤ) - K) (2 * K)) (good_stage ζ _ _)
      (rootFin (shiftSeq ζ ((j : ℤ) - K)) (2 * K) K (by omega)) r := (GS_stage_iff ζ _ K r).2 hG
  have := ball_stage_of_interior ζ (a := (j : ℤ) - K) (a' := 0) (k := 2 * K) (k' := n - 1)
    (by omega) (by omega) (t := K) (by omega) hG' c
  have e : (((j : ℤ) - K) - 0).toNat + K = j := by omega
  rw [e] at this
  rw [this, BS_stage_eq]

end Internal.LocalLimit.Ball

end BipolarBusemann

end
