module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Internal.Section4.QBusCut

/-!
# QB1: finiteness of the distances and existence of Busemann functions (packet QB1)

In the quiver `HalfPlane ζ` of a quadrant map with infinitely many cut times (`QbGood ζ`):

* `qb_dist_finite`, `qb_fin_some`: for created vertices `x, y` with `x ⟶* y`, `XDP(x, y)` is a finite
  natural number (every directed path between vertices of a bead has length `< qbBead`);
* `qb_fin_add`: additivity through a cut vertex in terms of `XDPKind.fin?`;
* `qbBus`: the explicit candidate `U(k) = XDP(u_k, c) - XDP(u_0, c)` for a cut vertex `c` beyond both;
* `qb_isBusemann`: `qbBus` is a Busemann function (`IsBusemann`) of any family of created vertices,
  and `qb_exists_admissible_isBusemann` packages this with the existence of an admissible sequence, so
  that `IsBusemann` is not vacuous (ERRATA F2);
* `qb_isBusemann_unique`: given one admissible sequence, the Busemann function is unique.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step}

/-! ### Paths in the quadrant map -/

theorem qb_vertices_nodup {a b : HalfPlane ζ} (r : Quiver.Path a b) : r.vertices.Nodup := by
  induction r with
  | nil => simp
  | @cons b' c p e ih =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    have hy' : y = c := by simpa using hy
    subst hy'
    rintro rfl
    obtain ⟨q, s, -⟩ := p.exists_eq_comp_of_mem_vertices hx
    have := path_length_zero_of_closed (s.cons e)
    simp at this

theorem qb_vertices_created {a b : HalfPlane ζ} (ha : QbCreated ζ (hpNat a)) (r : Quiver.Path a b) :
    ∀ v ∈ r.vertices, QbCreated ζ (hpNat v) := by
  induction r with
  | nil => simpa using ha
  | cons p e ih =>
    intro v hv
    rw [Quiver.Path.mem_vertices_cons] at hv
    rcases hv with hv | rfl
    · exact ih v hv
    · exact (qbCreated_of_hom e).2

theorem qbCreated_of_path {a b : HalfPlane ζ} (ha : QbCreated ζ (hpNat a)) (r : Quiver.Path a b) :
    QbCreated ζ (hpNat b) :=
  qb_vertices_created ha r b (by simpa using Quiver.Path.end_mem_vertices r)

/-- Every directed path ending in the `j`-th bead has length `< qbBead ζ j`. -/
theorem qb_path_length_lt (hg : QbGood ζ) {j : ℕ} {x y : HalfPlane ζ} (hx : QbCreated ζ (hpNat x))
    (hy : hpNat y < qbBead ζ j) (r : Quiver.Path x y) : r.length < qbBead ζ j := by
  classical
  set l : List ℕ := r.vertices.map (fun v => hpNat v) with hl
  have hsub : l.toFinset ⊆ Finset.range (qbBead ζ j) := by
    intro v hv
    rw [List.mem_toFinset, hl, List.mem_map] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    rw [Finset.mem_range]
    have hvc := qb_vertices_created hx r v hv
    obtain ⟨j', hj'⟩ := (qbCreated_iff hg _).1 hvc
    obtain ⟨q, s, -⟩ := r.exists_eq_comp_of_mem_vertices hv
    have h1 : Quiver.Reachable v (qbCutVtx ζ j) := by
      obtain ⟨t⟩ := qb_reach_cut hg hy
      exact ⟨s.comp t⟩
    exact (qb_lt_bead_iff hg j _).2 ⟨((qb_lt_bead_iff hg j' _).1 hj').1, h1⟩
  have hnd : l.Nodup := (qb_vertices_nodup r).map (fun _ _ h => h)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hl, List.length_map,
    Quiver.Path.vertices_length] at this
  omega

/-! ### Finiteness of the distances -/

theorem qb_dist_finite (hg : QbGood ζ) (X : XDPKind) {x y : HalfPlane ζ}
    (hx : QbCreated ζ (hpNat x)) (hy : QbCreated ζ (hpNat y)) (hr : Quiver.Reachable x y) :
    ∃ n : ℕ, XDPKind.dist (V := HalfPlane ζ) X x y = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨j, hj⟩ := (qbCreated_iff hg _).1 hy
  cases X with
  | ldp =>
    obtain ⟨p, hp, -⟩ := DirectedDistances.exists_ldp_max_of_bounded hr
      ⟨qbBead ζ j, fun q => (qb_path_length_lt hg hx hj q).le⟩
    exact ⟨p.length, hp⟩
  | sdp =>
    obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hr
    exact ⟨p.length, by
      show (((DirectedDistances.sdp x y : ℕ∞)) : WithBot ℕ∞) = _
      rw [← hp]⟩

theorem qb_fin_eq_some_iff (X : XDPKind) {a b : HalfPlane ζ} {n : ℕ} :
    XDPKind.fin? (V := HalfPlane ζ) X a b = some n ↔
      XDPKind.dist (V := HalfPlane ζ) X a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  unfold XDPKind.fin?
  by_cases h : ∃ m : ℕ, XDPKind.dist (V := HalfPlane ζ) X a b = (((m : ℕ) : ℕ∞) : WithBot ℕ∞)
  · rw [dif_pos h]
    have hs := h.choose_spec
    constructor
    · intro e
      rw [← Option.some.inj e]; exact hs
    · intro e
      rw [hs] at e
      have : h.choose = n := by exact_mod_cast e
      rw [this]
  · rw [dif_neg h]
    constructor
    · intro e; exact absurd e (by simp)
    · intro e; exact absurd ⟨n, e⟩ h

theorem qb_fin_some (hg : QbGood ζ) (X : XDPKind) {x y : HalfPlane ζ}
    (hx : QbCreated ζ (hpNat x)) (hy : QbCreated ζ (hpNat y)) (hr : Quiver.Reachable x y) :
    ∃ n : ℕ, XDPKind.fin? (V := HalfPlane ζ) X x y = some n := by
  obtain ⟨n, hn⟩ := qb_dist_finite hg X hx hy hr
  exact ⟨n, (qb_fin_eq_some_iff X).2 hn⟩

/-- Additivity through a cut vertex, in terms of `XDPKind.fin?`. -/
theorem qb_fin_add (hg : QbGood ζ) (X : XDPKind) {j : ℕ} {x y : HalfPlane ζ}
    (hx : hpNat x < qbBead ζ j) (hy : qbBead ζ j ≤ hpNat y) {m a b : ℕ}
    (h1 : XDPKind.fin? (V := HalfPlane ζ) X x y = some m)
    (h2 : XDPKind.fin? (V := HalfPlane ζ) X x (qbCutVtx ζ j) = some a)
    (h3 : XDPKind.fin? (V := HalfPlane ζ) X (qbCutVtx ζ j) y = some b) : m = a + b := by
  rw [qb_fin_eq_some_iff] at h1 h2 h3
  have := qb_xdp_add hg X hx hy
  rw [h1, h2, h3] at this
  exact_mod_cast this

/-! ### The Busemann function -/

/-- `XDP(x, c_j)` as a natural number (junk value `0` if not finite). -/
def qbA (X : XDPKind) (j : ℕ) (x : HalfPlane ζ) : ℕ :=
  (XDPKind.fin? (V := HalfPlane ζ) X x (qbCutVtx ζ j)).getD 0

/-- `XDP(x, c_j) - XDP(y, c_j)`. -/
def qbDiff (X : XDPKind) (j : ℕ) (x y : HalfPlane ζ) : ℤ := (qbA X j x : ℤ) - qbA X j y

theorem qbA_spec (hg : QbGood ζ) (X : XDPKind) {j : ℕ} {x : HalfPlane ζ} (hx : hpNat x < qbBead ζ j) :
    XDPKind.fin? (V := HalfPlane ζ) X x (qbCutVtx ζ j) = some (qbA X j x) := by
  obtain ⟨n, hn⟩ := qb_fin_some hg X ((qbCreated_iff hg _).2 ⟨j, hx⟩)
    ((qbCreated_iff hg _).2 ⟨j, qbCut_lt_bead hg j⟩) (qb_reach_cut hg hx)
  simp [qbA, hn]

theorem qbDiff_stable (hg : QbGood ζ) (X : XDPKind) {x y : HalfPlane ζ} {i j : ℕ} (hij : i ≤ j)
    (hx : hpNat x < qbBead ζ i) (hy : hpNat y < qbBead ζ i) : qbDiff X j x y = qbDiff X i x y := by
  rcases hij.eq_or_lt with rfl | hlt
  · rfl
  have hxj : hpNat x < qbBead ζ j := lt_of_lt_of_le hx (qbBead_mono hg hij)
  have hyj : hpNat y < qbBead ζ j := lt_of_lt_of_le hy (qbBead_mono hg hij)
  have hci : hpNat (qbCutVtx ζ i) < qbBead ζ j :=
    lt_of_lt_of_le (qbCut_lt_bead hg i) (qbBead_mono hg hij)
  have hcj : qbBead ζ i ≤ hpNat (qbCutVtx ζ j) := qbBead_le_cut hg hlt
  obtain ⟨b, hb⟩ := qb_fin_some hg X ((qbCreated_iff hg _).2 ⟨i, qbCut_lt_bead hg i⟩)
    ((qbCreated_iff hg _).2 ⟨j, qbCut_lt_bead hg j⟩) (qb_reach_cut hg hci)
  have e1 := qb_fin_add hg X hx hcj (qbA_spec hg X hxj) (qbA_spec hg X hx) hb
  have e2 := qb_fin_add hg X hy hcj (qbA_spec hg X hyj) (qbA_spec hg X hy) hb
  unfold qbDiff
  omega

/-- The candidate Busemann increment `U(x) - U(y)`: `XDP(x, c) - XDP(y, c)` for any cut vertex `c`
beyond both (and `0` if there is none). -/
def qbBus (ζ : ℕ → Step) (X : XDPKind) (x y : HalfPlane ζ) : ℤ :=
  open Classical in
  if h : ∃ j, hpNat x < qbBead ζ j ∧ hpNat y < qbBead ζ j then qbDiff X h.choose x y else 0

theorem qbBus_eq (hg : QbGood ζ) (X : XDPKind) {x y : HalfPlane ζ} {j : ℕ}
    (hx : hpNat x < qbBead ζ j) (hy : hpNat y < qbBead ζ j) : qbBus ζ X x y = qbDiff X j x y := by
  have h : ∃ j, hpNat x < qbBead ζ j ∧ hpNat y < qbBead ζ j := ⟨j, hx, hy⟩
  unfold qbBus
  rw [dif_pos h]
  obtain ⟨hxJ, hyJ⟩ := h.choose_spec
  have hM := max_le_iff.mpr ⟨le_max_left h.choose j, le_max_right h.choose j⟩
  rw [← qbDiff_stable hg X (le_max_left h.choose j) hxJ hyJ,
    ← qbDiff_stable hg X (le_max_right h.choose j) hx hy]

theorem qbDiff_self (X : XDPKind) (j : ℕ) (x : HalfPlane ζ) : qbDiff X j x x = 0 := by
  simp [qbDiff]

theorem qbDiff_add (X : XDPKind) (j : ℕ) (x y z : HalfPlane ζ) :
    qbDiff X j x z = qbDiff X j x y + qbDiff X j y z := by
  unfold qbDiff; ring

/-- Admissible sequences have vertices outside every bead, eventually. -/
theorem qb_eventually_ge_bead {K : Set ℤ} {u : ℤ → HalfPlane ζ} {w : ℕ+ → HalfPlane ζ}
    (hw : Admissible K u w) (N : ℕ) : ∀ᶠ j in Filter.atTop, N ≤ hpNat (w j) := by
  have hfin : {j : ℕ+ | hpNat (w j) < N}.Finite :=
    (Set.finite_lt_nat N).preimage (fun a _ b _ h => hw.1 h)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨B + 1, fun j hj => ?_⟩
  by_contra hlt
  have := hB (show j ∈ {j : ℕ+ | hpNat (w j) < N} from by simpa using hlt)
  exact absurd (lt_of_lt_of_le (PNat.lt_add_one_iff.2 le_rfl) hj) (not_lt.2 this)

/-- **The Busemann function along created vertices of one quadrant map.**
`U(k) = XDP(u_k, c) - XDP(u_0, c)` (any cut vertex `c` beyond `u_k, u_0`) is a Busemann function
(`IsBusemann`, Definition 1.5) for both XDP kinds, for any index set and any family of created
vertices (e.g. boundary vertices). -/
theorem qb_isBusemann (hg : QbGood ζ) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → HalfPlane ζ) (hu : ∀ k ∈ K, QbCreated ζ (hpNat (u k))) :
    IsBusemann (V := HalfPlane ζ) X K h0 u (fun k => qbBus ζ X (u k) (u 0)) := by
  obtain ⟨j0, hj0⟩ := qb_eventually_lt_bead hg (hu 0 h0)
  refine ⟨?_, fun w hw k k' => ?_⟩
  · show qbBus ζ X (u 0) (u 0) = 0
    rw [qbBus_eq hg X (hj0 j0 le_rfl) (hj0 j0 le_rfl), qbDiff_self]
  · obtain ⟨jk, hjk⟩ := qb_eventually_lt_bead hg (hu k k.2)
    obtain ⟨jk', hjk'⟩ := qb_eventually_lt_bead hg (hu k' k'.2)
    set J := max (max jk jk') j0 with hJ
    have hxk : hpNat (u k) < qbBead ζ J := hjk J (le_trans (le_max_left _ _) (le_max_left _ _))
    have hxk' : hpNat (u k') < qbBead ζ J := hjk' J (le_trans (le_max_right _ _) (le_max_left _ _))
    have hx0 : hpNat (u 0) < qbBead ζ J := hj0 J (le_max_right _ _)
    have hev := qb_eventually_ge_bead hw (qbBead ζ J)
    have hr := (hw.2 k k.2).and (hw.2 k' k'.2)
    filter_upwards [hev, hr] with j hj ⟨⟨p⟩, ⟨p'⟩⟩
    have hy : QbCreated ζ (hpNat (w j)) := qbCreated_of_path (hu k k.2) p
    have hpk := p.exists_eq_comp_of_mem_vertices (qb_path_visits hg hxk hj p)
    have hpk' := p'.exists_eq_comp_of_mem_vertices (qb_path_visits hg hxk' hj p')
    obtain ⟨-, s, -⟩ := hpk
    obtain ⟨-, s', -⟩ := hpk'
    have hcr : Quiver.Reachable (qbCutVtx ζ J) (w j) := ⟨s⟩
    have hcc : QbCreated ζ (hpNat (qbCutVtx ζ J)) := (qbCreated_iff hg _).2 ⟨J, qbCut_lt_bead hg J⟩
    obtain ⟨b, hb⟩ := qb_fin_some hg X hcc hy hcr
    obtain ⟨m, hm⟩ := qb_fin_some hg X (hu k' k'.2) hy ⟨p'⟩
    obtain ⟨n, hn⟩ := qb_fin_some hg X (hu k k.2) hy ⟨p⟩
    refine ⟨m, n, hm, hn, ?_⟩
    have e1 := qb_fin_add hg X hxk' hj hm (qbA_spec hg X hxk') hb
    have e2 := qb_fin_add hg X hxk hj hn (qbA_spec hg X hxk) hb
    show qbBus ζ X (u k') (u 0) - qbBus ζ X (u k) (u 0) = _
    rw [qbBus_eq hg X hxk' hx0, qbBus_eq hg X hxk hx0]
    unfold qbDiff
    omega

/-- **Non-vacuity of `IsBusemann`.** For any family of created vertices of one quadrant map there
is an admissible sequence (the cut vertices), and a Busemann function along it. -/
theorem qb_exists_admissible_isBusemann (hg : QbGood ζ) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → HalfPlane ζ) (hu : ∀ k ∈ K, QbCreated ζ (hpNat (u k))) :
    (∃ w : ℕ+ → HalfPlane ζ, Admissible K u w) ∧
      ∃ U : K → ℤ, IsBusemann (V := HalfPlane ζ) X K h0 u U :=
  ⟨⟨qbSeq ζ, qb_admissible hg hu⟩, _, qb_isBusemann hg X K h0 u hu⟩

/-- **Uniqueness of the Busemann function** given one admissible sequence. -/
theorem qb_isBusemann_unique {X : XDPKind} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K} {u : ℤ → HalfPlane ζ}
    {w : ℕ+ → HalfPlane ζ} (hw : Admissible K u w) {U U' : K → ℤ}
    (hU : IsBusemann (V := HalfPlane ζ) X K h0 u U)
    (hU' : IsBusemann (V := HalfPlane ζ) X K h0 u U') :
    U = U' := by
  funext k
  obtain ⟨j, ⟨m, n, hm, hn, e1⟩, ⟨m', n', hm', hn', e2⟩⟩ :=
    ((hU.2 w hw ⟨0, h0⟩ k).and (hU'.2 w hw ⟨0, h0⟩ k)).exists
  have h1 : m = m' := Option.some.inj (hm.symm.trans hm')
  have h2 : n = n' := Option.some.inj (hn.symm.trans hn')
  have h3 := hU.1
  have h4 := hU'.1
  subst h1 h2
  omega

end BipolarBusemann.Internal.Section4

end
