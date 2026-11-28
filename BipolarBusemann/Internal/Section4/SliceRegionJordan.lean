module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionColor
public import BipolarBusemann.Internal.Section4.SliceRegionBasic
public import BipolarBusemann.Internal.Section4.LocFinOut
public import BipolarBusemann.Internal.Transport.FaceCorrPhi

/-!
# Slice structure (packet SS), J1: an infinite geodesic from a boundary vertex has no face on both sides

Everything is read in a late stage `stageN ζ K` of `M_{0,∞}` (no quadrant, so all `k ∈ ℤ` are covered).

* `StageCol`, `chain_color`: a dart colouring of a stage relative to an edge set `P`; a chain of face
  adjacencies of `M_{0,∞}` across edges off `P` preserves the colour, in every late stage.
* `xk_outer_eventually`: the boundary vertices `x_k` are vertices of the outer cycle of all late stages;
  `outer_of_new_edge`: a vertex of a stage that gets a new out-edge later is a vertex of the outer cycle (it is
  not frozen).
* `geod_stage_coloring_arc`, `geod_stage_coloring`: for an infinite geodesic `q` from `x_k`, the prefix of `q` inside a late stage is a
  simple path between two vertices of the outer cycle (`x_k` and the vertex where `q` leaves the stage), so
  `stage_path_coloring` gives a colouring relative to `range q` with one value on the left darts and the other
  value on the right darts of the first edges of `q`.
* `rightFaces_inter_leftFaces_empty`, `ae_rightFaces_inter_leftFaces_empty` (**J1**).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-! ### Stage colourings and chains of faces -/

/-- A dart colouring of a stage relative to an edge set `P` of `M_{0,∞}`: it does not change across the edges
off `P` and is constant on the darts of every recorded face. -/
structure StageCol (s : KState) (h : Good s) (P : Set ℕ) (g : ℕ → ZMod 2) : Prop where
  flip : ∀ d < 2 * s.E.length, d / 2 ∉ P → g (d ^^^ 1) = g d
  face : ∀ D D' : Fin (2 * s.E.length), D.1 ∉ s.outerCycle → (phiOf h).SameCycle D D' → g D.1 = g D'.1

/-- A dart with a recorded face id is a dart of the stage off the outer cycle. -/
theorem faceId_dart {s : KState} (h : Good s) {d f : ℕ} (hd : faceIdOfDart s d = some f) :
    d < 2 * s.E.length ∧ d ∉ s.outerCycle := by
  obtain ⟨rl, hrl, hmem, -⟩ := faceIdOfDart_spec hd
  have hc : faceCycle rl ∈ s.cycles := KState.faceCycle_mem_cycles hrl
  refine ⟨CycPart.lt_of_cyc h.perm hc hmem, fun ho => ?_⟩
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have hc' : faceCycle rl = s.outerCycle :=
    CycPart.cyc_unique hnd hc (outerCycle_mem_cycles s) hmem ho
  -- the outer cycle is not the cycle of a recorded face: it would occur twice in `cycles`
  simp only [cycles, List.flatten_cons] at hnd
  have hdis := (List.nodup_append.mp hnd).2.2
  exact hdis d ho d (List.mem_flatten.mpr ⟨faceCycle rl, List.mem_map.mpr ⟨rl, hrl, rfl⟩, hmem⟩) rfl

theorem StageCol.faceId {s : KState} {h : Good s} (hsh : FacesShape s) {P : Set ℕ} {g : ℕ → ZMod 2}
    (hc : StageCol s h P g) {d d' f : ℕ} (hd : faceIdOfDart s d = some f)
    (hd' : faceIdOfDart s d' = some f) : g d = g d' := by
  obtain ⟨h1, h2⟩ := faceId_dart h hd
  obtain ⟨h1', h2'⟩ := faceId_dart h hd'
  exact hc.face ⟨d, h1⟩ ⟨d', h1'⟩ h2
    ((faceIdOfDart_iff_sameCycle h hsh (d := ⟨d, h1⟩) (d' := ⟨d', h1'⟩) h2 h2').mp (hd.trans hd'.symm))

theorem sliceFaceSide_eventually {ζ : ℕ → Step} {e f : ℕ} {σ : Bool} (h : faceSideHalf ζ e σ = some f) :
    ∀ᶠ K in atTop, faceIdOfDart (stageN ζ K) (2 * e + if σ then 1 else 0) = some f :=
  evLim_some_ev h

/-- **Chains of faces preserve stage colourings.**  Two faces joined by a chain of adjacencies across edges off
`P` have the same colour in every colouring relative to `P` of every late stage. -/
theorem chain_color {ζ : ℕ → Step} {P : Set ℕ} {f₁ f : ℕ}
    (hr : ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) f₁ f) :
    ∀ᶠ K in atTop, ∀ g, StageCol (stageN ζ K) (good_stageN ζ K) P g → ∀ d d',
      faceIdOfDart (stageN ζ K) d = some f₁ → faceIdOfDart (stageN ζ K) d' = some f → g d = g d' := by
  induction hr with
  | refl =>
    exact Eventually.of_forall fun K g hg d d' hd hd' => hg.faceId (facesShape_stageN ζ K) hd hd'
  | @tail b c _ hstep ih =>
    have key : ∀ e, e ∉ P → ∀ x y, faceSideHalf ζ e false = some x → faceSideHalf ζ e true = some y →
        ∀ᶠ K in atTop, ∀ g, StageCol (stageN ζ K) (good_stageN ζ K) P g → ∀ d d',
          faceIdOfDart (stageN ζ K) d = some x → faceIdOfDart (stageN ζ K) d' = some y → g d = g d' := by
      intro e he x y hx hy
      filter_upwards [sliceFaceSide_eventually hx, sliceFaceSide_eventually hy] with K h1 h2 g hg d d' hd hd'
      simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at h1 h2
      have hlt := (faceId_dart (good_stageN ζ K) h1).1
      have hfl := hg.flip (2 * e) hlt (by rw [show 2 * e / 2 = e by omega]; exact he)
      rw [xor1_even] at hfl
      rw [hg.faceId (facesShape_stageN ζ K) hd h1, ← hfl, hg.faceId (facesShape_stageN ζ K) h2 hd']
    rcases hstep with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
    · filter_upwards [ih, key e he b c h1 h2, sliceFaceSide_eventually h1] with K hih hk hb g hg d d' hd hd'
      exact (hih g hg d _ hd hb).trans (hk g hg _ d' hb hd')
    · filter_upwards [ih, key e he c b h1 h2, sliceFaceSide_eventually h2] with K hih hk hb g hg d d' hd hd'
      exact (hih g hg d _ hd hb).trans (hk g hg d' _ hd' hb).symm

theorem rtg_adj_symm {ζ : ℕ → Step} {P : Set ℕ} {a b : ℕ}
    (h : ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) a b) :
    ReflTransGen (fun x y => FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head hbc.symm ih

/-! ### Vertices of the outer cycle -/

/-- The vertices of an infinite geodesic are pairwise distinct (tails). -/
theorem isInfGeodesic_tail_injective {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {i j : ℕ} (h : edgeEnd ζ (p i) false = edgeEnd ζ (p j) false) : i = j := by
  obtain ⟨-, -, h2⟩ := hp
  have key : ∀ {i j : ℕ}, i < j → edgeEnd ζ (p i) false = edgeEnd ζ (p j) false → False := by
    intro i j hij hh
    obtain ⟨u, v', hu, hv', hd⟩ := h2 i j hij.le
    obtain ⟨u', v'', hu', hv'', hd'⟩ := h2 j j le_rfl
    rw [hh] at hu
    have e1 := Option.some.inj (hu.symm.trans hu')
    have e2 := Option.some.inj (hv'.symm.trans hv'')
    subst e1; subst e2
    rw [hd] at hd'
    have h3 : ((j - i + 1 : ℕ) : ℕ∞) = ((j - j + 1 : ℕ) : ℕ∞) := by exact_mod_cast hd'
    have h4 : j - i + 1 = j - j + 1 := by exact_mod_cast h3
    omega
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key h1 h).elim
  · exact h1
  · exact (key h1 h.symm).elim

/-- Both ends of an edge of the lower boundary of a stage are vertices of its outer cycle. -/
theorem outer_of_lower {s : KState} (h : Good s) {e : ℕ} (he : e ∈ s.LR ∨ e ∈ s.LL) :
    (∃ d ∈ s.outerCycle, s.vt d = (s.edge e).tail) ∧ (∃ d ∈ s.outerCycle, s.vt d = (s.edge e).head) := by
  have hmem : 2 * e + 1 ∈ s.outerCycle := by
    rcases he with he | he
    · exact mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩)))
    · exact mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩)))
  refine ⟨?_, ⟨_, hmem, vt_bwd s e⟩⟩
  obtain ⟨d, hd, hv⟩ := outer_en h hmem
  exact ⟨d, hd, by rw [hv, en_bwd]⟩

/-- **The boundary vertices `x_k` are vertices of the outer cycle of all late stages.** -/
theorem xk_outer_eventually {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {x : ℕ}
    (hx : xk ζ k = some x) :
    ∀ᶠ K in atTop, ∃ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = x := by
  classical
  -- the east case, for a natural index
  have east : ∀ j : ℕ, xk ζ (j : ℤ) = some x →
      ∀ᶠ K in atTop, ∃ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = x := by
    intro j hj
    rw [t17_xk_nat hR j] at hj
    obtain ⟨-, h2, -⟩ := t17_edge hR j
    rw [Option.some.inj hj] at h2
    rw [eventually_atTop]
    refine ⟨eta ζ j, fun K hK => ?_⟩
    have hlt : j < (stageN ζ K).LR.length := by
      have h1 := LRn_eta hR j
      have h3 := LRn_mono ζ hK
      simp only [LRn] at h1 h3; omega
    have hent := lrEntry_eq ζ hlt
    rw [lrEntry_eta hR j] at hent
    have hmem : lamId ζ (eta ζ j) ∈ (stageN ζ K).LR := by
      rw [Option.some.inj hent]; exact List.getElem_mem hlt
    have helt : lamId ζ (eta ζ j) < (stageN ζ K).E.length :=
      lt_of_lt_of_le (lamId_lt ζ _) (stageN_E_mono ζ hK)
    have ht := (edgeEnd_tail_eq ζ helt).symm.trans h2
    obtain ⟨d, hd, hv⟩ := (outer_of_lower (good_stageN ζ K) (Or.inl hmem)).1
    exact ⟨d, hd, by rw [hv]; exact Option.some.inj ht⟩
  rcases lt_or_ge 0 k with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
    exact east j hx
  · unfold xk at hx
    rw [ite_eq_right (by omega)] at hx
    unfold xWest at hx
    by_cases hex : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = (-k).toNat
    · rw [dite_eq_left hex] at hx
      cases hc : hex.choose with
      | zero =>
        rw [hc] at hx
        have h0 : xk ζ ((0 : ℕ) : ℤ) = some x := by
          rw [Nat.cast_zero, xk_zero]; simpa [westVtx] using hx
        exact east 0 h0
      | succ t =>
        rw [hc] at hx
        simp only [westVtx] at hx
        obtain ⟨e, he, hex'⟩ := Option.bind_eq_some_iff.mp hx
        unfold llEntry at he
        filter_upwards [evLim_some_ev he] with K hK
        have hmem : e ∈ (stageN ζ K).LL := by
          have := List.mem_of_getElem? hK
          simpa using this
        have helt : e < (stageN ζ K).E.length :=
          (good_stageN ζ K).inv.wf.lt e (by simp [hmem])
        have ht := (edgeEnd_tail_eq ζ helt).symm.trans hex'
        obtain ⟨d, hd, hv⟩ := (outer_of_lower (good_stageN ζ K) (Or.inr hmem)).1
        exact ⟨d, hd, by rw [hv]; exact Option.some.inj ht⟩
    · rw [dite_eq_right hex] at hx
      exact absurd hx (by simp)

/-- **A vertex of a stage that gets a new out-edge later is a vertex of the outer cycle.** -/
theorem outer_of_new_edge {ζ : ℕ → Step} {K e y : ℕ} (he : edgeEnd ζ e false = some y)
    (hnew : (stageN ζ K).E.length ≤ e) (hy : y < (stageN ζ K).nv) :
    ∃ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = y := by
  by_contra hno
  have hs := good_stageN ζ K
  have hfz : p41Fz (stageN ζ K) y := by
    refine ⟨hy, ?_⟩
    have ends : ∀ e', 2 * e' ∈ (stageN ζ K).outerCycle → p41End (stageN ζ K) e' y → False := by
      intro e' hmem hend
      rcases hend with h1 | h1
      · exact hno ⟨2 * e', hmem, by rw [vt_fwd, h1]⟩
      · obtain ⟨d, hd, hv⟩ := outer_en hs hmem
        exact hno ⟨d, hd, by rw [hv, en_fwd, h1]⟩
    rintro (⟨e', he', hend⟩ | ⟨e', he', hend⟩ | ⟨e', he', hend⟩)
    · exact ends e' (mem_outerCycle_iff.mpr (Or.inl ⟨e', he', rfl⟩)) hend
    · exact ends e' (mem_outerCycle_iff.mpr (Or.inr (Or.inl ⟨e', he', rfl⟩))) hend
    · have hmem : e' ∈ (stageN ζ K).LR := List.mem_of_getLast? he'
      exact hno ⟨2 * e' + 1, mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inl ⟨e', hmem, rfl⟩))),
        by rw [vt_bwd, hend]⟩
  have := edge_lt_of_frozen_tail ζ hfz he
  omega

/-! ### The colouring of a late stage for an infinite geodesic from a boundary vertex -/

theorem sliceGeod_stage_prefix {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) (m : ℕ) : ∃ K, ∀ i ≤ m, q i < (stageN ζ K).E.length := by
  induction m with
  | zero =>
    obtain ⟨K, hK, -⟩ := (isActiveEdge_iff ζ _).mp (hq.2.1 0).1
    exact ⟨K, fun i hi => by rw [Nat.le_zero.mp hi]; exact hK⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK', -⟩ := (isActiveEdge_iff ζ _).mp (hq.2.1 (m + 1)).1
    refine ⟨max K K', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact lt_of_lt_of_le (hK i (by omega)) (stageN_E_mono ζ (le_max_left _ _))
    · rw [show i = m + 1 by omega]
      exact lt_of_lt_of_le hK' (stageN_E_mono ζ (le_max_right _ _))

/-- **The geodesic colouring of a late stage, full form.**  Let `q` be an infinite geodesic from a boundary
vertex `x_k`.  For every `m` and every late stage `K` there are: the exit index `n > m` (the edges `q i`, `i < n`,
are edges of the stage, `q n` is not), an arc `A` of the outer cycle joining `x_k` and the exit vertex (the
initial vertex `y` of `q n`), and a function `g` on darts which changes across an edge exactly when the edge is
one of `q 0, …, q (n - 1)`, is constant along every face cycle up to the indicator of `A`, and takes one value
on the left darts and the other value on the right darts of `q 0, …, q (n - 1)`. -/
theorem geod_stage_coloring_arc {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x : ℕ} {q : ℕ → ℕ} (hx : xk ζ k = some x) (hq : IsInfGeodesic X ζ x q) (m : ℕ) :
    ∀ᶠ K in atTop, ∃ (n y : ℕ) (L1 A L2 : List ℕ) (a b : ℕ) (g : ℕ → ZMod 2),
      m < n ∧ (∀ i < n, q i < (stageN ζ K).E.length) ∧ (stageN ζ K).E.length ≤ q n ∧
      edgeEnd ζ (q n) false = some y ∧
      (stageN ζ K).outerCycle = L1 ++ A ++ L2 ∧ Walk (stageN ζ K) a A b ∧
      ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
      (∀ d < 2 * (stageN ζ K).E.length,
        g d + g (d ^^^ 1) = if d / 2 ∈ (Finset.range n).image q then 1 else 0) ∧
      (∀ D D' : Fin (2 * (stageN ζ K).E.length), (phiOf (good_stageN ζ K)).SameCycle D D' →
        g D.1 + (if D.1 ∈ A then 1 else 0) = g D'.1 + (if D'.1 ∈ A then 1 else 0)) ∧
      (∀ D D' : Fin (2 * (stageN ζ K).E.length), D.1 ∉ (stageN ζ K).outerCycle →
        (phiOf (good_stageN ζ K)).SameCycle D D' → g D.1 = g D'.1) ∧
      ∀ i < n, g (2 * q i) = g (2 * q 0) ∧ g (2 * q i + 1) = g (2 * q 0) + 1 := by
  classical
  obtain ⟨K₁, hK₁⟩ := sliceGeod_stage_prefix hq m
  filter_upwards [xk_outer_eventually hR hx, eventually_ge_atTop K₁] with K hxo hK
  have hs := good_stageN ζ K
  have hpre : ∀ i ≤ m, q i < (stageN ζ K).E.length := fun i hi =>
    lt_of_lt_of_le (hK₁ i hi) (stageN_E_mono ζ hK)
  -- the exit index
  have hex : ∃ n, (stageN ζ K).E.length ≤ q n := by
    by_contra hno
    push Not at hno
    have hinf := Set.infinite_range_of_injective (isInfGeodesic_injective hq)
    exact hinf ((Set.finite_lt_nat (stageN ζ K).E.length).subset (by rintro e ⟨i, rfl⟩; exact hno i))
  have hn : (stageN ζ K).E.length ≤ q (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, q i < (stageN ζ K).E.length := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmn : m < Nat.find hex := by
    by_contra hh
    have := hpre (Nat.find hex) (by omega); omega
  -- the vertices
  have hvex : ∀ i, ∃ u, edgeEnd ζ (q i) false = some u := fun i => by
    obtain ⟨u, -, hu, -, -⟩ := hq.2.2 i i le_rfl; exact ⟨u, hu⟩
  choose v hv using hvex
  have hstage : ∀ i < Nat.find hex, q i < (stageN ζ K).E.length ∧
      ((stageN ζ K).edge (q i)).tail = v i ∧ ((stageN ζ K).edge (q i)).head = v (i + 1) := by
    intro i hi
    refine ⟨hlt i hi, ?_, ?_⟩
    · exact Option.some.inj ((edgeEnd_tail_eq ζ (hlt i hi)).symm.trans (hv i))
    · exact Option.some.inj ((edgeEnd_head_eq ζ (hlt i hi)).symm.trans (((hq.2.1 i).2).trans (hv (i + 1))))
  have hinj : ∀ i ≤ Nat.find hex, ∀ j ≤ Nat.find hex, v i = v j → i = j := by
    intro i _ j _ hij
    exact isInfGeodesic_tail_injective hq (by rw [hv i, hv j, hij])
  have hv0 : v 0 = x := Option.some.inj ((hv 0).symm.trans hq.1)
  have hy : ∃ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = v (Nat.find hex) := by
    refine outer_of_new_edge (hv _) hn ?_
    obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 := hstage n' (by omega)
    rw [hn', ← h1.2.2]
    exact (hs.inv.wf.edge_lt h1.1).2
  obtain ⟨L1, A, L2, a, b, g, hO, hwA, hab, hP1, hP2, hP2', hP3⟩ :=
    stage_path_coloring_arc hs q v (Nat.find hex) hstage hinj (by rw [hv0]; exact hxo) hy (by omega)
  have hleft : ∀ i < Nat.find hex, g (2 * q i) = g (2 * q 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [hP3 i hi, ih (by omega)]
  refine ⟨Nat.find hex, v (Nat.find hex), L1, A, L2, a, b, g, hmn, hlt, hn, hv _, hO, hwA,
    by rw [hv0] at hab; exact hab, hP1, hP2, hP2', fun i hi' => ?_⟩
  refine ⟨hleft i hi', ?_⟩
  have h1 := hP1 (2 * q i) (by have := hlt i hi'; omega)
  rw [xor1_even, show 2 * q i / 2 = q i by omega,
    ite_eq_left (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', rfl⟩), hleft i hi'] at h1
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination h1 - (g (2 * q 0)) * h2

/-- **The geodesic colouring of a late stage.**  Let `q` be an infinite geodesic from a boundary vertex `x_k`.
For every `m` and every late stage `K` there is a colouring of the stage relative to `range q` whose values on
the left darts of `q 0, …, q m` coincide and differ from the values on their right darts. -/
theorem geod_stage_coloring {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {x : ℕ}
    {q : ℕ → ℕ} (hx : xk ζ k = some x) (hq : IsInfGeodesic X ζ x q) (m : ℕ) :
    ∀ᶠ K in atTop, ∃ g : ℕ → ZMod 2, StageCol (stageN ζ K) (good_stageN ζ K) (Set.range q) g ∧
      ∀ i ≤ m, g (2 * q i) = g (2 * q 0) ∧ g (2 * q i + 1) = g (2 * q 0) + 1 := by
  filter_upwards [geod_stage_coloring_arc hR hx hq m] with K hK
  obtain ⟨n, -, -, -, -, -, -, g, hmn, -, -, -, -, -, -, hP1, -, hP2, hcol⟩ := hK
  refine ⟨g, ⟨fun d hd hdP => ?_, hP2⟩, fun i hi => hcol i (by omega)⟩
  have h1 := hP1 d hd
  rw [ite_eq_right (fun hh => hdP (by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hh; exact ⟨j, hj⟩))] at h1
  exact (rcm_two_add_eq h1).symm

/-- **J1, deterministic form.**  An infinite geodesic from a boundary vertex has no face on both its sides. -/
theorem rightFaces_inter_leftFaces_empty {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k : ℤ} {x : ℕ} {q : ℕ → ℕ} (hx : xk ζ k = some x) (hq : IsInfGeodesic X ζ x q) :
    RightFacesHalf ζ (Set.range q) ∩ LeftFacesHalf ζ (Set.range q) = ∅ := by
  ext f
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨e₁, ⟨s₁, rfl⟩, f₁, hf₁, hr₁⟩, ⟨e₂, ⟨s₂, rfl⟩, f₂, hf₂, hr₂⟩⟩
  have hr := hr₁.trans (rtg_adj_symm hr₂)
  obtain ⟨K, ⟨g, hg, hcol⟩, hch, h1, h2⟩ := ((geod_stage_coloring hR hx hq (max s₁ s₂)).and
    ((chain_color hr).and ((sliceFaceSide_eventually hf₁).and (sliceFaceSide_eventually hf₂)))).exists
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at h1 h2
  have h3 := hch g hg _ _ h1 h2
  rw [(hcol s₁ (le_max_left _ _)).2, (hcol s₂ (le_max_right _ _)).1] at h3
  have : (1 : ZMod 2) = 0 := by linear_combination h3
  exact absurd this (by decide)

/-- **J1.**  Almost surely, a q-most geodesic from a boundary vertex `x_k` has no face on both its sides. -/
theorem ae_rightFaces_inter_leftFaces_empty (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X (shiftSeq ξ 0) k = some p →
      RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range p) = ∅ := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ hO k p hp
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  exact rightFaces_inter_leftFaces_empty (hR_of_oscZ hO) hx hpq.1

end BipolarBusemann.Internal.Section4

end
