module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallEmbed
public import BipolarBusemann.Internal.Infinite.StepLoc
public import BipolarBusemann.Internal.Infinite.OrbitVtx
public import BipolarBusemann.Frozen.Local.IsBallAtSub
public import BipolarBusemann.Frozen.KMSW.KSub

/-!
# The flagged rotation system of a stage, and `IsBallAtSub` for the whole map (packet LL-B2)

* `kRF s hs r0`: the rooted flagged rotation system of a reachable state `s` on the darts
  `Fin (2 * |E|)`, rooted at the dart `r0` (rotation `kmapCM.rot`, flags from the edge records);
* `kRF_ksub`, `ksub_iso`: it is a `KSub s univ ∅ r0` witness, and every `KSub s univ ∅ r0` witness is
  isomorphic to it, hence `isBallAtSub_univ_iff`:
  `IsBallAtSub r s univ ∅ r0 c ↔ ∃ h, ballCls (kRF s hs ⟨r0, h⟩) r = c`;
* `ballCls_kRF_eq_of_loc`: the ball from interior lemma for stages: if all darts of `Reach r` of
  `kRF s` are at vertices off the outer cycle of `s`, and `s` embeds locally into `S`, the balls of
  `kRF s` and `kRF S` agree.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Ball

open KState

theorem xor1_mod_ne (x : ℕ) : (x ^^^ 1) % 2 ≠ x % 2 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [xor1_even]; omega
  · rw [xor1_odd]; omega

/-- The rooted flagged rotation system of a reachable state, on the darts `Fin (2 * |E|)`. -/
def kRF (s : KState) (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    RFMapOn (Fin (2 * s.E.length)) where
  edgeInv := (kmapCM s hs).edgeInv
  inv_invol := (kmapCM s hs).edgeInv_invol
  inv_ne := (kmapCM s hs).edgeInv_ne
  rot := (kmapCM s hs).rot
  missing d := (s.edge (d.1 / 2)).missing
  tail d := decide (d.1 % 2 = 0 ∧ (s.edge (d.1 / 2)).missing = false)
  missing_inv d := by
    show _ = (s.edge ((d.1 ^^^ 1) / 2)).missing
    rw [xor1_div]
  tail_missing d h := by simp [h]
  tail_inv d h := by
    have hm' : (s.edge ((d.1 ^^^ 1) / 2)).missing = false := by rw [xor1_div]; exact h
    show decide (d.1 % 2 = 0 ∧ (s.edge (d.1 / 2)).missing = false) =
      !decide ((d.1 ^^^ 1) % 2 = 0 ∧ (s.edge ((d.1 ^^^ 1) / 2)).missing = false)
    have := xor1_mod_ne d.1
    by_cases h2 : d.1 % 2 = 0
    · have h3 : ¬ (d.1 ^^^ 1) % 2 = 0 := by omega
      rw [decide_eq_true ⟨h2, h⟩, decide_eq_false (fun hh => h3 hh.1)]; rfl
    · have h3 : (d.1 ^^^ 1) % 2 = 0 := by omega
      rw [decide_eq_false (fun hh => h2 hh.1), decide_eq_true ⟨h3, hm'⟩]; rfl
  root := r0

theorem kRF_edgeInv_val {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) : ((kRF s hs r0).edgeInv d).1 = d.1 ^^^ 1 := rfl

theorem kRF_leftNb {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) : s.leftNb d.1 = some ((kRF s hs r0).rot d).1 :=
  leftNb_eq_rot hs d

theorem edge_missing_iff {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) :
    (s.E[d / 2]?).map ERec.missing = some true ↔ (s.edge (d / 2)).missing = true :=
  missing_iff hd

/-- `kRF` is a witness of `KSub s univ ∅ r0` (the whole map). -/
def kRF_ksub {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    KSub s Set.univ ∅ r0.1 (kRF s hs r0) where
  e := ⟨fun d => ⟨d.1, d.2, Set.mem_univ _⟩, fun x => ⟨x.1, x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  edgeInv x := rfl
  rot x := ⟨1, Nat.one_pos, by simpa [KState.rotIter?] using kRF_leftNb hs r0 x,
    fun j hj hj1 => by omega⟩
  missing x := by
    have hx := edge_missing_iff x.2
    simp only [Set.mem_empty_iff_false, false_or]
    show (s.edge (x.1 / 2)).missing = true ↔ _
    exact hx.symm
  tail x := by
    show decide _ = true ↔ _
    simp [kRF]
  root := rfl

theorem ksub_iso {s : KState} (hs : Good s) {r0 : ℕ} {N : ℕ} {A : RFMap N}
    (h : KSub s Set.univ ∅ r0 A) :
    ∃ hr : r0 < 2 * s.E.length, Nonempty (RFIso A (kRF s hs ⟨r0, hr⟩)) := by
  have hr : r0 < 2 * s.E.length := by
    rw [← h.root]; exact (h.e A.root).2.1
  refine ⟨hr, ⟨?_⟩⟩
  let f : Fin N ≃ Fin (2 * s.E.length) :=
    h.e.trans ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, Set.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  have hf : ∀ x, (f x).1 = (h.e x).1 := fun x => rfl
  have hrot : ∀ x, f (A.rot x) = (kRF s hs ⟨r0, hr⟩).rot (f x) := by
    intro x
    obtain ⟨m, hm, hm1, hmin⟩ := h.rot x
    have hm1' : m = 1 := by
      by_contra hne
      have hlt : 1 < m := by omega
      have hy := kRF_leftNb hs ⟨r0, hr⟩ (f x)
      have := hmin 1 Nat.one_pos hlt ((kRF s hs ⟨r0, hr⟩).rot (f x)).1
        (by simpa [KState.rotIter?, hf] using hy)
      exact this ⟨((kRF s hs ⟨r0, hr⟩).rot (f x)).2, Set.mem_univ _⟩
    subst hm1'
    have hy : s.leftNb (h.e x).1 = some ((kRF s hs ⟨r0, hr⟩).rot (f x)).1 :=
      kRF_leftNb hs ⟨r0, hr⟩ (f x)
    simp only [KState.rotIter?, Option.bind_some] at hm1
    rw [hy] at hm1
    exact Fin.ext (Option.some.inj hm1).symm
  have hmiss : ∀ x, A.missing x = (kRF s hs ⟨r0, hr⟩).missing (f x) := by
    intro x
    have := h.missing x
    have hx := edge_missing_iff (s := s) (d := (h.e x).1) (h.e x).2.1
    simp only [Set.mem_empty_iff_false, false_or] at this
    rw [hx] at this
    show A.missing x = (s.edge ((h.e x).1 / 2)).missing
    cases hA : A.missing x <;> cases hB : (s.edge ((h.e x).1 / 2)).missing <;> simp_all
  exact
    { e := f
      edgeInv := fun x => Fin.ext (by
        show (h.e (A.edgeInv x)).1 = (h.e x).1 ^^^ 1
        exact h.edgeInv x)
      rot := hrot
      missing := hmiss
      tail := fun x => by
        have := h.tail x
        show A.tail x = decide ((h.e x).1 % 2 = 0 ∧ (s.edge ((h.e x).1 / 2)).missing = false)
        have hm := hmiss x
        change A.missing x = (s.edge ((h.e x).1 / 2)).missing at hm
        rw [← hm]
        cases hA : A.tail x <;> simp_all
      root := Fin.ext h.root }

theorem ballCls_eq_of_iso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (B : RFMapOn D') (φ : RFIso A B) (r : ℕ) : ballCls B r = ballCls A r := by
  refine ballCls_eq_of_embed A B r φ.e (fun x _ y _ h => φ.e.injective h)
    (fun d _ => φ.rot d) (fun d _ => φ.edgeInv d) (fun d _ => (φ.missing d).symm)
    (fun d _ => (φ.tail d).symm) φ.root

theorem isBallAtSub_univ_iff {s : KState} (hs : Good s) (r r0 : ℕ) (c : BallClass) :
    IsBallAtSub r s Set.univ ∅ r0 c ↔
      ∃ hr : r0 < 2 * s.E.length, ballCls (kRF s hs ⟨r0, hr⟩) r = c := by
  constructor
  · rintro ⟨N, A, ⟨h⟩, rfl⟩
    obtain ⟨hr, ⟨φ⟩⟩ := ksub_iso hs h
    exact ⟨hr, ballCls_eq_of_iso A _ φ r⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨_, _, ⟨kRF_ksub hs ⟨r0, hr⟩⟩, rfl⟩

/-- Darts at an interior vertex belong to present edges. -/
theorem keep_present {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ)
    (hint : ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)) {d : Fin (2 * s.E.length)}
    (hd : d ∈ (kRF s hs r0).Keep r) : (s.edge (d.1 / 2)).missing = false := by
  rcases hd with hd | ⟨e, he, rfl⟩
  · exact (hint d hd).present hs rfl d.2
  · have := (hint e he).present hs rfl e.2
    show (s.edge (((kRF s hs r0).edgeInv e).1 / 2)).missing = false
    rw [kRF_edgeInv_val, xor1_div]; exact this

/-- **Ball from interior for stages.**  If every dart in `Reach r` of `kRF s` is at a vertex off the outer
cycle of `s`, `Loc s S π ψ`, and `π` is injective on present edges, then the radius-`r` ball classes of
`kRF s` and of `kRF S` (rooted at the image of the root) agree. -/
theorem ballCls_kRF_eq_of_loc {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ}
    (h : Loc s S π ψ) (hinj : InjPres s π) (r0 : Fin (2 * s.E.length))
    (r0' : Fin (2 * S.E.length)) (hroot : r0'.1 = pD π r0.1) (r : ℕ)
    (hint : ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)) :
    ballCls (kRF S hS r0') r = ballCls (kRF s hs r0) r := by
  let ι : Fin (2 * s.E.length) → Fin (2 * S.E.length) := fun d => ⟨pD π d.1, pD_lt h.lt d.2⟩
  have hpres : ∀ {d : Fin (2 * s.E.length)}, d ∈ (kRF s hs r0).Keep r →
      (s.edge (d.1 / 2)).missing = false := fun hd => keep_present hs r0 r hint hd
  have hdiv : ∀ d : Fin (2 * s.E.length), (pD π d.1) / 2 = π (d.1 / 2) := fun d => pD_div π d.1
  refine ballCls_eq_of_embed (kRF s hs r0) (kRF S hS r0') r ι ?_ ?_ ?_ ?_ ?_ ?_
  · intro d1 hd1 d2 hd2 heq
    have h1 : pD π d1.1 = pD π d2.1 := congrArg Fin.val heq
    have e1 : (s.edge (d1.1 / 2)).missing = false := hpres hd1
    have e2 : (s.edge (d2.1 / 2)).missing = false := hpres hd2
    have h3 := pD_mod π d1.1
    have h4 := pD_mod π d2.1
    have h5 : π (d1.1 / 2) = π (d2.1 / 2) := by rw [← pD_div π d1.1, ← pD_div π d2.1, h1]
    have h6 := hinj _ _ (by have := d1.2; omega) (by have := d2.2; omega) e1 e2 h5
    apply Fin.ext
    rw [h1] at h3
    omega
  · intro d hd
    have hv := hint d hd
    have hno := hv.not_outer rfl
    have := leftNb_transport hs hS h d.2 hno
    have e1 := kRF_leftNb hs r0 d
    have e2 := kRF_leftNb hS r0' (ι d)
    rw [e1] at this
    simp only [Option.map_some] at this
    have e2' : S.leftNb (pD π d.1) = some ((kRF S hS r0').rot (ι d)).1 := e2
    rw [e2'] at this
    exact Fin.ext (Option.some.inj this).symm
  · intro d hd
    exact Fin.ext (by
      show pD π (d.1 ^^^ 1) = pD π d.1 ^^^ 1
      exact pD_xor1 π d.1)
  · intro d hd
    show (S.edge (pD π d.1 / 2)).missing = (s.edge (d.1 / 2)).missing
    rw [hdiv d, hpres hd]
    exact h.pres _ (by have := d.2; omega) (hpres hd)
  · intro d hd
    have hm := hpres hd
    have hm' : (S.edge (π (d.1 / 2))).missing = false := h.pres _ (by have := d.2; omega) hm
    show decide (pD π d.1 % 2 = 0 ∧ (S.edge (pD π d.1 / 2)).missing = false) =
      decide (d.1 % 2 = 0 ∧ (s.edge (d.1 / 2)).missing = false)
    rw [pD_mod, hdiv d, hm, hm']
  · exact Fin.ext hroot.symm


/-- The dart map of a local embedding. -/
def locDart {s S : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) (d : Fin (2 * s.E.length)) :
    Fin (2 * S.E.length) := ⟨pD π d.1, pD_lt h.lt d.2⟩

/-- Under the hypotheses of `ballCls_kRF_eq_of_loc`, the radius-`r` reach of `kRF S` is the image of that
of `kRF s` under `locDart`. -/
theorem reach_image_of_loc {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ}
    (h : Loc s S π ψ) (r0 : Fin (2 * s.E.length))
    (r0' : Fin (2 * S.E.length)) (hroot : r0'.1 = pD π r0.1) (r : ℕ)
    (hint : ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)) :
    (kRF S hS r0').Reach r = locDart h '' (kRF s hs r0).Reach r := by
  have hrot : ∀ d ∈ (kRF s hs r0).Reach r,
      locDart h ((kRF s hs r0).rot d) = (kRF S hS r0').rot (locDart h d) := by
    intro d hd
    have hno := (hint d hd).not_outer rfl
    have := leftNb_transport hs hS h d.2 hno
    have e1 := kRF_leftNb hs r0 d
    have e2 : S.leftNb (pD π d.1) = some ((kRF S hS r0').rot (locDart h d)).1 :=
      kRF_leftNb hS r0' (locDart h d)
    rw [e1] at this
    simp only [Option.map_some] at this
    rw [e2] at this
    exact Fin.ext (Option.some.inj this).symm
  have hinv : ∀ d ∈ (kRF s hs r0).Reach r,
      locDart h ((kRF s hs r0).edgeInv d) = (kRF S hS r0').edgeInv (locDart h d) := fun d _ =>
    Fin.ext (by show pD π (d.1 ^^^ 1) = pD π d.1 ^^^ 1; exact pD_xor1 π d.1)
  exact Reach_image (kRF s hs r0) (kRF S hS r0') r (locDart h) hrot hinv (Fin.ext hroot.symm) r le_rfl

theorem gs_of_loc {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ}
    (h : Loc s S π ψ) (r0 : Fin (2 * s.E.length))
    (r0' : Fin (2 * S.E.length)) (hroot : r0'.1 = pD π r0.1) (r : ℕ)
    (hint : ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)) :
    ∀ d' ∈ (kRF S hS r0').Reach r, IntV S (S.vt d'.1) := by
  intro d' hd'
  rw [reach_image_of_loc hs hS h r0 r0' hroot r hint] at hd'
  obtain ⟨d, hd, rfl⟩ := hd'
  have := Loc.intV hs hS h (hint d hd) d.2 rfl
  rwa [show S.vt (locDart h d).1 = ψ (s.vt d.1) from vt_pD h d.2]

end Internal.LocalLimit.Ball

end BipolarBusemann

end
