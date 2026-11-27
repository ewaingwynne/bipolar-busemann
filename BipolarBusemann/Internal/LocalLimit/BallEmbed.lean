module

public import Mathlib
public import BipolarBusemann.Frozen.Local.ballCls
public import BipolarBusemann.Frozen.Local.RFIso
public import BipolarBusemann.Frozen.Local.RFIso_symm
public import BipolarBusemann.Frozen.Local.RFIso_trans
public import BipolarBusemann.Frozen.Local.RFMapOn_mapIso

/-!
# Ball from interior: radius-`r` balls agree under a local embedding (packet LL-B2, deliverable 2)

Pure finite combinatorics for the frozen carriers `RFMapOn`, `RFMapOn.Reach`, `RFMapOn.Keep`,
`RFMapOn.ball` and `ballCls`.

* `RFMapOn.cls_eq_of_iso`: isomorphic rooted flagged systems have the same class;
* `RFMapOn.Reach_mono`, `RFMapOn.Reach_rot_iff`: `Reach` is increasing and invariant under `rot`;
* `RFMapOn.Reach_image`: if `ι : D → D'` is compatible with `rot` on `A.Reach r`, with `edgeInv` and
  the root, then `A'.Reach j = ι '' A.Reach j` for all `j ≤ r`;
* `ballCls_eq_of_embed`: the **ball from interior** lemma.  If `ι` is injective on `A.Keep r` and
  commutes with `rot` on the darts of `A.Reach r` (the darts at vertices within distance `r`), with
  `edgeInv` there, and preserves the flags and the root, then `ballCls A' r = ballCls A r`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Ball

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem cls_eq_of_iso (X : RFMapOn D) (Y : RFMapOn D') (h : RFIso X Y) : X.cls = Y.cls :=
  Quotient.sound
    ⟨((X.mapIso (Fintype.equivFin _)).symm.trans (h.trans (Y.mapIso (Fintype.equivFin _))))⟩

theorem Reach_mono (A : RFMapOn D) {j r : ℕ} (h : j ≤ r) : A.Reach j ⊆ A.Reach r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    intro d hd
    exact Or.inl (ih hd)

theorem Reach_rot_iff (A : RFMapOn D) (s : ℕ) (d : D) : d ∈ A.Reach s ↔ A.rot d ∈ A.Reach s := by
  induction s generalizing d with
  | zero => simp [RFMapOn.Reach, Equiv.Perm.sameCycle_apply_right]
  | succ s ih =>
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq, Equiv.Perm.sameCycle_apply_right]
    rw [ih d]

theorem Reach_rot_pow (A : RFMapOn D) (s : ℕ) {d : D} (hd : d ∈ A.Reach s) (i : ℕ) :
    (A.rot ^ i) d ∈ A.Reach s := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (Reach_rot_iff A s _).1 ih

theorem root_mem_Reach (A : RFMapOn D) (s : ℕ) : A.root ∈ A.Reach s := by
  induction s with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ s ih => exact Or.inl ih

theorem mem_Reach_succ_self (A : RFMapOn D) {s : ℕ} {e : D} (he : e ∈ A.Reach s) :
    A.edgeInv e ∈ A.Reach (s + 1) :=
  Or.inr ⟨e, he, Equiv.Perm.SameCycle.refl _ _⟩

/-- Orbits correspond under a map commuting with `rot` on `A.Reach r`. -/
theorem sameCycle_image_iff (A : RFMapOn D) (A' : RFMapOn D') (r : ℕ) (ι : D → D')
    (hrot : ∀ d ∈ A.Reach r, ι (A.rot d) = A'.rot (ι d)) {d : D} (hd : d ∈ A.Reach r) {x' : D'} :
    A'.rot.SameCycle (ι d) x' ↔ ∃ y, A.rot.SameCycle d y ∧ ι y = x' := by
  have key : ∀ i : ℕ, ι ((A.rot ^ i) d) = (A'.rot ^ i) (ι d) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
        hrot _ (Reach_rot_pow A r hd i), ih]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    refine ⟨(A.rot ^ i) d, ⟨(i : ℤ), by simp [zpow_natCast]⟩, ?_⟩
    rw [key i, hi]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, -, hi⟩ := hy.exists_pow_eq'
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast, ← key i, hi]

/-- The `j`-th reach of `A'` is the image of the `j`-th reach of `A`, for `j ≤ r`. -/
theorem Reach_image (A : RFMapOn D) (A' : RFMapOn D') (r : ℕ) (ι : D → D')
    (hrot : ∀ d ∈ A.Reach r, ι (A.rot d) = A'.rot (ι d))
    (hinv : ∀ d ∈ A.Reach r, ι (A.edgeInv d) = A'.edgeInv (ι d))
    (hroot : ι A.root = A'.root) :
    ∀ j ≤ r, A'.Reach j = ι '' A.Reach j := by
  intro j
  induction j with
  | zero =>
    intro _
    ext x'
    simp only [RFMapOn.Reach, Set.mem_ofPred_eq, Set.mem_image]
    rw [← hroot, sameCycle_image_iff A A' r ι hrot (root_mem_Reach A r)]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    ext x'
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
    rw [ih']
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨e', ⟨e, he, rfl⟩, hx⟩)
      · exact ⟨y, Or.inl hy, rfl⟩
      · have heR : e ∈ A.Reach r := Reach_mono A (by omega) he
        have hed : A.edgeInv e ∈ A.Reach r :=
          Reach_mono A hj (mem_Reach_succ_self A he)
        rw [← hinv e heR] at hx
        obtain ⟨y, hy, rfl⟩ := (sameCycle_image_iff A A' r ι hrot hed).1 hx
        exact ⟨y, Or.inr ⟨e, he, hy⟩, rfl⟩
    · rintro ⟨y, (hy | ⟨e, he, hy⟩), rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · have heR : e ∈ A.Reach r := Reach_mono A (by omega) he
        have hed : A.edgeInv e ∈ A.Reach r :=
          Reach_mono A hj (mem_Reach_succ_self A he)
        refine Or.inr ⟨ι e, ⟨e, he, rfl⟩, ?_⟩
        rw [← hinv e heR]
        exact (sameCycle_image_iff A A' r ι hrot hed).2 ⟨y, hy, rfl⟩

/-- **Ball from interior** (deliverable 2).  Let `ι : D → D'` be injective on the darts of the
radius-`r` ball of `A`, commute with `rot` and `edgeInv` on the darts at vertices within distance `r`,
preserve the flags on the darts of the ball, and map the root to the root.  Then the radius-`r` ball
classes agree. -/
theorem ballCls_eq_of_embed (A : RFMapOn D) (A' : RFMapOn D') (r : ℕ) (ι : D → D')
    (hinj : Set.InjOn ι (A.Keep r))
    (hrot : ∀ d ∈ A.Reach r, ι (A.rot d) = A'.rot (ι d))
    (hinv : ∀ d ∈ A.Reach r, ι (A.edgeInv d) = A'.edgeInv (ι d))
    (hmiss : ∀ d ∈ A.Keep r, A'.missing (ι d) = A.missing d)
    (htail : ∀ d ∈ A.Keep r, A'.tail (ι d) = A.tail d)
    (hroot : ι A.root = A'.root) :
    ballCls A' r = ballCls A r := by
  classical
  have hR : A'.Reach r = ι '' A.Reach r := Reach_image A A' r ι hrot hinv hroot r le_rfl
  have hK : A'.Keep r = ι '' A.Keep r := by
    show A'.Reach r ∪ A'.edgeInv '' A'.Reach r = ι '' (A.Reach r ∪ A.edgeInv '' A.Reach r)
    rw [hR, Set.image_union, ← Set.image_comp, ← Set.image_comp]
    congr 1
    refine Set.image_congr fun d hd => ?_
    simp only [Function.comp]
    exact (hinv d hd).symm
  have hinvK : ∀ d ∈ A.Keep r, ι (A.edgeInv d) = A'.edgeInv (ι d) := by
    rintro d (hd | ⟨e, he, rfl⟩)
    · exact hinv d hd
    · rw [A.inv_invol, hinv e he, A'.inv_invol]
  have hmem : ∀ d : {d // d ∈ A.Keep r}, ι d.1 ∈ A'.Keep r := fun d => by
    rw [hK]; exact ⟨d.1, d.2, rfl⟩
  have hnotR : ∀ d : {d // d ∈ A.Keep r}, d.1 ∉ A.Reach r → ι d.1 ∉ A'.Reach r := by
    intro d hd hmemR
    rw [hR] at hmemR
    obtain ⟨d0, hd0, h0⟩ := hmemR
    have : d0 = d.1 := hinj (Or.inl hd0) d.2 h0
    exact hd (this ▸ hd0)
  let e : {d // d ∈ A.Keep r} ≃ {d // d ∈ A'.Keep r} :=
    Equiv.ofBijective (fun d => ⟨ι d.1, hmem d⟩)
      ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)),
       fun y => by
         have hy : y.1 ∈ ι '' A.Keep r := hK ▸ y.2
         obtain ⟨x, hx, hxy⟩ := hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have rotVal : ∀ {E : Type} [Fintype E] [DecidableEq E] (B : RFMapOn E) (d : {d // d ∈ B.Keep r}),
      ((B.ball r).rot d).1 = if d.1 ∈ B.Reach r then B.rot d.1 else d.1 := by
    intro E _ _ B d
    by_cases h : d.1 ∈ B.Reach r <;> simp [RFMapOn.ball, h]
  have iso : RFIso (A.ball r) (A'.ball r) :=
    { e := e
      edgeInv := fun d => Subtype.ext (hinvK d.1 d.2)
      rot := fun d => by
        apply Subtype.ext
        show ι ((A.ball r).rot d).1 = ((A'.ball r).rot (e d)).1
        rw [rotVal A d, rotVal A' (e d)]
        by_cases h : d.1 ∈ A.Reach r
        · have h' : (e d).1 ∈ A'.Reach r := by
            rw [hR]; exact ⟨d.1, h, rfl⟩
          simp only [h, h', ite_true]
          exact hrot _ h
        · have h2 : (e d).1 ∉ A'.Reach r := hnotR d h
          simp only [h, h2, ite_false]
          rfl
      missing := fun d => (hmiss d.1 d.2).symm
      tail := fun d => (htail d.1 d.2).symm
      root := Subtype.ext hroot }
  show (A'.ball r).cls = (A.ball r).cls
  exact (cls_eq_of_iso _ _ iso).symm

end Internal.LocalLimit.Ball

end BipolarBusemann

end
