module

public import Mathlib
public import BipolarBusemann.Internal.Transport.PartIso
public import BipolarBusemann.Internal.Section4.PlaneSubExists

/-!
# Restricting a mirror partial isomorphism to sub-maps (packet T3b)

* `reach_reroot`: the reach around another root is contained in a larger reach around the original root;
* `PartIso.restrict`: a partial isomorphism `PartIso (kRF s hs w).mirror (kRF S hS w') R ι` between two stage maps,
  which corresponds the edge sets `D`, `D'` (and the flag sets `X`, `X'`) on `Reach R`, restricts to a partial
  isomorphism `PartIso A.mirror A' r ι'` of the first-return restrictions `A`, `A'` (`KSub`) of the two stages:
  the mirror inverts the rotation, and the first return of the inverse rotation is the inverse of the first
  return.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball Internal.Quadrant Internal.Section4

/-- Rerooting: if `B` has the rotation and edge involution of `A` and its root lies in `A.Reach ρ`, then
`B.Reach j ⊆ A.Reach (ρ + j)`. -/
theorem reach_reroot {D : Type} [Fintype D] [DecidableEq D] {A B : RFMapOn D} (hrot : B.rot = A.rot)
    (hinv : B.edgeInv = A.edgeInv) {ρ : ℕ} (h : B.root ∈ A.Reach ρ) :
    ∀ j, B.Reach j ⊆ A.Reach (ρ + j) := by
  intro j
  induction j with
  | zero =>
    intro d hd
    obtain ⟨i, -, hi⟩ := (hd : B.rot.SameCycle B.root d).exists_pow_eq'
    rw [← hi, hrot]
    exact Reach_rot_pow A ρ h i
  | succ j ih =>
    intro d hd
    rcases hd with hd | ⟨e, he, hsc⟩
    · exact Or.inl (ih hd)
    · rw [hrot, hinv] at hsc
      exact Or.inr ⟨e, ih he, hsc⟩

/-- Iterating the window isomorphism: the forward rotation of the source is the inverse rotation of the target. -/
theorem PartIso.pow_rot_mirror {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} {R : ℕ} {ι : D → D'} (h : PartIso A.mirror B R ι) :
    ∀ (j : ℕ) (d : D), d ∈ A.Reach R → ι ((A.rot ^ j) d) = ((B.rot ^ j)⁻¹) (ι d) := by
  have h1 : ∀ d ∈ A.Reach R, ι (A.rot d) = B.rot⁻¹ (ι d) := by
    intro d hd
    have hd' : A.rot d ∈ A.Reach R := (Reach_rot_iff A R d).1 hd
    have := h.rot (A.rot d) (by rw [RFMapOn.Reach_mirror]; exact hd')
    have e : ι d = B.rot (ι (A.rot d)) := by
      have e0 : ι (A.mirror.rot (A.rot d)) = ι d := by
        change ι (A.rot⁻¹ (A.rot d)) = ι d
        simp
      rw [← e0]; exact this
    rw [e]; simp
  intro j
  induction j with
  | zero => intro d _; simp
  | succ j ih =>
    intro d hd
    rw [pow_succ, Equiv.Perm.mul_apply, ih _ ((Reach_rot_iff A R d).1 hd), h1 d hd, pow_succ' B.rot j, mul_inv_rev]
    rfl

/-- **Restriction of a window partial isomorphism to sub-maps.**  Let
`h : PartIso (kRF s hs w).mirror (kRF S hS w') R ι` be a partial isomorphism between two stage maps, and let `A`,
`A'` be the restrictions (first-return rotation) of the maps of `s`, `S` to the edge sets `D`, `D'` with the flag
sets `X`, `X'`, rooted at the darts `ρ0`, `ρ0'`.  If `ι` carries `ρ0` to `ρ0'`, the dart `ρ0` is within
distance `ρ` of `w`, `ρ + r ≤ R`, and `ι` corresponds `D` with `D'` and `X` with `X'` on `Reach R`, then
`A.mirror` and `A'` are partially isomorphic of radius `r`. -/
theorem PartIso.restrict {s S : KState} (hs : Good s) (hS : Good S) {w : Fin (2 * s.E.length)}
    {w' : Fin (2 * S.E.length)} {R : ℕ} {ι : Fin (2 * s.E.length) → Fin (2 * S.E.length)}
    (h : PartIso (kRF s hs w).mirror (kRF S hS w') R ι)
    {D X D' X' : Set ℕ} {ρ0 ρ0' N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (K : KSub s D X ρ0 A) (K' : KSub S D' X' ρ0' A')
    (hρ0 : ρ0 < 2 * s.E.length) (hρ0' : ρ0' < 2 * S.E.length)
    {ρ r : ℕ} (hρ : (⟨ρ0, hρ0⟩ : Fin (2 * s.E.length)) ∈ (kRF s hs w).Reach ρ) (hR : ρ + r ≤ R)
    (hroot : ι ⟨ρ0, hρ0⟩ = ⟨ρ0', hρ0'⟩)
    (hD : ∀ d ∈ (kRF s hs w).Reach R, (d.1 / 2 ∈ D ↔ (ι d).1 / 2 ∈ D'))
    (hX : ∀ d ∈ (kRF s hs w).Reach R, (d.1 / 2 ∈ X ↔ (ι d).1 / 2 ∈ X')) :
    ∃ ι' : Fin N → Fin N', PartIso A.mirror A' r ι' := by
  classical
  let A0 := kRF s hs w
  let B0 := kRF S hS w'
  let f : Fin N → Fin (2 * s.E.length) := fun x => ⟨(K.e x).1, (K.e x).2.1⟩
  have hreach : ∀ x ∈ A.Reach r, f x ∈ A0.Reach R := by
    intro x hx
    have h1 := ksub_reach_sub_kRF hs K hρ0 r x hx
    have h2 := reach_reroot (A := A0) (B := kRF s hs ⟨ρ0, hρ0⟩) rfl rfl hρ r h1
    exact Reach_mono A0 hR h2
  have finv : ∀ x, A0.edgeInv (f x) = f (A.edgeInv x) := by
    intro x
    apply Fin.ext
    change (f x).1 ^^^ 1 = (K.e (A.edgeInv x)).1
    rw [K.edgeInv]
  have hkeep : ∀ x ∈ A.Keep r, ∃ y ∈ A.Reach r, f x = f y ∨ f x = A0.edgeInv (f y) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr (finv y).symm⟩
  have hfK : ∀ x ∈ A.Keep r, f x ∈ A0.Keep R := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hkeep x hx
    rcases hxy with e | e
    · rw [e]; exact Or.inl (hreach y hy)
    · exact Or.inr ⟨f y, hreach y hy, e.symm⟩
  have hinvι : ∀ y ∈ A.Reach r, ι (A0.edgeInv (f y)) = B0.edgeInv (ι (f y)) := by
    intro y hy
    exact h.inv (f y) (by rw [RFMapOn.Reach_mirror]; exact hreach y hy)
  -- the edge ids of the Keep darts
  have hιk : ∀ x ∈ A.Keep r, ∃ y ∈ A.Reach r, (ι (f x)).1 / 2 = (ι (f y)).1 / 2 ∧
      (f x).1 / 2 = (f y).1 / 2 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hkeep x hx
    refine ⟨y, hy, ?_⟩
    rcases hxy with e | e
    · rw [e]; exact ⟨rfl, rfl⟩
    · rw [e, hinvι y hy]
      exact ⟨by change ((ι (f y)).1 ^^^ 1) / 2 = _; rw [xor1_div],
        by change ((f y).1 ^^^ 1) / 2 = _; rw [xor1_div]⟩
  have hmem : ∀ x ∈ A.Keep r, (ι (f x)).1 < 2 * S.E.length ∧ (ι (f x)).1 / 2 ∈ D' := by
    intro x hx
    obtain ⟨y, hy, e1, e2⟩ := hιk x hx
    refine ⟨(ι (f x)).2, ?_⟩
    rw [e1]
    refine (hD (f y) (hreach y hy)).1 ?_
    rw [← e2]
    exact (K.e x).2.2
  let ι' : Fin N → Fin N' := fun x =>
    if hx : x ∈ A.Keep r then K'.e.symm ⟨(ι (f x)).1, hmem x hx⟩ else A'.root
  have hιv : ∀ x ∈ A.Keep r, (K'.e (ι' x)).1 = (ι (f x)).1 := by
    intro x hx
    simp [ι', hx]
  have hmiss : ∀ x ∈ A.Keep r, A'.missing (ι' x) = A.missing x := by
    intro x hx
    obtain ⟨y, hy, e1, e2⟩ := hιk x hx
    have hdl : (K.e x).1 < 2 * s.E.length := (K.e x).2.1
    have hdl' : (ι (f x)).1 < 2 * S.E.length := (ι (f x)).2
    have m1 := K.missing x
    have m2 := K'.missing (ι' x)
    rw [hιv x hx] at m2
    have hXi : (K.e x).1 / 2 ∈ X ↔ (ι (f x)).1 / 2 ∈ X' := by
      have := hX (f y) (hreach y hy)
      change (f x).1 / 2 ∈ X ↔ (ι (f x)).1 / 2 ∈ X'
      rw [e1, e2]
      exact this
    have hmw : (S.edge ((ι (f x)).1 / 2)).missing = (s.edge ((f x).1 / 2)).missing :=
      h.miss (f x) (by rw [RFMapOn.Keep_mirror]; exact hfK x hx)
    rw [edge_missing_iff hdl] at m1
    rw [edge_missing_iff hdl'] at m2
    have hiff : A'.missing (ι' x) = true ↔ A.missing x = true := by
      rw [m2, m1, hXi]
      change _ ∨ (S.edge ((ι (f x)).1 / 2)).missing = true ↔ _ ∨ (s.edge ((f x).1 / 2)).missing = true
      rw [hmw]
    exact Bool.eq_iff_iff.2 hiff
  refine ⟨ι', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    intro x hx y hy hxy
    rw [RFMapOn.Keep_mirror] at hx hy
    have h1 : (ι (f x)).1 = (ι (f y)).1 := by rw [← hιv x hx, ← hιv y hy, hxy]
    have h2 : ι (f x) = ι (f y) := Fin.ext h1
    have h3 : f x = f y :=
      h.inj (by rw [RFMapOn.Keep_mirror]; exact hfK x hx) (by rw [RFMapOn.Keep_mirror]; exact hfK y hy) h2
    apply K.e.injective
    exact Subtype.ext (congrArg Fin.val h3)
  · -- rotation
    intro x hx
    rw [RFMapOn.Reach_mirror] at hx
    change ι' (A.rot⁻¹ x) = A'.rot (ι' x)
    set y := A.rot⁻¹ x with hy
    have hxy : A.rot y = x := by simp [hy]
    have hyr : y ∈ A.Reach r := (Reach_rot_iff A r y).2 (by rw [hxy]; exact hx)
    have hxK : x ∈ A.Keep r := Or.inl hx
    have hyK : y ∈ A.Keep r := Or.inl hyr
    obtain ⟨m, hm, hr1, hmin1⟩ := K.rot y
    rw [hxy] at hr1
    have hit : (A0.rot ^ m) (f y) = f x := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Fin.ext (Option.some.inj ((rotIter_kRF hs w m (f y)).symm.trans hr1))
    obtain ⟨m', hm', hr2, hmin2⟩ := K'.rot (ι' x)
    rw [hιv x hxK] at hr2 hmin2
    set u' := K'.e (A'.rot (ι' x)) with hu'
    have hr2' : (B0.rot ^ m') (ι (f x)) = ⟨u'.1, u'.2.1⟩ := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Fin.ext (Option.some.inj ((rotIter_kRF hS w' m' (ι (f x))).symm.trans hr2))
    -- the correspondence of the orbit
    have hRy : ∀ j : ℕ, (A0.rot ^ j) (f y) ∈ A0.Reach R := fun j =>
      Reach_rot_pow A0 R (hreach y hyr) j
    have hcorr : ∀ j : ℕ, j ≤ m → (B0.rot ^ j) (ι (f x)) = ι ((A0.rot ^ (m - j)) (f y)) := by
      intro j hj
      have hz := hRy (m - j)
      have e1 : (A0.rot ^ j) ((A0.rot ^ (m - j)) (f y)) = f x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hj, hit]
      have e2 := h.pow_rot_mirror j _ hz
      rw [e1] at e2
      rw [e2]
      exact Equiv.apply_symm_apply _ _
    have hDm : (ι (f y)).1 / 2 ∈ D' := (hD (f y) (hreach y hyr)).1 (K.e y).2.2
    have hiS : ∀ (j : ℕ) (u : Fin (2 * S.E.length)), S.rotIter? j u.1 = some ((B0.rot ^ j) u).1 := by
      intro j u; rw [rotIter_kRF hS w' j u, Equiv.Perm.iterate_eq_pow]
    have his : ∀ (j : ℕ) (u : Fin (2 * s.E.length)), s.rotIter? j u.1 = some ((A0.rot ^ j) u).1 := by
      intro j u; rw [rotIter_kRF hs w j u, Equiv.Perm.iterate_eq_pow]
    have hu'D : u'.1 / 2 ∈ D' := u'.2.2
    have hmm : m' ≤ m := by
      by_contra hlt
      replace hlt := not_le.1 hlt
      have e := hcorr m le_rfl
      simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at e
      refine hmin2 m hm hlt (ι (f y)).1 ?_ ⟨(ι (f y)).2, hDm⟩
      rw [hiS, e]
    have hmm' : m = m' := by
      by_contra hne
      have hlt : m' < m := lt_of_le_of_ne hmm (Ne.symm hne)
      have e := hcorr m' hlt.le
      have hz := hRy (m - m')
      have e3 : (ι ((A0.rot ^ (m - m')) (f y))).1 = u'.1 := by
        rw [← e, hr2']
      have hzD : ((A0.rot ^ (m - m')) (f y)).1 / 2 ∈ D :=
        (hD _ hz).2 (by rw [e3]; exact hu'D)
      refine hmin1 (m - m') (by omega) (by omega) ((A0.rot ^ (m - m')) (f y)).1 (his (m - m') (f y))
        ⟨((A0.rot ^ (m - m')) (f y)).2, hzD⟩
    subst hmm'
    have e := hcorr m le_rfl
    simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at e
    apply K'.e.injective
    apply Subtype.ext
    rw [hιv y hyK]
    have := congrArg Fin.val (hr2'.symm.trans e)
    exact this.symm
  · -- edge involution
    intro x hx
    rw [RFMapOn.Reach_mirror] at hx
    have hxK : x ∈ A.Keep r := Or.inl hx
    have hxiK : A.edgeInv x ∈ A.Keep r := Or.inr ⟨x, hx, rfl⟩
    apply K'.e.injective
    apply Subtype.ext
    show (K'.e (ι' (A.edgeInv x))).1 = (K'.e (A'.edgeInv (ι' x))).1
    rw [hιv _ hxiK, K'.edgeInv, hιv _ hxK, ← finv x]
    have := hinvι x hx
    rw [this]
    rfl
  · intro x hx
    rw [RFMapOn.Keep_mirror] at hx
    exact hmiss x hx
  · -- tail
    intro x hx
    rw [RFMapOn.Keep_mirror] at hx
    have hdl : (K.e x).1 < 2 * s.E.length := (K.e x).2.1
    have hdl' : (ι (f x)).1 < 2 * S.E.length := (ι (f x)).2
    have hmw : (S.edge ((ι (f x)).1 / 2)).missing = (s.edge ((f x).1 / 2)).missing :=
      h.miss (f x) (by rw [RFMapOn.Keep_mirror]; exact hfK x hx)
    have htl := h.tail (f x) (by rw [RFMapOn.Keep_mirror]; exact hfK x hx)
    change decide ((ι (f x)).1 % 2 = 0 ∧ (S.edge ((ι (f x)).1 / 2)).missing = false) =
      decide ((f x).1 % 2 = 0 ∧ (s.edge ((f x).1 / 2)).missing = false) at htl
    have k1 := K.tail x
    have k2 := K'.tail (ι' x)
    rw [hιv x hx] at k2
    have m1 := K.missing x
    rw [edge_missing_iff hdl] at m1
    rw [hmiss x hx] at k2
    change A'.tail (ι' x) = A.tail x
    cases ha : A.missing x
    · have hs0 : (s.edge ((f x).1 / 2)).missing = false := by
        by_contra hne
        have : (s.edge ((f x).1 / 2)).missing = true := by simpa using hne
        have := m1.2 (Or.inr this)
        simp [ha] at this
      rw [hmw, hs0] at htl
      rw [ha] at k1 k2
      simp only [and_true, decide_eq_decide] at htl
      apply Bool.eq_iff_iff.2
      rw [k1, k2]
      simp only [and_true]
      exact ⟨fun h2 => htl.1 h2, fun h2 => htl.2 h2⟩
    · rw [ha] at k1 k2
      have e1 : A.tail x = false := by
        by_contra hne
        have := (k1.1 (by simpa using hne)).2
        simp at this
      have e2 : A'.tail (ι' x) = false := by
        by_contra hne
        have := (k2.1 (by simpa using hne)).2
        simp at this
      rw [e1, e2]
  · -- root
    have hrK : A.root ∈ A.Keep r := Or.inl (root_mem_Reach A r)
    apply K'.e.injective
    apply Subtype.ext
    show (K'.e (ι' A.root)).1 = (K'.e A'.root).1
    rw [hιv _ hrK, K'.root]
    have : f A.root = ⟨ρ0, hρ0⟩ := Fin.ext K.root
    rw [this, hroot]

end BipolarBusemann

end
