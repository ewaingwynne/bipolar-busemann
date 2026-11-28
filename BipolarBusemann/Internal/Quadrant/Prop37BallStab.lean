/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37LocFin
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Frozen.KMSW.KSub

/-!
# Prop 3.7, ball comparison for restrictions of stages (packet G6b; G3)

Pure combinatorics of `KSub` witnesses.

* `rotIter_vt`: the rotation orbit of a dart stays at its vertex;
* `ksub_rot_vt`, `ksub_inv_vt`: vertex bookkeeping for `KSub` witnesses;
* `ksub_ball_eq`: **ball comparison.**  Let `A1`, `A2` be restrictions of the stages `s1`, `s2` to the
  edge sets `D1 ⊆ D2` with the same root.  If the radius-`r` ball of `A1` lies at vertices of a set
  `V` where the rotation of `s1`, `s2` agree, all `D2`-darts at `V` are `D1`-darts of `s1`, and the
  flags agree, then the radius-`r` balls of `A1` and `A2` have the same class.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Ball

theorem rotIter_vt {s : KState} (hs : KState.Good s) :
    ∀ (j d : ℕ), d < 2 * s.E.length → ∀ y, s.rotIter? j d = some y →
      y < 2 * s.E.length ∧ s.vt y = s.vt d := by
  intro j
  induction j with
  | zero =>
    intro d hd y h
    simp only [KState.rotIter?, Option.some.injEq] at h
    subst h; exact ⟨hd, rfl⟩
  | succ j ih =>
    intro d hd y h
    simp only [KState.rotIter?, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    obtain ⟨hzl, hzv⟩ := ih d hd z hz
    have h1 := KState.leftNb_eq_rot hs ⟨z, hzl⟩
    rw [hy] at h1
    have h2 : y = ((KState.kmapCM s hs).rot ⟨z, hzl⟩).1 := Option.some.inj h1
    have h3 := KState.Good.vt_sameCycle hs
      (Equiv.Perm.SameCycle.symm (Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.SameCycle.refl (KState.kmapCM s hs).rot ⟨z, hzl⟩)) :
        (KState.kmapCM s hs).rot.SameCycle ((KState.kmapCM s hs).rot ⟨z, hzl⟩) ⟨z, hzl⟩)
    exact ⟨h2 ▸ ((KState.kmapCM s hs).rot ⟨z, hzl⟩).2, by rw [h2, h3]; exact hzv⟩

section KSubLemmas

variable {s : KState} {N : ℕ} {D Xm : Set ℕ} {r0 : ℕ} {A : RFMap N}

theorem ksub_rot_vt (hs : KState.Good s) (K : KSub s D Xm r0 A) (x : Fin N) :
    s.vt (K.e (A.rot x)).1 = s.vt (K.e x).1 := by
  obtain ⟨m, -, hm, -⟩ := K.rot x
  exact (rotIter_vt hs m _ (K.e x).2.1 _ hm).2

theorem ksub_inv_vt (K : KSub s D Xm r0 A) (x : Fin N) :
    s.vt (K.e (A.edgeInv x)).1 = s.en (K.e x).1 := by
  rw [K.edgeInv, KState.vt_xor1]

theorem ksub_sameCycle_vt (hs : KState.Good s) (K : KSub s D Xm r0 A) {x y : Fin N}
    (h : A.rot.SameCycle x y) : s.vt (K.e y).1 = s.vt (K.e x).1 := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  rw [← hi]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ksub_rot_vt hs K, ih]

end KSubLemmas

section Compare

variable {s1 s2 : KState} {N1 N2 : ℕ} {D1 D2 : Set ℕ} {r0 : ℕ} {A1 : RFMap N1} {A2 : RFMap N2}

/-- **Ball comparison for restrictions.** -/
theorem ksub_ball_eq (hs1 : KState.Good s1) (hs2 : KState.Good s2)
    (K1 : KSub s1 D1 ∅ r0 A1) (K2 : KSub s2 D2 ∅ r0 A2) (hD : D1 ⊆ D2)
    (hE : s1.E.length ≤ s2.E.length) (r : ℕ) (V : ℕ → Prop)
    (hV : ∀ x ∈ A1.Reach r, V (s1.vt (K1.e x).1))
    (hvt : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → s2.vt d = s1.vt d)
    (hleft : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → s2.leftNb d = s1.leftNb d)
    (hdarts : ∀ y, y < 2 * s2.E.length → V (s2.vt y) → y / 2 ∈ D2 →
      y < 2 * s1.E.length ∧ y / 2 ∈ D1)
    (hmiss : ∀ d, d < 2 * s1.E.length → V (s1.vt d) →
      ((s2.E[d / 2]?).map ERec.missing = some true ↔ (s1.E[d / 2]?).map ERec.missing = some true)) :
    ballCls A2 r = ballCls A1 r := by
  have hmemι : ∀ x : Fin N1, (K1.e x).1 < 2 * s2.E.length ∧ (K1.e x).1 / 2 ∈ D2 := fun x =>
    ⟨by have := (K1.e x).2.1; omega, hD (K1.e x).2.2⟩
  let ι : Fin N1 → Fin N2 := fun x => K2.e.symm ⟨(K1.e x).1, hmemι x⟩
  have hιv : ∀ x, (K2.e (ι x)).1 = (K1.e x).1 := fun x => by simp [ι]
  have hinj : Function.Injective ι := by
    intro a b h
    apply K1.e.injective
    apply Subtype.ext
    rw [← hιv a, ← hιv b, h]
  -- the orbit of a dart under `s2` coincides with that under `s1` at `V`
  have horb : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → ∀ j,
      s2.rotIter? j d = s1.rotIter? j d := by
    intro d hd hVd j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [KState.rotIter?, ih]
      cases hj : s1.rotIter? j d with
      | none => rfl
      | some z =>
        obtain ⟨hzl, hzv⟩ := rotIter_vt hs1 j d hd z hj
        simp only [Option.bind_some]
        exact hleft z hzl (by rw [hzv]; exact hVd)
  have hrotι : ∀ x ∈ A1.Reach r, ι (A1.rot x) = A2.rot (ι x) := by
    intro x hx
    have hVx := hV x hx
    set d := (K1.e x).1 with hd
    have hdl : d < 2 * s1.E.length := (K1.e x).2.1
    obtain ⟨m1, hm1, hr1, hmin1⟩ := K1.rot x
    obtain ⟨m2, hm2, hr2, hmin2⟩ := K2.rot (ι x)
    rw [hιv] at hr2 hmin2
    have hy1l : (K1.e (A1.rot x)).1 < 2 * s1.E.length := (K1.e (A1.rot x)).2.1
    have hy1D : (K1.e (A1.rot x)).1 / 2 ∈ D1 := (K1.e (A1.rot x)).2.2
    have hy2l := (K2.e (A2.rot (ι x))).2.1
    have hy2D := (K2.e (A2.rot (ι x))).2.2
    have hm : m1 = m2 := by
      rcases lt_trichotomy m1 m2 with h | h | h
      · exfalso
        have : s2.rotIter? m1 d = some (K1.e (A1.rot x)).1 := by rw [horb d hdl hVx]; exact hr1
        exact hmin2 m1 hm1 h _ this ⟨by omega, hD hy1D⟩
      · exact h
      · exfalso
        have h2 : s1.rotIter? m2 d = some (K2.e (A2.rot (ι x))).1 := by
          rw [← horb d hdl hVx]; exact hr2
        obtain ⟨hl, hv⟩ := rotIter_vt hs1 m2 d hdl _ h2
        have hv2 : V (s2.vt (K2.e (A2.rot (ι x))).1) := by
          rw [hvt _ hl (by rw [hv]; exact hVx), hv]; exact hVx
        obtain ⟨hl', hD'⟩ := hdarts _ hy2l hv2 hy2D
        exact hmin1 m2 hm2 h _ h2 ⟨hl', hD'⟩
    subst hm
    have : (K1.e (A1.rot x)).1 = (K2.e (A2.rot (ι x))).1 := by
      rw [horb d hdl hVx] at hr2
      rw [hr1] at hr2
      exact Option.some.inj hr2
    apply K2.e.injective
    apply Subtype.ext
    rw [hιv]; exact this
  have hinvι : ∀ x : Fin N1, ι (A1.edgeInv x) = A2.edgeInv (ι x) := by
    intro x
    apply K2.e.injective
    apply Subtype.ext
    rw [hιv, K1.edgeInv, K2.edgeInv, hιv]
  have hmissι : ∀ x ∈ A1.Keep r, A2.missing (ι x) = A1.missing x := by
    intro x hx
    have key : ∀ y ∈ A1.Reach r, A2.missing (ι y) = A1.missing y := by
      intro y hy
      have hdl : (K1.e y).1 < 2 * s1.E.length := (K1.e y).2.1
      have h1 := hmiss _ hdl (hV y hy)
      have e2 := K2.missing (ι y)
      have e1 := K1.missing y
      rw [hιv] at e2
      simp only [Set.mem_empty_iff_false, false_or] at e1 e2
      have := h1.trans e1.symm
      cases ha : A2.missing (ι y) <;> cases hb : A1.missing y <;> simp_all
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact key x hx
    · have := key y hy
      have e1 := (A1.missing_inv y)
      have e2 := (A2.missing_inv (ι y))
      rw [← hinvι y] at e2
      rw [← e1, ← e2]; exact this
  have htailι : ∀ x ∈ A1.Keep r, A2.tail (ι x) = A1.tail x := by
    intro x hx
    have e1 := K1.tail x
    have e2 := K2.tail (ι x)
    rw [hιv, hmissι x hx] at e2
    cases ha : A2.tail (ι x) <;> cases hb : A1.tail x <;> simp_all
  refine ballCls_eq_of_embed A1 A2 r ι (fun a _ b _ h => hinj h) hrotι
    (fun d _ => hinvι d) hmissι htailι ?_
  apply K2.e.injective
  apply Subtype.ext
  rw [hιv, K1.root, K2.root]

end Compare

end BipolarBusemann.Internal.Quadrant

end
