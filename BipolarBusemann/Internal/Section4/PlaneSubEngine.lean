module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop41LawBall
public import BipolarBusemann.Internal.Infinite.LocalOut

/-!
# Ball from interior for restrictions (packet BH2)

`ballCls_ksub_eq_of_loc`: the sub-map version of `ballCls_kRF_eq_of_loc`.  Let `Loc s S π ψ` be a local
embedding of stages, and let `A`, `A'` be the restrictions of the maps of `s`, `S` to the edge sets `D`, `D'`
(with the edges `X`, `X'` flagged missing).  If every dart of `A.Reach r` is at a vertex off the outer cycle
of `s`, the edge sets correspond under `π` on present edges, and the roots correspond, then the radius-`r`
ball classes of `A` and `A'` agree.  The first-return rotation of the restriction is computed at an
interior vertex from the transported rotation (`leftNb_transport`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- The rotation orbit of a dart at an interior vertex is transported by a local embedding. -/
theorem rotIter_pD_of_loc {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {d : ℕ} (hd : d < 2 * s.E.length) (hv : IntV s (s.vt d)) :
    ∀ j, S.rotIter? j (pD π d) = (s.rotIter? j d).map (pD π) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [KState.rotIter?, ih]
    cases hj : s.rotIter? j d with
    | none => rfl
    | some z =>
      obtain ⟨hzl, hzv⟩ := rotIter_vt hs j d hd z hj
      have hno : z ∉ s.outerCycle := hv.not_outer hzv
      simp only [Option.map_some, Option.bind_some]
      exact leftNb_transport hs hS h hzl hno

theorem ballCls_ksub_eq_of_loc {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {D X D' X' : Set ℕ} {r0 r0' N N' : ℕ}
    {A : RFMap N} {A' : RFMap N'} (K : KSub s D X r0 A) (K' : KSub S D' X' r0' A')
    (hroot : r0' = pD π r0) (r : ℕ)
    (hint : ∀ x ∈ A.Reach r, IntV s (s.vt (K.e x).1))
    (hD : ∀ e, e < s.E.length → (s.edge e).missing = false → (e ∈ D ↔ π e ∈ D'))
    (hX : ∀ e, e < s.E.length → (s.edge e).missing = false → (e ∈ X ↔ π e ∈ X')) :
    ballCls A' r = ballCls A r := by
  classical
  -- every dart of `Keep r` lies on a present edge of `s`, which belongs to `D`, and the image to `D'`
  have keyKeep : ∀ x ∈ A.Keep r, ∃ y ∈ A.Reach r, (K.e x).1 / 2 = (K.e y).1 / 2 := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, by rw [K.edgeInv, xor1_div]⟩
  have hpres : ∀ x ∈ A.Keep r, (s.edge ((K.e x).1 / 2)).missing = false := by
    intro x hx
    obtain ⟨y, hy, he⟩ := keyKeep x hx
    rw [he]
    exact (hint y hy).present hs rfl (K.e y).2.1
  have hmem : ∀ x ∈ A.Keep r, pD π (K.e x).1 < 2 * S.E.length ∧ pD π (K.e x).1 / 2 ∈ D' := by
    intro x hx
    refine ⟨pD_lt h.lt (K.e x).2.1, ?_⟩
    rw [pD_div]
    exact (hD _ (by have := (K.e x).2.1; omega) (hpres x hx)).1 (K.e x).2.2
  let ι : Fin N → Fin N' := fun x =>
    if hx : x ∈ A.Keep r then K'.e.symm ⟨pD π (K.e x).1, hmem x hx⟩ else A'.root
  have hιv : ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = pD π (K.e x).1 := by
    intro x hx
    simp [ι, hx]
  have hιinj : ∀ x ∈ A.Keep r, ∀ y ∈ A.Keep r, ι x = ι y → x = y := by
    intro x hx y hy hxy
    have h1 : pD π (K.e x).1 = pD π (K.e y).1 := by rw [← hιv x hx, ← hιv y hy, hxy]
    have h2 := pD_mod π (K.e x).1
    have h3 := pD_mod π (K.e y).1
    have h4 : π ((K.e x).1 / 2) = π ((K.e y).1 / 2) := by
      rw [← pD_div π (K.e x).1, ← pD_div π (K.e y).1, h1]
    have h5 := hinj _ _ (by have := (K.e x).2.1; omega) (by have := (K.e y).2.1; omega)
      (hpres x hx) (hpres y hy) h4
    apply K.e.injective
    apply Subtype.ext
    rw [h1] at h2
    omega
  have hrotKeep : ∀ x ∈ A.Reach r, A.rot x ∈ A.Reach r := fun x hx =>
    (Reach_rot_iff A r x).1 hx
  have hrot : ∀ x ∈ A.Reach r, ι (A.rot x) = A'.rot (ι x) := by
    intro x hx
    have hxK : x ∈ A.Keep r := Or.inl hx
    have hrxK : A.rot x ∈ A.Keep r := Or.inl (hrotKeep x hx)
    have hv := hint x hx
    set d := (K.e x).1 with hd
    have hdl : d < 2 * s.E.length := (K.e x).2.1
    obtain ⟨m, hm, hr1, hmin1⟩ := K.rot x
    have hιx := hιv x hxK
    obtain ⟨m', hm', hr2, hmin2⟩ := K'.rot (ι x)
    rw [hιx] at hr2 hmin2
    have horb := rotIter_pD_of_loc hs hS h hdl hv
    have hy2l := (K'.e (A'.rot (ι x))).2.1
    have hy2D := (K'.e (A'.rot (ι x))).2.2
    have hy1l : (K.e (A.rot x)).1 < 2 * s.E.length := (K.e (A.rot x)).2.1
    have hy1D : (K.e (A.rot x)).1 / 2 ∈ D := (K.e (A.rot x)).2.2
    have hmeq : m = m' := by
      rcases lt_trichotomy m m' with hlt | heq | hgt
      · exfalso
        have h1 : S.rotIter? m (pD π d) = some (pD π (K.e (A.rot x)).1) := by
          rw [horb, hr1]; rfl
        refine hmin2 m hm hlt _ h1 ⟨pD_lt h.lt hy1l, ?_⟩
        rw [pD_div]
        have hv1 := (rotIter_vt hs m d hdl _ hr1).2
        exact (hD _ (by omega) (hv.present hs hv1 hy1l)).1 hy1D
      · exact heq
      · exfalso
        rw [horb] at hr2
        cases hj : s.rotIter? m' d with
        | none => rw [hj] at hr2; simp at hr2
        | some y =>
          rw [hj] at hr2
          simp only [Option.map_some, Option.some.injEq] at hr2
          obtain ⟨hyl, hyv⟩ := rotIter_vt hs m' d hdl y hj
          refine hmin1 m' hm' hgt y hj ⟨hyl, ?_⟩
          have hyD' : π (y / 2) ∈ D' := by
            rw [← pD_div π y, hr2]; exact hy2D
          have hpy : (s.edge (y / 2)).missing = false :=
            hv.present hs hyv hyl
          exact (hD _ (by omega) hpy).2 hyD'
    subst hmeq
    have h1 : S.rotIter? m (pD π d) = some (pD π (K.e (A.rot x)).1) := by
      rw [horb, hr1]; rfl
    have h2 : (K'.e (A'.rot (ι x))).1 = pD π (K.e (A.rot x)).1 := by
      rw [h1] at hr2
      exact (Option.some.inj hr2).symm
    apply K'.e.injective
    apply Subtype.ext
    rw [hιv _ hrxK, h2]
  have hinv : ∀ x ∈ A.Reach r, ι (A.edgeInv x) = A'.edgeInv (ι x) := by
    intro x hx
    have hxK : x ∈ A.Keep r := Or.inl hx
    have hxiK : A.edgeInv x ∈ A.Keep r := Or.inr ⟨x, hx, rfl⟩
    apply K'.e.injective
    apply Subtype.ext
    rw [hιv _ hxiK, K.edgeInv, pD_xor1, K'.edgeInv, hιv _ hxK]
  have hmissι : ∀ x ∈ A.Keep r, A'.missing (ι x) = A.missing x := by
    intro x hx
    have hdl := (K.e x).2.1
    have hp := hpres x hx
    have hpS : (S.edge (π ((K.e x).1 / 2))).missing = false :=
      h.pres _ (by omega) hp
    have e1 := K.missing x
    have e2 := K'.missing (ι x)
    rw [hιv x hx] at e2
    have hs1 : (s.E[(K.e x).1 / 2]?).map ERec.missing = some true ↔ False := by
      rw [edge_missing_iff hdl, hp]; simp
    have hs2 : (S.E[pD π (K.e x).1 / 2]?).map ERec.missing = some true ↔ False := by
      rw [edge_missing_iff (pD_lt h.lt hdl), pD_div, hpS]; simp
    rw [hs1, or_false] at e1
    rw [hs2, or_false, pD_div] at e2
    have hxx := hX _ (by omega) hp
    have hiff : A'.missing (ι x) = true ↔ A.missing x = true := by rw [e2, e1, hxx]
    exact Bool.eq_iff_iff.2 hiff
  have htail : ∀ x ∈ A.Keep r, A'.tail (ι x) = A.tail x := by
    intro x hx
    have e1 := K.tail x
    have e2 := K'.tail (ι x)
    rw [hιv x hx, pD_mod, hmissι x hx] at e2
    cases ha : A'.tail (ι x) <;> cases hb : A.tail x <;> simp_all
  refine ballCls_eq_of_embed A A' r ι (fun a ha b hb hab => hιinj a ha b hb hab) hrot hinv
    hmissι htail ?_
  have hrK : A.root ∈ A.Keep r := Or.inl (root_mem_Reach A r)
  apply K'.e.injective
  apply Subtype.ext
  rw [hιv _ hrK, K'.root, K.root, hroot]

end BipolarBusemann.Internal.Section4

end
