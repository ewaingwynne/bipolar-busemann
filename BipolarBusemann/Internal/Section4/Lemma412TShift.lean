module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotBall
public import BipolarBusemann.Internal.Section4.RigidTkBasic

/-!
# `HGReindex` (packet T6bF-2), part S1: restricted partial isomorphisms from stage embeddings

`restrPartIso_of_embV`: the `RestrPartIso` form of `ballCls_ksub_eq_of_embV` (`PlaneRotBall`).  An embedding
`EmbV s S π ψ` of a stage `s` into a stage `S` that is the identity on the frozen vertices `V` (and corresponds the
edge sets `D`, `D'` there) gives, for every radius `r` whose reach consists of frozen vertices, a `RestrPartIso` of
radius `r` between the restrictions to `D`, `D'` whose dart map is the edge dictionary `pD π`.  Together with
`ofRel_ksubDM_congr` this transfers the class of a finite sub-map along the shift of the stages.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

theorem restrPartIso_of_embV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (h : EmbV s S π ψ) {D X D' X' : Set ℕ} {r0 r0' N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (K : KSub s D X r0 A) (K' : KSub S D' X' r0' A') (hroot : r0' = pD π r0) (r : ℕ)
    (V : ℕ → Prop) (hV : ∀ x ∈ A.Reach r, V (s.vt (K.e x).1))
    (hD : ∀ e, e < s.E.length → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) →
      (e ∈ D ↔ π e ∈ D'))
    (hD2 : ∀ e', e' < S.E.length → e' ∈ D' →
      (∃ d', d' < 2 * S.E.length ∧ d' / 2 = e' ∧ ∃ w, V w ∧ S.vt d' = ψ w) →
      ∃ e, e < s.E.length ∧ e' = π e)
    (hflag : ∀ e, e < s.E.length → e ∈ D → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) →
      ((e ∈ X ∨ (s.E[e]?.map ERec.missing) = some true) ↔
        (π e ∈ X' ∨ (S.E[π e]?.map ERec.missing) = some true))) :
    RestrPartIso r s S D X D' X' r0 r0' (pD π) := by
  classical
  -- every dart of `Keep r` lies on an edge with a dart in `Reach r`
  have keyKeep : ∀ x ∈ A.Keep r, ∃ y ∈ A.Reach r, (K.e x).1 / 2 = (K.e y).1 / 2 := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, by rw [K.edgeInv, xor1_div]⟩
  have hinc : ∀ x ∈ A.Keep r, ∃ d, d < 2 * s.E.length ∧ d / 2 = (K.e x).1 / 2 ∧ V (s.vt d) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := keyKeep x hx
    exact ⟨(K.e y).1, (K.e y).2.1, he.symm, hV y hy⟩
  have hmem : ∀ x ∈ A.Keep r, pD π (K.e x).1 < 2 * S.E.length ∧ pD π (K.e x).1 / 2 ∈ D' := by
    intro x hx
    refine ⟨pD_lt h.emb.lt (K.e x).2.1, ?_⟩
    rw [pD_div]
    exact (hD _ (by have := (K.e x).2.1; omega) (hinc x hx)).1 (K.e x).2.2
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
    have h5 := h.einj _ _ (by have := (K.e x).2.1; omega) (by have := (K.e y).2.1; omega) h4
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
    set d := (K.e x).1 with hd
    have hdl : d < 2 * s.E.length := (K.e x).2.1
    have hVd : V (s.vt d) := hV x hx
    obtain ⟨m, hm, hr1, hmin1⟩ := K.rot x
    have hy1l : (K.e (A.rot x)).1 < 2 * s.E.length := (K.e (A.rot x)).2.1
    have hy1D : (K.e (A.rot x)).1 / 2 ∈ D := (K.e (A.rot x)).2.2
    have hT1 : ∀ d0, d0 < 2 * s.E.length → V (s.vt d0) → ((pD π d0) / 2 ∈ D' ↔ d0 / 2 ∈ D) := by
      intro d0 hd0 hv0
      rw [pD_div]
      exact (hD _ (by omega) ⟨d0, hd0, rfl, hv0⟩).symm
    have hT2 : ∀ d', d' < 2 * S.E.length → (∃ w, V w ∧ S.vt d' = ψ w) → d' / 2 ∈ D' →
        ∃ d0, d0 < 2 * s.E.length ∧ d' = pD π d0 := by
      intro d' hd' hw hD'
      obtain ⟨e, he, hee⟩ := hD2 _ (by omega) hD' ⟨d', hd', rfl, hw⟩
      refine ⟨2 * e + d' % 2, by omega, ?_⟩
      unfold pD
      have : (2 * e + d' % 2) / 2 = e := by omega
      have h2 : (2 * e + d' % 2) % 2 = d' % 2 := by omega
      rw [this, h2, ← hee]
      omega
    obtain ⟨m', hm', hr2, hmin2⟩ := h.firstRet_set hs hS hq (Ts := fun z => z / 2 ∈ D)
      (TS := fun z => z / 2 ∈ D') (V := V) hT1 hT2 hdl hVd hm hr1 (by
        intro j hj hjm z hz hzD
        exact hmin1 j hj hjm z hz ⟨(Internal.Quadrant.rotIter_vt hs j d hdl z hz).1, hzD⟩)
    obtain ⟨m'', hm'', hr3, hmin3⟩ := K'.rot (ι x)
    rw [hιv x hxK] at hr3 hmin3
    have hy2D := (K'.e (A'.rot (ι x))).2.2
    have hy1V : V (s.vt (K.e (A.rot x)).1) := by
      rw [ksub_rot_vt hs K x]; exact hVd
    have hmeq : m' = m'' := by
      rcases lt_trichotomy m' m'' with hlt | heq | hgt
      · exfalso
        refine hmin3 m' hm' hlt _ hr2 ⟨pD_lt h.emb.lt hy1l, ?_⟩
        rw [pD_div]
        exact (hD _ (by omega) ⟨_, hy1l, rfl, hy1V⟩).1 hy1D
      · exact heq
      · exfalso
        exact hmin2 m'' hm'' hgt _ hr3 hy2D
    subst hmeq
    have h2 : (K'.e (A'.rot (ι x))).1 = pD π (K.e (A.rot x)).1 := by
      rw [hr2] at hr3
      exact (Option.some.inj hr3).symm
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
    have e1 := K.missing x
    have e2 := K'.missing (ι x)
    rw [hιv x hx, pD_div] at e2
    have hxx := hflag _ (by omega) (K.e x).2.2 (hinc x hx)
    have hiff : A'.missing (ι x) = true ↔ A.missing x = true := by rw [e2, e1, hxx]
    exact Bool.eq_iff_iff.2 hiff
  have htail : ∀ x ∈ A.Keep r, A'.tail (ι x) = A.tail x := by
    intro x hx
    have e1 := K.tail x
    have e2 := K'.tail (ι x)
    rw [hιv x hx, pD_mod, hmissι x hx] at e2
    cases ha : A'.tail (ι x) <;> cases hb : A.tail x <;> simp_all
  have hrK : A.root ∈ A.Keep r := Or.inl (root_mem_Reach A r)
  have hrootι : ι A.root = A'.root := by
    apply K'.e.injective
    apply Subtype.ext
    rw [hιv _ hrK, K'.root, K.root, hroot]
  exact ⟨N, N', A, A', K, K', ι, ⟨fun a ha b hb hab => hιinj a ha b hb hab, hrot, hinv, hmissι, htail,
    hrootι⟩, fun x hx => hιv x hx⟩

end BipolarBusemann.Internal.Section4

end
