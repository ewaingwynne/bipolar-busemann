module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasSameFirst
public import BipolarBusemann.Internal.Section4.PlaneSubEngine

/-!
# Balls of restrictions along a same-start extension (packet HREG-S1, part 3)

`ballCls_ksub_eq_of_sameStart`: the analogue of `ballCls_ksub_eq_of_embV` for two stages of the SAME start, `S`
extending `s` (`SameStart s S`) with the first-return clause `SameStart.FirstRet s S`.  The restriction `A'` of `S`
to the edge set `D'` receives the restriction `A` of `s` to `D`, the root being the same dart, provided that the
two edge sets agree on the old edges at the vertices selected by an abstract vertex predicate `V` (`hD`), that
every `D'`-edge at a `V`-vertex of `S` is old (`hD2`), and that the flags agree there (`hflag`).  The vertex
predicate is a parameter: the ball of radius `r` of `A` only visits `V`-vertices (`hV`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- A first return of `s` to a dart set `Ts` is a first return of `S` to a dart set `TS` that agrees with `Ts`
on the old darts at `V`-vertices and has only old darts at `V`-vertices. -/
theorem SameStart.firstRet_set {s S : KState} (hs : Good s) (hS : Good S) (h : SameStart s S)
    (hf : SameStart.FirstRet s S) {Ts TS : ℕ → Prop} {V : ℕ → Prop}
    (hT1 : ∀ d, d < 2 * s.E.length → V (s.vt d) → (TS d ↔ Ts d))
    (hT2 : ∀ d', d' < 2 * S.E.length → V (S.vt d') → TS d' → d' < 2 * s.E.length)
    {d m y : ℕ} (hd : d < 2 * s.E.length) (hVd : V (s.vt d)) (hm : 0 < m)
    (hy : s.rotIter? m d = some y)
    (hmin : ∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ Ts z) :
    ∃ m', 0 < m' ∧ S.rotIter? m' d = some y ∧
      ∀ j, 0 < j → j < m' → ∀ z, S.rotIter? j d = some z → ¬ TS z := by
  have key : ∀ i, i ≤ m → ∃ τ, S.rotIter? τ d = s.rotIter? i d ∧
      (0 < i → 0 < τ) ∧ (i = 0 → τ = 0) ∧
      ∀ j, 0 < j → j < τ → ∀ z, S.rotIter? j d = some z →
        (¬ z < 2 * s.E.length) ∨
        ∃ i' w, 0 < i' ∧ i' < i ∧ s.rotIter? i' d = some w ∧ z = w := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨0, rfl, fun h => absurd h (by omega), fun _ => rfl, fun j hj hj' => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨τ, hτ, hpos, h0, hmid⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := rotIter_some_of_le (a := i) (by omega) hy
      obtain ⟨w', hw'⟩ := rotIter_some_of_le (a := i + 1) hi hy
      have hnext : s.leftNb w = some w' := by
        have : s.rotIter? (i + 1) d = (s.rotIter? i d).bind s.leftNb := rfl
        rw [hw] at this
        simpa [hw'] using this.symm
      have hwl : w < 2 * s.E.length := (Internal.Quadrant.rotIter_vt hs i d hd w hw).1
      obtain ⟨mi, hmi0, hmi, hmimin⟩ := hf w hwl
      rw [hnext] at hmi
      refine ⟨τ + mi, ?_, fun _ => by omega, fun h' => by omega, ?_⟩
      · rw [rotIter_add, hτ, hw]
        simpa [hw'] using hmi
      · intro j hj hjlt z hz
        by_cases hjτ : j < τ
        · rcases hmid j hj hjτ z hz with h1 | ⟨i', w1, h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨i', w1, h1, by omega, h3, h4⟩
        · by_cases hjeq : j = τ
          · subst hjeq
            rw [hτ, hw] at hz
            simp only [Option.some.injEq] at hz
            have hipos : 0 < i := by
              by_contra hi0
              have := h0 (by omega)
              omega
            exact Or.inr ⟨i, w, hipos, by omega, hw, hz.symm⟩
          · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show τ ≤ j by omega)
            rw [rotIter_add, hτ, hw] at hz
            simp only [Option.bind_some] at hz
            exact Or.inl (hmimin j' (by omega) (by omega) z hz)
  obtain ⟨τ, hτ, hpos, -, hmid⟩ := key m le_rfl
  refine ⟨τ, hpos hm, by rw [hτ, hy], ?_⟩
  intro j hj hjτ z hz hTz
  have hzv := Internal.Quadrant.rotIter_vt hS j d (by have := h.lt; omega) z hz
  have hzV : V (S.vt z) := by rw [hzv.2, h.vt_eq hd]; exact hVd
  have hzl : z < 2 * s.E.length := hT2 z hzv.1 hzV hTz
  rcases hmid j hj hjτ z hz with h1 | ⟨i', w, hi1, hi2, hw, hzw⟩
  · exact h1 hzl
  · have hwl : w < 2 * s.E.length := (Internal.Quadrant.rotIter_vt hs i' d hd w hw).1
    subst hzw
    exact hmin i' hi1 hi2 z hw
      ((hT1 z hwl (by rw [(Internal.Quadrant.rotIter_vt hs i' d hd z hw).2]; exact hVd)).1 hTz)


theorem ballCls_ksub_eq_of_sameStart {s S : KState} (hs : Good s) (hS : Good S) (_hq : QExtra s)
    (h : SameStart s S) (hf : SameStart.FirstRet s S) {D X D' X' : Set ℕ} {r0 N N' : ℕ}
    {A : RFMap N} {A' : RFMap N'} (K : KSub s D X r0 A) (K' : KSub S D' X' r0 A') (r : ℕ)
    (V : ℕ → Prop) (hV : ∀ x ∈ A.Reach r, V (s.vt (K.e x).1))
    (hD : ∀ e, e < s.E.length → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) →
      (e ∈ D ↔ e ∈ D'))
    (hD2 : ∀ e', e' < S.E.length → e' ∈ D' →
      (∃ d', d' < 2 * S.E.length ∧ d' / 2 = e' ∧ V (S.vt d')) → e' < s.E.length)
    (hflag : ∀ e, e < s.E.length → e ∈ D → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) →
      ((e ∈ X ∨ (s.E[e]?.map ERec.missing) = some true) ↔
        (e ∈ X' ∨ (S.E[e]?.map ERec.missing) = some true))) :
    ballCls A' r = ballCls A r := by
  classical
  have keyKeep : ∀ x ∈ A.Keep r, ∃ y ∈ A.Reach r, (K.e x).1 / 2 = (K.e y).1 / 2 := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, by rw [K.edgeInv, xor1_div]⟩
  have hinc : ∀ x ∈ A.Keep r, ∃ d, d < 2 * s.E.length ∧ d / 2 = (K.e x).1 / 2 ∧ V (s.vt d) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := keyKeep x hx
    exact ⟨(K.e y).1, (K.e y).2.1, he.symm, hV y hy⟩
  have hmem : ∀ x ∈ A.Keep r, (K.e x).1 < 2 * S.E.length ∧ (K.e x).1 / 2 ∈ D' := by
    intro x hx
    refine ⟨by have := (K.e x).2.1; have := h.lt; omega, ?_⟩
    exact (hD _ (by have := (K.e x).2.1; omega) (hinc x hx)).1 (K.e x).2.2
  let ι : Fin N → Fin N' := fun x =>
    if hx : x ∈ A.Keep r then K'.e.symm ⟨(K.e x).1, hmem x hx⟩ else A'.root
  have hιv : ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = (K.e x).1 := by
    intro x hx
    simp [ι, hx]
  have hιinj : ∀ x ∈ A.Keep r, ∀ y ∈ A.Keep r, ι x = ι y → x = y := by
    intro x hx y hy hxy
    have h1 : (K.e x).1 = (K.e y).1 := by rw [← hιv x hx, ← hιv y hy, hxy]
    exact K.e.injective (Subtype.ext h1)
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
    have hT1 : ∀ d0, d0 < 2 * s.E.length → V (s.vt d0) → (d0 / 2 ∈ D' ↔ d0 / 2 ∈ D) := by
      intro d0 hd0 hv0
      exact (hD _ (by omega) ⟨d0, hd0, rfl, hv0⟩).symm
    have hT2 : ∀ d', d' < 2 * S.E.length → V (S.vt d') → d' / 2 ∈ D' → d' < 2 * s.E.length := by
      intro d' hd' hw hD'
      have := hD2 _ (by omega) hD' ⟨d', hd', rfl, hw⟩
      omega
    obtain ⟨m', hm', hr2, hmin2⟩ := SameStart.firstRet_set hs hS h hf (Ts := fun z => z / 2 ∈ D)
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
        refine hmin3 m' hm' hlt _ hr2 ⟨by have := h.lt; omega, ?_⟩
        exact (hD _ (by omega) ⟨_, hy1l, rfl, hy1V⟩).1 hy1D
      · exact heq
      · exfalso
        exact hmin2 m'' hm'' hgt _ hr3 hy2D
    subst hmeq
    have h2 : (K'.e (A'.rot (ι x))).1 = (K.e (A.rot x)).1 := by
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
    rw [hιv _ hxiK, K.edgeInv, K'.edgeInv, hιv _ hxK]
  have hmissι : ∀ x ∈ A.Keep r, A'.missing (ι x) = A.missing x := by
    intro x hx
    have hdl := (K.e x).2.1
    have e1 := K.missing x
    have e2 := K'.missing (ι x)
    rw [hιv x hx] at e2
    have hxx := hflag _ (by omega) (K.e x).2.2 (hinc x hx)
    have hiff : A'.missing (ι x) = true ↔ A.missing x = true := by rw [e2, e1, hxx]
    exact Bool.eq_iff_iff.2 hiff
  have htail : ∀ x ∈ A.Keep r, A'.tail (ι x) = A.tail x := by
    intro x hx
    have e1 := K.tail x
    have e2 := K'.tail (ι x)
    rw [hιv x hx, hmissι x hx] at e2
    cases ha : A'.tail (ι x) <;> cases hb : A.tail x <;> simp_all
  refine ballCls_eq_of_embed A A' r ι (fun a ha b hb hab => hιinj a ha b hb hab) hrot hinv
    hmissι htail ?_
  have hrK : A.root ∈ A.Keep r := Or.inl (root_mem_Reach A r)
  apply K'.e.injective
  apply Subtype.ext
  rw [hιv _ hrK, K'.root, K.root]

end BipolarBusemann.Internal.Section4

end
