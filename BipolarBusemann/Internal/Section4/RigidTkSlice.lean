module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkNext
public import BipolarBusemann.Frozen.KMSW.KSubDM
public import BipolarBusemann.Frozen.Maps.MapWM_ofRel
public import BipolarBusemann.Internal.KMSW.GeoConn

/-!
# Rigidity toolkit (packet RigidTk), part 3: invariance of finite restrictions under a restricted partial iso

`ksubDM_iff_of_restrPartIso` is the finite-stage heart of `sliceMap_congr_of_restrPartIso`: if
`f` is a radius-`R` `RestrPartIso` between the restrictions of two stages to the side edge sets `D0`, `D0'`,
`E ⊆ D0`, `E' ⊆ D0'` are edge sets inside the radius-`r` reach (`r + 1 ≤ R`), `f` corresponds `E` with `E'`
on the radius-`R` reach, and `f` maps the marked dart `o` to `o'`, then for every directed map with missing
edges `M`, `M` is a `KSubDM` restriction of the first stage to `E` iff it is one of the second stage to `E'`.
The restriction to the finite `E` is computed inside the side map: the first return of the stage rotation
to `E` is the first `E`-dart on the orbit of the side rotation (`ksub_orbit`, `stageNext_of_ksub`).

* `SideReachId`: a dart id at distance `≤ j` from the root in the restriction (independent of the witness
  `KSub`, `sideReachId_iff`).
* `ofRel_ksubDM_congr`: the eventual form for `MapWM.ofRel`.
-/

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Ball DirectedDistances.PlanarMap

theorem dart_div_eq {a b : ℕ} (h : a / 2 = b / 2) : a = b ∨ a = b ^^^ 1 := by
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · rw [KState.xor1_even]; omega
  · rw [KState.xor1_odd]; omega

/-- A dart id at distance `≤ j` from the root in the restriction of `s` to `D` (some, hence every, `KSub`
witness).  Statement-level substitute for "`d` lies in `A.Reach j`". -/
def SideReachId (s : KState) (D X : Set ℕ) (ρ j d : ℕ) : Prop :=
  ∃ (N : ℕ) (A : RFMap N) (K : KSub s D X ρ A), ∃ x ∈ A.Reach j, (K.e x).1 = d

theorem sideReachId_iff {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A) (j d : ℕ) :
    SideReachId s D X ρ j d ↔ ∃ x ∈ A.Reach j, (K.e x).1 = d := by
  constructor
  · rintro ⟨N0, A0, K0, x, hx, hxd⟩
    obtain ⟨ψ, hψ, e1⟩ := ksub_partIso K0 K j
    refine ⟨ψ x, ?_, by rw [e1, hxd]⟩
    rw [hψ.reach_image j le_rfl]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxd⟩
    exact ⟨N, A, K, x, hx, hxd⟩

/-- Iterating the rotation of the restriction: the `j`-th rotation of the side is a later rotation of the
stage, and the intermediate stage darts of the side are intermediate side iterates. -/
theorem ksub_orbit {s : KState} {D0 X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D0 X ρ A) (x : Fin N) :
    ∀ j : ℕ, ∃ T : ℕ, (j = 0 → T = 0) ∧ (0 < j → 0 < T) ∧
      s.rotIter? T (K.e x).1 = some (K.e ((A.rot ^ j) x)).1 ∧
      ∀ t, 0 < t → t < T → ∀ z, s.rotIter? t (K.e x).1 = some z →
        (z < 2 * s.E.length ∧ z / 2 ∈ D0) → ∃ i, 0 < i ∧ i < j ∧ z = (K.e ((A.rot ^ i) x)).1 := by
  intro j
  induction j with
  | zero =>
    exact ⟨0, fun _ => rfl, fun h => absurd h (by omega), by simp [KState.rotIter?],
      fun t ht htT => absurd htT (by omega)⟩
  | succ j ih =>
    obtain ⟨T, hT0, hTpos, hT, hmin⟩ := ih
    obtain ⟨m, hm, hr, hmin2⟩ := K.rot ((A.rot ^ j) x)
    refine ⟨T + m, fun h => absurd h (by omega), fun _ => by omega, ?_, ?_⟩
    · rw [KState.rotIter_add, hT]
      simp only [Option.bind_some]
      rw [hr, pow_succ', Equiv.Perm.mul_apply]
    · intro t ht htT z hz hzD
      by_cases h1 : t < T
      · obtain ⟨i, hi0, hij, hiz⟩ := hmin t ht h1 z hz hzD
        exact ⟨i, hi0, by omega, hiz⟩
      · by_cases h2 : t = T
        · subst h2
          rw [hT] at hz
          have hz' : z = (K.e ((A.rot ^ j) x)).1 := (Option.some.inj hz).symm
          have hj : 0 < j := by
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · have := hT0 h0; omega
            · exact h0
          exact ⟨j, hj, by omega, hz'⟩
        · obtain ⟨t', rfl⟩ : ∃ t', t = T + t' := ⟨t - T, by omega⟩
          rw [KState.rotIter_add, hT] at hz
          simp only [Option.bind_some] at hz
          exact absurd hzD (hmin2 t' (by omega) (by omega) z hz)

theorem exists_first_return {N : ℕ} (σ : Equiv.Perm (Fin N)) (P : Fin N → Prop) (x : Fin N) (hx : P x) :
    ∃ j, 0 < j ∧ P ((σ ^ j) x) ∧ ∀ i, 0 < i → i < j → ¬ P ((σ ^ i) x) := by
  classical
  have hex : ∃ j, 0 < j ∧ P ((σ ^ j) x) :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact hx⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun i hi hij hP => Nat.find_min hex hij ⟨hi, hP⟩⟩

/-- The first return of the stage rotation to `E ⊆ D0` from a dart of the restriction to `D0` is the first
`E`-dart on the orbit of the side rotation. -/
theorem stageNext_of_ksub {s : KState} {D0 X E : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D0 X ρ A)
    (hE : E ⊆ D0) (x : Fin N) (j : ℕ) (hj : 0 < j) (hP : (K.e ((A.rot ^ j) x)).1 / 2 ∈ E)
    (hmin : ∀ i, 0 < i → i < j → (K.e ((A.rot ^ i) x)).1 / 2 ∉ E) :
    StageNext s E (K.e x).1 (K.e ((A.rot ^ j) x)).1 := by
  obtain ⟨T, -, hTpos, hT, hTmin⟩ := ksub_orbit K x j
  refine ⟨T, hTpos hj, hT, (K.e ((A.rot ^ j) x)).2.1, hP, ?_⟩
  intro t ht htT z hz hzE
  obtain ⟨i, hi0, hij, hiz⟩ := hTmin t ht htT z hz ⟨hzE.1, hE hzE.2⟩
  exact hmin i hi0 hij (by rw [← hiz]; exact hzE.2)

/-- Darts of `E` lie in the reach `R`, if one dart of each edge of `E` lies in the reach `r`, `r + 1 ≤ R`. -/
theorem ksub_dart_reach {s : KState} {D0 X E : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D0 X ρ A)
    {r R : ℕ} (hrR : r + 1 ≤ R) (hreach : ∀ e0 ∈ E, ∃ x ∈ A.Reach r, (K.e x).1 / 2 = e0)
    {x : Fin N} (hx : (K.e x).1 / 2 ∈ E) : x ∈ A.Reach R := by
  obtain ⟨x1, hx1, h1⟩ := hreach _ hx
  rcases dart_div_eq h1.symm with h | h
  · have : x = x1 := K.e.injective (Subtype.ext h)
    subst this
    exact Reach_mono A (by omega) hx1
  · have : x = A.edgeInv x1 := K.e.injective (Subtype.ext (by rw [K.edgeInv]; exact h))
    subst this
    exact Reach_mono A hrR (mem_Reach_succ_self A hx1)

/-- **Transport of a finite restriction along a partial isomorphism of the side (witness level).** -/
theorem ksubDM_transport {s s' : KState} {D0 D0' E E' : Set ℕ} {ρ ρ' N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (K : KSub s D0 ∅ ρ A) (K' : KSub s' D0' ∅ ρ' A') {ι : Fin N → Fin N'} {r R : ℕ} (hrR : r + 1 ≤ R)
    (hι : PartIso A A' R ι) (hE : E ⊆ D0) (hE' : E' ⊆ D0')
    (hreach : ∀ e0 ∈ E, ∃ x ∈ A.Reach r, (K.e x).1 / 2 = e0)
    (hreach' : ∀ e0 ∈ E', ∃ y ∈ A'.Reach r, (K'.e y).1 / 2 = e0)
    (hmap : ∀ x ∈ A.Reach R, ((K.e x).1 / 2 ∈ E ↔ (K'.e (ι x)).1 / 2 ∈ E'))
    {o o' : ℕ} (ho : ∀ x0 ∈ A.Reach R, (K.e x0).1 = o → (K'.e (ι x0)).1 = o')
    {Nm : ℕ} {M : DirectedMapWithMissing (Fin Nm)} (K1 : KSubDM s E ∅ o M) :
    Nonempty (KSubDM s' E' ∅ o' M) := by
  classical
  have hdart : ∀ z, (K1.e z).1 < 2 * s.E.length ∧ (K1.e z).1 / 2 ∈ D0 :=
    fun z => ⟨(K1.e z).2.1, hE (K1.e z).2.2⟩
  let xm : Fin Nm → Fin N := fun z => K.e.symm ⟨(K1.e z).1, hdart z⟩
  have hxm : ∀ z, (K.e (xm z)).1 = (K1.e z).1 := fun z => by simp [xm]
  have hxmE : ∀ z, (K.e (xm z)).1 / 2 ∈ E := fun z => by rw [hxm]; exact (K1.e z).2.2
  have hdartR : ∀ z, xm z ∈ A.Reach R := fun z => ksub_dart_reach K hrR hreach (hxmE z)
  have hkeep : ∀ x ∈ A.Reach R, x ∈ A.Keep R := fun x hx => Or.inl hx
  have hmem : ∀ z, (K'.e (ι (xm z))).1 / 2 ∈ E' := fun z => (hmap _ (hdartR z)).1 (hxmE z)
  let g : Fin Nm → {d : ℕ // d < 2 * s'.E.length ∧ d / 2 ∈ E'} :=
    fun z => ⟨(K'.e (ι (xm z))).1, (K'.e (ι (xm z))).2.1, hmem z⟩
  have hginj : Function.Injective g := by
    intro z z' h
    have h1 : (g z).1 = (g z').1 := congrArg Subtype.val h
    have h2 : ι (xm z) = ι (xm z') := K'.e.injective (Subtype.ext h1)
    have h3 : xm z = xm z' := hι.inj (hkeep _ (hdartR z)) (hkeep _ (hdartR z')) h2
    apply K1.e.injective
    apply Subtype.ext
    rw [← hxm z, ← hxm z', h3]
  have hgsurj : Function.Surjective g := by
    rintro ⟨d', hd'l, hd'E⟩
    let y' : Fin N' := K'.e.symm ⟨d', hd'l, hE' hd'E⟩
    have hy'd : (K'.e y').1 = d' := by simp [y']
    have hy'R : y' ∈ A'.Reach R := ksub_dart_reach K' hrR hreach' (by rw [hy'd]; exact hd'E)
    rw [hι.reach_image R le_rfl] at hy'R
    obtain ⟨x, hxR, hxy⟩ := hy'R
    have hxE : (K.e x).1 / 2 ∈ E := (hmap x hxR).2 (by rw [hxy, hy'd]; exact hd'E)
    let z : Fin Nm := K1.e.symm ⟨(K.e x).1, (K.e x).2.1, hxE⟩
    have hz : (K1.e z).1 = (K.e x).1 := by simp [z]
    have hxz : xm z = x := K.e.injective (Subtype.ext (by rw [hxm, hz]))
    refine ⟨z, Subtype.ext ?_⟩
    change (K'.e (ι (xm z))).1 = d'
    rw [hxz, hxy, hy'd]
  let e' : Fin Nm ≃ {d : ℕ // d < 2 * s'.E.length ∧ d / 2 ∈ E'} :=
    Equiv.ofBijective g ⟨hginj, hgsurj⟩
  have he' : ∀ z, (e' z).1 = (K'.e (ι (xm z))).1 := fun z => rfl
  have hmiss : ∀ z, M.missing z ↔ A.missing (xm z) = true := by
    intro z
    rw [K1.missing z, K.missing (xm z), hxm]
  have hmiss' : ∀ z, A.missing (xm z) = true ↔ A'.missing (ι (xm z)) = true := by
    intro z
    rw [hι.miss _ (hkeep _ (hdartR z))]
  refine ⟨⟨e', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    have hxinv : xm (M.edgeInv z) = A.edgeInv (xm z) :=
      K.e.injective (Subtype.ext (by rw [hxm, K.edgeInv, hxm, K1.edgeInv]))
    rw [he', he', hxinv, hι.inv_keep _ (hkeep _ (hdartR z)), K'.edgeInv]
  · intro z
    obtain ⟨j, hj, hPj, hmin⟩ := exists_first_return A.rot (fun x => (K.e x).1 / 2 ∈ E) (xm z) (hxmE z)
    have hn := stageNext_of_ksub K hE (xm z) j hj hPj hmin
    obtain ⟨m1, hm1, hr1, hmin1⟩ := K1.rot z
    have hyuniq : (K1.e (M.rot z)).1 = (K.e ((A.rot ^ j) (xm z))).1 := by
      obtain ⟨m, hm, hr, hyl, hyD, hminS⟩ := hn
      rw [hxm z] at hr hminS
      exact firstRet_unique hr1 hr (K1.e (M.rot z)).2 ⟨hyl, hyD⟩ hmin1 hminS hm1 hm
    have hxrot : xm (M.rot z) = (A.rot ^ j) (xm z) :=
      K.e.injective (Subtype.ext (by rw [hxm, hyuniq]))
    have hcomm : ∀ i : ℕ, ι ((A.rot ^ i) (xm z)) = (A'.rot ^ i) (ι (xm z)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          hι.rot _ (Reach_rot_pow A R (hdartR z) i), ih]
    have hRi : ∀ i : ℕ, (A.rot ^ i) (xm z) ∈ A.Reach R := fun i => Reach_rot_pow A R (hdartR z) i
    have hPi : ∀ i : ℕ, (K'.e ((A'.rot ^ i) (ι (xm z)))).1 / 2 ∈ E' ↔ (K.e ((A.rot ^ i) (xm z))).1 / 2 ∈ E := by
      intro i
      rw [← hcomm i]
      exact (hmap _ (hRi i)).symm
    have hn' := stageNext_of_ksub K' hE' (ι (xm z)) j hj ((hPi j).2 hPj)
      (fun i hi hij hP => hmin i hi hij ((hPi i).1 hP))
    obtain ⟨m, hm, hr, -, -, hminS⟩ := hn'
    refine ⟨m, hm, ?_, ?_⟩
    · rw [he', he', hxrot, hcomm j]
      exact hr
    · rw [he']
      exact hminS
  · intro z
    rw [he']
    exact (hmiss z).trans ((hmiss' z).trans (K'.missing _))
  · intro z
    have key : ¬ M.missing z → ((K1.e z).1 % 2 = 0 ↔ (K'.e (ι (xm z))).1 % 2 = 0) := by
      intro hnm
      have h1 : A.missing (xm z) = false := by
        cases h : A.missing (xm z)
        · rfl
        · exact absurd ((hmiss z).2 h) hnm
      have h2 : A'.missing (ι (xm z)) = false := by rw [hι.miss _ (hkeep _ (hdartR z)), h1]
      have e1 := K.tail (xm z)
      have e2 := K'.tail (ι (xm z))
      rw [hι.tail _ (hkeep _ (hdartR z))] at e2
      rw [hxm z] at e1
      simp only [h1, h2, and_true] at e1 e2
      exact e1.symm.trans e2
    rw [K1.tail z, he']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(key h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(key h2).2 h1, h2⟩
  · rw [he']
    apply ho _ (hdartR _)
    rw [hxm]
    exact K1.outer

/-- **Stage-level invariance of finite restrictions under a `RestrPartIso`.**  For every `M`, `M` is a
`KSubDM` restriction of `s` to `E` (rooted at `o`) iff it is one of `s'` to `E'` (rooted at `o'`). -/
theorem ksubDM_iff_of_restrPartIso {s s' : KState} {D0 D0' E E' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ} {r R : ℕ}
    (hrR : r + 1 ≤ R) (hf : RestrPartIso R s s' D0 ∅ D0' ∅ ρ ρ' f) (hE : E ⊆ D0) (hE' : E' ⊆ D0')
    (hreach : ∀ e0 ∈ E, ∃ d, SideReachId s D0 ∅ ρ r d ∧ d / 2 = e0)
    (hreach' : ∀ e0 ∈ E', ∃ d, SideReachId s' D0' ∅ ρ' r d ∧ d / 2 = e0)
    (hmap : ∀ d, SideReachId s D0 ∅ ρ R d → (d / 2 ∈ E ↔ f d / 2 ∈ E'))
    {o o' : ℕ} (hoR : SideReachId s D0 ∅ ρ R o) (hfo : f o = o')
    {Nm : ℕ} (M : DirectedMapWithMissing (Fin Nm)) :
    Nonempty (KSubDM s E ∅ o M) ↔ Nonempty (KSubDM s' E' ∅ o' M) := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  have hreachW : ∀ e0 ∈ E, ∃ x ∈ A.Reach r, (K.e x).1 / 2 = e0 := by
    intro e0 he0
    obtain ⟨d, hd, hde⟩ := hreach e0 he0
    obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K r d).1 hd
    exact ⟨x, hx, by rw [hxd, hde]⟩
  have hreachW' : ∀ e0 ∈ E', ∃ y ∈ A'.Reach r, (K'.e y).1 / 2 = e0 := by
    intro e0 he0
    obtain ⟨d, hd, hde⟩ := hreach' e0 he0
    obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K' r d).1 hd
    exact ⟨x, hx, by rw [hxd, hde]⟩
  have hmapW : ∀ x ∈ A.Reach R, ((K.e x).1 / 2 ∈ E ↔ (K'.e (ι x)).1 / 2 ∈ E') := by
    intro x hx
    rw [hfι x (Or.inl hx)]
    exact hmap _ ((sideReachId_iff K R _).2 ⟨x, hx, rfl⟩)
  have hoW : ∀ x0 ∈ A.Reach R, (K.e x0).1 = o → (K'.e (ι x0)).1 = o' := by
    intro x0 hx0 h
    rw [hfι x0 (Or.inl hx0), h, hfo]
  obtain ⟨κ, hκ, hκι⟩ := hι.symm
  constructor
  · rintro ⟨K1⟩
    exact ksubDM_transport K K' hrR hι hE hE' hreachW hreachW' hmapW hoW K1
  · rintro ⟨K1⟩
    have hmapW' : ∀ y ∈ A'.Reach R, ((K'.e y).1 / 2 ∈ E' ↔ (K.e (κ y)).1 / 2 ∈ E) := by
      intro y hy
      rw [hι.reach_image R le_rfl] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hκι x (Or.inl hx)]
      exact (hmapW x hx).symm
    obtain ⟨x1, hx1, hx1o⟩ := (sideReachId_iff K R o).1 hoR
    have hoW' : ∀ y0 ∈ A'.Reach R, (K'.e y0).1 = o' → (K.e (κ y0)).1 = o := by
      intro y0 _ h
      have : y0 = ι x1 := K'.e.injective (Subtype.ext (by rw [h, hoW x1 hx1 hx1o]))
      rw [this, hκι x1 (Or.inl hx1), hx1o]
    exact ksubDM_transport K' K hrR hκ hE' hE hreachW' hreachW hmapW' hoW' K1

open Filter in
/-- **Eventual form for `MapWM.ofRel`.**  The classes of the eventual finite restrictions to `E` and `E'`
agree, if at late stages there are `RestrPartIso`s (of radius `R`) which correspond `E` with `E'` within the
reach `R`. -/
theorem ofRel_ksubDM_congr {ζ ζ' : ℕ → Step} {D0 D0' E E' : Set ℕ} {e e' o o' r R : ℕ} (hrR : r + 1 ≤ R)
    (hE : E ⊆ D0) (hE' : E' ⊆ D0')
    (hreach : ∀ᶠ k in atTop, ∀ e0 ∈ E, ∃ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) r d ∧ d / 2 = e0)
    (hreach' : ∀ᶠ k in atTop, ∀ e0 ∈ E', ∃ d, SideReachId (stageN ζ' k) D0' ∅ (2 * e') r d ∧ d / 2 = e0)
    (hiso : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ k) (stageN ζ' k') D0 ∅ D0' ∅ (2 * e) (2 * e') f ∧
      (∀ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) R d → (d / 2 ∈ E ↔ f d / 2 ∈ E')) ∧
      SideReachId (stageN ζ k) D0 ∅ (2 * e) R o ∧ f o = o') :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) E ∅ o M)) =
      MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ' k) E' ∅ o' M)) := by
  have key : ∀ (Nm : ℕ) (M : DirectedMapWithMissing (Fin Nm)),
      (∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) E ∅ o M)) ↔
        (∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ' k) E' ∅ o' M)) := by
    intro Nm M
    constructor
    · intro H
      obtain ⟨k0, hk0, hI, hr⟩ := (H.and (hiso.and hreach)).exists
      filter_upwards [hI, hreach'] with k' hk' hr'
      obtain ⟨f, hf, hmap, hoR, hfo⟩ := hk'
      exact (ksubDM_iff_of_restrPartIso hrR hf hE hE' hr hr' hmap hoR hfo M).1 hk0
    · intro H'
      filter_upwards [hiso, hreach] with k hk hr
      obtain ⟨k', hH, hI, hr'⟩ := (H'.and (hk.and hreach')).exists
      obtain ⟨f, hf, hmap, hoR, hfo⟩ := hI
      exact (ksubDM_iff_of_restrPartIso hrR hf hE hE' hr hr' hmap hoR hfo M).2 hH
  congr 1
  funext Nm M
  exact propext (key Nm M)

end BipolarBusemann

end
