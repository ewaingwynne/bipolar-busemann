module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkSliceMap
public import BipolarBusemann.Internal.Section4.Lemma412Mirror
public import BipolarBusemann.Internal.Transport.MirrorBall

/-!
# `HTransportQuad` (packet T6bF-2), part T1: mirror transport of finite stage restrictions

The mirror analogue of `RigidTkSlice.ksubDM_transport` (the `RestrPartIso` of the rigidity toolkit), for the
class transport of finite slices under an orientation-reversing partial isomorphism (risk R-slice).

* `ksubDM_transport_mirror`: a finite restriction `KSubDM s E ∅ o M` of a stage `s`, with the edge set `E` inside the
  side `D0`, is carried by a partial isomorphism `PartIso A.mirror A' R ι` of the (witness) side maps to a finite
  restriction `KSubDM s' E' ∅ (o' ^^^ 1) M.mirror` of the stage `s'` (the mirror inverts the rotation, and keeps
  `edgeInv`, `missing` and `tail`; the marked outer dart is replaced by its opposite `o' ^^^ 1`, as in
  `DirectedMapWithMissing.mirror`);
* `ksubDM_iff_of_mirrorRestrPartIso`: the two-sided form;
* `ofRel_ksubDM_mirror_congr`: the class form: the class of the eventual finite restrictions of `ζ'` to `E'` rooted
  at `o' ^^^ 1` is the `MapWM.mirror` of the class for `ζ`, `E`, `o`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball DirectedDistances.PlanarMap KState Filter

/-- `(σ⁻¹ ^ i) ((σ ^ j) x) = (σ ^ (j - i)) x` for `i ≤ j`. -/
theorem perm_inv_pow_pow_apply {α : Type*} (σ : Equiv.Perm α) {i j : ℕ} (h : i ≤ j) (x : α) :
    ((σ⁻¹ ^ i) ((σ ^ j) x)) = (σ ^ (j - i)) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i + d - i = d by omega, pow_add, inv_pow, Equiv.Perm.mul_apply]
  simp

/-- The iterates of the inverse rotation stay in the reach. -/
theorem Reach_rot_inv_pow {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (R : ℕ) {d : D}
    (hd : d ∈ A.Reach R) (i : ℕ) : ((A.rot⁻¹ ^ i) d) ∈ A.Reach R := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    generalize (A.rot⁻¹ ^ i) d = y at ih ⊢
    exact (Reach_rot_iff A R _).2 (by simpa using ih)

/-- **Mirror transport of a finite restriction along a mirror partial isomorphism of the sides (witness level).**
The conclusion is a restriction of `s'` to `E'` with the mirrored map and the opposite marked dart. -/
theorem ksubDM_transport_mirror {s s' : KState} {D0 D0' E E' : Set ℕ} {ρ ρ' N N' : ℕ} {A : RFMap N}
    {A' : RFMap N'} (K : KSub s D0 ∅ ρ A) (K' : KSub s' D0' ∅ ρ' A') {ι : Fin N → Fin N'} {r R : ℕ}
    (hrR : r + 1 ≤ R) (hι : PartIso A.mirror A' R ι) (hE : E ⊆ D0) (hE' : E' ⊆ D0')
    (hreach : ∀ e0 ∈ E, ∃ x ∈ A.Reach r, (K.e x).1 / 2 = e0)
    (hreach' : ∀ e0 ∈ E', ∃ y ∈ A'.Reach r, (K'.e y).1 / 2 = e0)
    (hmap : ∀ x ∈ A.Reach R, ((K.e x).1 / 2 ∈ E ↔ (K'.e (ι x)).1 / 2 ∈ E'))
    {o o' : ℕ} (ho : ∀ x0 ∈ A.Reach R, (K.e x0).1 = o → (K'.e (ι x0)).1 = o')
    {Nm : ℕ} {M : DirectedMapWithMissing (Fin Nm)} (K1 : KSubDM s E ∅ o M) :
    Nonempty (KSubDM s' E' ∅ (o' ^^^ 1) M.mirror) := by
  classical
  have hinj : Set.InjOn ι (A.Keep R) := by
    have := hι.inj
    rwa [RFMapOn.Keep_mirror] at this
  have hrot : ∀ d ∈ A.Reach R, ι (A.rot⁻¹ d) = A'.rot (ι d) := fun d hd =>
    hι.rot d (by rw [RFMapOn.Reach_mirror]; exact hd)
  have hinv : ∀ d ∈ A.Reach R, ι (A.edgeInv d) = A'.edgeInv (ι d) := fun d hd =>
    hι.inv d (by rw [RFMapOn.Reach_mirror]; exact hd)
  have hmissι : ∀ d ∈ A.Keep R, A'.missing (ι d) = A.missing d := fun d hd =>
    hι.miss d (by rw [RFMapOn.Keep_mirror]; exact hd)
  have htailι : ∀ d ∈ A.Keep R, A'.tail (ι d) = A.tail d := fun d hd =>
    hι.tail d (by rw [RFMapOn.Keep_mirror]; exact hd)
  have hreachι : A'.Reach R = ι '' A.Reach R := by
    have := hι.reach_image R le_rfl
    rwa [RFMapOn.Reach_mirror] at this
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
    have h3 : xm z = xm z' := hinj (hkeep _ (hdartR z)) (hkeep _ (hdartR z')) h2
    apply K1.e.injective
    apply Subtype.ext
    rw [← hxm z, ← hxm z', h3]
  have hgsurj : Function.Surjective g := by
    rintro ⟨d', hd'l, hd'E⟩
    let y' : Fin N' := K'.e.symm ⟨d', hd'l, hE' hd'E⟩
    have hy'd : (K'.e y').1 = d' := by simp [y']
    have hy'R : y' ∈ A'.Reach R := ksub_dart_reach K' hrR hreach' (by rw [hy'd]; exact hd'E)
    rw [hreachι] at hy'R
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
    rw [hmissι _ (hkeep _ (hdartR z))]
  have hxinv : ∀ z, xm (M.edgeInv z) = A.edgeInv (xm z) := fun z =>
    K.e.injective (Subtype.ext (by rw [hxm, K.edgeInv, hxm, K1.edgeInv]))
  refine ⟨⟨e', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    rw [he', he']
    change (K'.e (ι (xm (M.edgeInv z)))).1 = _
    rw [hxinv, hinv _ (hdartR z), K'.edgeInv]
  · intro z
    -- the forward first return of `s'` from `e' z` is the inverse first return of `M`
    have hMw : M.rot (M.rot⁻¹ z) = z := by simp
    obtain ⟨j, hj, hPj, hmin⟩ :=
      exists_first_return A.rot (fun x => (K.e x).1 / 2 ∈ E) (xm (M.rot⁻¹ z)) (hxmE _)
    have hn := stageNext_of_ksub K hE (xm (M.rot⁻¹ z)) j hj hPj hmin
    obtain ⟨m1, hm1, hr1, hmin1⟩ := K1.rot (M.rot⁻¹ z)
    have hyuniq : (K1.e (M.rot (M.rot⁻¹ z))).1 = (K.e ((A.rot ^ j) (xm (M.rot⁻¹ z)))).1 := by
      obtain ⟨m, hm, hr, hyl, hyD, hminS⟩ := hn
      rw [hxm _] at hr hminS
      exact firstRet_unique hr1 hr (K1.e (M.rot (M.rot⁻¹ z))).2 ⟨hyl, hyD⟩ hmin1 hminS hm1 hm
    have hxz : xm z = (A.rot ^ j) (xm (M.rot⁻¹ z)) := by
      apply K.e.injective
      apply Subtype.ext
      rw [hxm, ← hyuniq, hMw]
    have hRi : ∀ i : ℕ, ((A.rot⁻¹ ^ i) (xm z)) ∈ A.Reach R := fun i => Reach_rot_inv_pow A R (hdartR z) i
    have hcomm : ∀ i : ℕ, ι ((A.rot⁻¹ ^ i) (xm z)) = (A'.rot ^ i) (ι (xm z)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          hrot _ (Reach_rot_inv_pow A R (hdartR z) i), ih]
    have hback : ∀ i : ℕ, i ≤ j → (A.rot⁻¹ ^ i) (xm z) = (A.rot ^ (j - i)) (xm (M.rot⁻¹ z)) := by
      intro i hi
      rw [hxz, perm_inv_pow_pow_apply _ hi]
    have hPi : ∀ i : ℕ, i ≤ j → ((K'.e ((A'.rot ^ i) (ι (xm z)))).1 / 2 ∈ E' ↔
        (K.e ((A.rot ^ (j - i)) (xm (M.rot⁻¹ z)))).1 / 2 ∈ E) := by
      intro i hi
      rw [← hcomm i, ← hback i hi, ← hmap _ (hRi i)]
    have hn' := stageNext_of_ksub K' hE' (ι (xm z)) j hj
      ((hPi j le_rfl).2 (by simpa using hxmE (M.rot⁻¹ z)))
      (fun i hi hij hP => hmin (j - i) (by omega) (by omega) ((hPi i hij.le).1 hP))
    obtain ⟨m, hm, hr, -, -, hminS⟩ := hn'
    refine ⟨m, hm, ?_, ?_⟩
    · rw [he', he']
      have h1 : (A'.rot ^ j) (ι (xm z)) = ι (xm (M.rot⁻¹ z)) := by
        rw [← hcomm j, hback j le_rfl]; simp
      rw [h1] at hr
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
      have h2 : A'.missing (ι (xm z)) = false := by rw [hmissι _ (hkeep _ (hdartR z)), h1]
      have e1 := K.tail (xm z)
      have e2 := K'.tail (ι (xm z))
      rw [htailι _ (hkeep _ (hdartR z))] at e2
      rw [hxm z] at e1
      simp only [h1, h2, and_true] at e1 e2
      exact e1.symm.trans e2
    change M.tail z ↔ ((e' z).1 % 2 = 0 ∧ ¬ M.missing z)
    rw [K1.tail z, he']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(key h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(key h2).2 h1, h2⟩
  · change (e' (M.edgeInv M.outer)).1 = o' ^^^ 1
    rw [he']
    rw [hxinv, hinv _ (hdartR _), K'.edgeInv, ho _ (hdartR _) (by rw [hxm]; exact K1.outer)]

end BipolarBusemann

end
