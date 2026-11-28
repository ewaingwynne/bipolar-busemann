module

public import Mathlib
public import BipolarBusemann.Internal.Transport.PartIsoBall
public import BipolarBusemann.Frozen.Local.ballOfSub
public import BipolarBusemann.Frozen.Local.IsBallAtSub
public import BipolarBusemann.Frozen.Local.localOfRel
public import BipolarBusemann.Frozen.Infinite.stageN

/-!
# Rigidity toolkit (packet RigidTk), part 1: finite partial isomorphisms from class equality

* `ballOfSub_some_spec`: if `ballOfSub ζ D X e = some c`, then for every radius `r` and all late stages the
  radius-`r` ball class of the stage restriction is `c.1 r`.
* `RestrPartIso`: a radius-`r` partial isomorphism between two stage restrictions, read on dart ids by `f`.
* `ksub_partIso`: two `KSub` witnesses for the same data are connected by a partial isomorphism of every radius
  (witness independence).
* `exists_restrPartIso_of_ballOfSub_eq`: equal limits give `RestrPartIso` of every radius at late stages.
* `RestrPartIso.agree`: two such isomorphisms of radii `r ≤ R` agree on the radius-`r` keep darts.
-/

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Ball

/-- radius-`r` ball of the restriction of a stage is the class `c.1 r` for all late stages -/
theorem ballOfSub_some_spec {ζ : ℕ → Step} {D X : Set ℕ} {e : ℕ} {c : LocalMap}
    (h : ballOfSub ζ D X e = some c) (r : ℕ) :
    ∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D X (2 * e) (c.1 r) := by
  unfold ballOfSub localOfRel at h
  by_cases hex : ∃! x : LocalMap, ∀ r, ∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D X (2 * e) (x.1 r)
  · rw [dif_pos hex] at h
    have := Option.some.inj h
    rw [← this]
    exact hex.choose_spec.1 r
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- a radius-`r` partial isomorphism between two stage restrictions, read on dart ids `f` -/
def RestrPartIso (r : ℕ) (s s' : KState) (D X D' X' : Set ℕ) (ρ ρ' : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (N N' : ℕ) (A : RFMap N) (A' : RFMap N') (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A')
    (ι : Fin N → Fin N'), PartIso A A' r ι ∧ ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = f (K.e x).1

/-- Non-vacuity: a stage restriction is `RestrPartIso` to itself. -/
theorem RestrPartIso.refl {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A) (r : ℕ) :
    RestrPartIso r s s D X D X ρ ρ id :=
  ⟨N, N, A, A, K, K, id, PartIso.refl A r, fun _ _ => rfl⟩

/-- The first return of a rotation to a set of darts is unique. -/
theorem firstRet_unique {s : KState} {D : Set ℕ} {d m m' y y' : ℕ}
    (h : s.rotIter? m d = some y) (h' : s.rotIter? m' d = some y')
    (hy : y < 2 * s.E.length ∧ y / 2 ∈ D) (hy' : y' < 2 * s.E.length ∧ y' / 2 ∈ D)
    (hmin : ∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D))
    (hmin' : ∀ j, 0 < j → j < m' → ∀ z, s.rotIter? j d = some z → ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D))
    (hm : 0 < m) (hm' : 0 < m') : y = y' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd hy (hmin' m hm hlt y h)
  · subst heq
    rw [h] at h'
    exact Option.some.inj h'
  · exact absurd hy' (hmin m' hm' hgt y' h')

/-- **Witness independence.**  Two `KSub` witnesses for the same stage restriction are related by a bijection
`ψ` (the identity on dart ids) which is a partial isomorphism of every radius. -/
theorem ksub_partIso {s : KState} {D X : Set ℕ} {ρ N N2 : ℕ} {A : RFMap N} {B : RFMap N2}
    (K : KSub s D X ρ A) (L : KSub s D X ρ B) (r : ℕ) :
    ∃ ψ : Fin N → Fin N2, PartIso A B r ψ ∧ ∀ x, (L.e (ψ x)).1 = (K.e x).1 := by
  let ψ : Fin N → Fin N2 := fun x => L.e.symm ⟨(K.e x).1, (K.e x).2⟩
  have hψ : ∀ x, (L.e (ψ x)).1 = (K.e x).1 := fun x => by simp [ψ]
  have hinj : ∀ x y, ψ x = ψ y → x = y := by
    intro x y hxy
    apply K.e.injective
    apply Subtype.ext
    rw [← hψ x, ← hψ y, hxy]
  have hLinj : ∀ a b, (L.e a).1 = (L.e b).1 → a = b := fun a b h => L.e.injective (Subtype.ext h)
  refine ⟨ψ, ⟨fun x _ y _ h => hinj x y h, ?_, ?_, ?_, ?_, ?_⟩, hψ⟩
  · intro x _
    apply hLinj
    obtain ⟨m, hm, hr, hmin⟩ := K.rot x
    obtain ⟨m', hm', hr', hmin'⟩ := L.rot (ψ x)
    rw [hψ x] at hr' hmin'
    have := firstRet_unique hr hr' (K.e (A.rot x)).2 (L.e (B.rot (ψ x))).2 hmin hmin' hm hm'
    rw [hψ, this]
  · intro x _
    apply hLinj
    rw [hψ, K.edgeInv, L.edgeInv, hψ]
  · intro x _
    have h1 := K.missing x
    have h2 := L.missing (ψ x)
    rw [hψ x] at h2
    exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
  · intro x _
    have hm : B.missing (ψ x) = A.missing x := by
      have h1 := K.missing x
      have h2 := L.missing (ψ x)
      rw [hψ x] at h2
      exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
    have h1 := K.tail x
    have h2 := L.tail (ψ x)
    rw [hψ x, hm] at h2
    exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
  · apply hLinj
    rw [hψ, K.root, L.root]

/-- equal classes give partial isomorphisms of every radius between late stage restrictions (no infinite iso) -/
theorem exists_restrPartIso_of_ballOfSub_eq {ζ ζ' : ℕ → Step} {D X D' X' : Set ℕ} {e e' : ℕ} {c : LocalMap}
    (h : ballOfSub ζ D X e = some c) (h' : ballOfSub ζ' D' X' e' = some c) (r : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ᶠ k' in Filter.atTop, ∃ f : ℕ → ℕ,
      RestrPartIso r (stageN ζ k) (stageN ζ' k') D X D' X' (2 * e) (2 * e') f ∧ f (2 * e) = 2 * e' := by
  classical
  filter_upwards [ballOfSub_some_spec h r] with k hk
  filter_upwards [ballOfSub_some_spec h' r] with k' hk'
  obtain ⟨N, A, ⟨K⟩, hA⟩ := hk
  obtain ⟨N', A', ⟨K'⟩, hA'⟩ := hk'
  obtain ⟨ι, hι⟩ := exists_partIso_of_ballCls_eq (A := A) (B := A') (r := r) (hA'.trans hA.symm)
  let f : ℕ → ℕ := fun d =>
    if hd : ∃ x, (K.e x).1 = d then (K'.e (ι hd.choose)).1 else 0
  have hf : ∀ x, f (K.e x).1 = (K'.e (ι x)).1 := by
    intro x
    have hd : ∃ y, (K.e y).1 = (K.e x).1 := ⟨x, rfl⟩
    have : hd.choose = x := K.e.injective (Subtype.ext hd.choose_spec)
    simp only [f, dif_pos hd, this]
  refine ⟨f, ⟨N, N', A, A', K, K', ι, hι, fun x _ => (hf x).symm⟩, ?_⟩
  have := hf A.root
  rw [K.root] at this
  rw [this, hι.root, K'.root]

/-- two such isomorphisms of radii `r ≤ R` for the same pair agree on the radius-`r` keep set
(`PartIso.unique` for the isomorphism; stated on dart ids, uniform in the stage). -/
theorem RestrPartIso.agree {r R : ℕ} (hr : r ≤ R) {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f g : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) (hg : RestrPartIso r s s' D X D' X' ρ ρ' g) :
    ∀ d, d < 2 * s.E.length → d / 2 ∈ D → (∃ N A, ∃ K : KSub s D X ρ (A : RFMap N), ∃ x ∈ A.Keep r, (K.e x).1 = d) →
      f d = g d := by
  intro d _ _ ⟨N0, A0, K0, x, hx, hxd⟩
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  obtain ⟨M, M', B, B', L, L', κ, hκ, hgκ⟩ := hg
  obtain ⟨ψ1, hψ1, e1⟩ := ksub_partIso K0 K r
  obtain ⟨ψ2, hψ2, e2⟩ := ksub_partIso K0 L r
  obtain ⟨χ, hχ, e3⟩ := ksub_partIso K' L' r
  have hx1 : ψ1 x ∈ A.Keep r := hψ1.maps_keep hx
  have hx2 : ψ2 x ∈ B.Keep r := hψ2.maps_keep hx
  have hfd : f d = (K'.e (ι (ψ1 x))).1 := by
    rw [hfι _ (PartIso.Keep_mono A hr hx1), e1, hxd]
  have hgd : g d = (L'.e (κ (ψ2 x))).1 := by
    rw [hgκ _ hx2, e2, hxd]
  have hcomp1 : PartIso A0 B' r (χ ∘ ι ∘ ψ1) := hψ1.comp ((hι.mono hr).comp hχ)
  have hcomp2 : PartIso A0 B' r (κ ∘ ψ2) := hψ2.comp hκ
  have := hcomp1.unique hcomp2 x hx
  simp only [Function.comp] at this
  rw [hfd, hgd, ← this, e3]

end BipolarBusemann

end
