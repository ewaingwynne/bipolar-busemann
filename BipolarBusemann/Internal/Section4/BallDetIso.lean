module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkSlice
public import BipolarBusemann.Internal.Section4.RigidHdet

/-!
# `BallDet`, G4 tool: a partial isomorphism of stage restrictions from a dart map (packet BALLDET-F)

`restrPartIso_of_dartMap`: let `K`, `K'` be restrictions (`KSub`) of two states to edge sets `D`, `D'`.  A map `f`
of dart ids which, on the radius-`r` ball of the first restriction, lands in the darts of `D'`, is injective,
carries every rotation step of the first restriction to a first return of the rotation of the second state to
`D'` (`StageNext`), commutes with the edge involution `d ↦ d xor 1`, preserves the parity (forward / backward dart)
and the flags, and maps the root to the root, is a `RestrPartIso` of radius `r`.  This is the converse of the
definition of `RestrPartIso`, in the form used for the corner-by-corner assembly: the hypotheses are statements
about first returns of the stage rotations only.

`ballEq_of_restrPartIso`: consequently the radius-`r` classes of the two restrictions are equal.
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball

/-- **A dart map commuting with the first returns is a partial isomorphism of the restrictions.** -/
theorem restrPartIso_of_dartMap {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' N N' : ℕ} {A : RFMap N}
    {A' : RFMap N'} (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A') (r : ℕ) (f : ℕ → ℕ)
    (hmem : ∀ x ∈ A.Keep r, f (K.e x).1 < 2 * s'.E.length ∧ f (K.e x).1 / 2 ∈ D')
    (hinj : ∀ x ∈ A.Keep r, ∀ y ∈ A.Keep r, f (K.e x).1 = f (K.e y).1 → x = y)
    (hnext : ∀ x ∈ A.Reach r, StageNext s' D' (f (K.e x).1) (f (K.e (A.rot x)).1))
    (hinv : ∀ x ∈ A.Reach r, f ((K.e x).1 ^^^ 1) = f (K.e x).1 ^^^ 1)
    (hpar : ∀ x ∈ A.Keep r, f (K.e x).1 % 2 = (K.e x).1 % 2)
    (hmiss : ∀ x ∈ A.Keep r,
      ((f (K.e x).1 / 2 ∈ X' ∨ (s'.E[f (K.e x).1 / 2]?.map ERec.missing) = some true) ↔
        ((K.e x).1 / 2 ∈ X ∨ (s.E[(K.e x).1 / 2]?.map ERec.missing) = some true)))
    (hroot : f ρ = ρ') :
    RestrPartIso r s s' D X D' X' ρ ρ' f := by
  classical
  let ι : Fin N → Fin N' := fun x =>
    if h : f (K.e x).1 < 2 * s'.E.length ∧ f (K.e x).1 / 2 ∈ D' then K'.e.symm ⟨f (K.e x).1, h⟩
    else A'.root
  have hι : ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = f (K.e x).1 := by
    intro x hx
    simp only [ι, dif_pos (hmem x hx)]
    simp
  have hK'inj : ∀ a b, (K'.e a).1 = (K'.e b).1 → a = b := fun a b h => K'.e.injective (Subtype.ext h)
  have hrk : ∀ x ∈ A.Reach r, x ∈ A.Keep r := fun x hx => Or.inl hx
  have hmissEq : ∀ x ∈ A.Keep r, A'.missing (ι x) = A.missing x := by
    intro x hx
    have h1 := K.missing x
    have h2 := K'.missing (ι x)
    rw [hι x hx] at h2
    exact Bool.eq_iff_iff.2 (h2.trans ((hmiss x hx).trans h1.symm))
  refine ⟨N, N', A, A', K, K', ι, ⟨?_, ?_, ?_, hmissEq, ?_, ?_⟩, hι⟩
  · intro x hx y hy hxy
    apply hinj x hx y hy
    rw [← hι x hx, ← hι y hy, hxy]
  · intro x hx
    apply hK'inj
    have hrx : A.rot x ∈ A.Keep r := hrk _ ((Reach_rot_iff A r x).1 hx)
    rw [hι _ hrx]
    obtain ⟨m, hm, hr1, hy1, hy2, hmin⟩ := hnext x hx
    obtain ⟨m', hm', hr', hmin'⟩ := K'.rot (ι x)
    rw [hι x (hrk x hx)] at hr' hmin'
    exact firstRet_unique hr1 hr' ⟨hy1, hy2⟩ (K'.e (A'.rot (ι x))).2 hmin hmin' hm hm'
  · intro x hx
    apply hK'inj
    have hix : A.edgeInv x ∈ A.Keep r := Or.inr ⟨x, hx, rfl⟩
    rw [hι _ hix, K'.edgeInv, hι x (hrk x hx), K.edgeInv, hinv x hx]
  · intro x hx
    have h1 := K.tail x
    have h2 := K'.tail (ι x)
    rw [hι x hx, hmissEq x hx, hpar x hx] at h2
    exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
  · apply hK'inj
    rw [hι _ (hrk _ (root_mem_Reach A r)), K.root, K'.root, hroot]

/-- A `RestrPartIso` gives equal radius-`r` classes of the two restrictions (for all witnesses). -/
theorem ballCls_eq_of_restrPartIso {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ} {r : ℕ}
    (h : RestrPartIso r s s' D X D' X' ρ ρ' f) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A') : ballCls A' r = ballCls A r := by
  obtain ⟨N0, N0', A0, A0', K0, K0', ι, hι, -⟩ := h
  obtain ⟨ψ, hψ, -⟩ := ksub_partIso K K0 r
  obtain ⟨χ, hχ, -⟩ := ksub_partIso K0' K' r
  exact ((hψ.comp hι).comp hχ).ballCls_eq

/-- **From stage-level partial isomorphisms to `BallEq`.**  If for all late stages `k` of `ζ` and `k'` of `ζ'`
the two restrictions are related by a `RestrPartIso` of radius `r`, the radius-`r` classes of the limits agree. -/
theorem ballEq_of_eventually_restrPartIso {ζ ζ' : ℕ → Step} {D X D' X' : Set ℕ} {e e' r : ℕ}
    (h : ∃ k0 k0' : ℕ, ∀ k, k0 ≤ k → ∀ k', k0' ≤ k' → ∃ f : ℕ → ℕ,
      RestrPartIso r (stageN ζ k) (stageN ζ' k') D X D' X' (2 * e) (2 * e') f) :
    Internal.Section4.BallEq r (ballOfSub ζ D X e) (ballOfSub ζ' D' X' e') := by
  intro c c' hc hc'
  obtain ⟨k0, k0', hk⟩ := h
  obtain ⟨k, hk1, hk2⟩ := ((ballOfSub_some_spec hc r).and (Filter.eventually_ge_atTop k0)).exists
  obtain ⟨k', hk1', hk2'⟩ := ((ballOfSub_some_spec hc' r).and (Filter.eventually_ge_atTop k0')).exists
  obtain ⟨f, hf⟩ := hk k hk2 k' hk2'
  obtain ⟨N, A, ⟨K⟩, hA⟩ := hk1
  obtain ⟨N', A', ⟨K'⟩, hA'⟩ := hk1'
  rw [← hA, ← hA']
  exact (ballCls_eq_of_restrPartIso hf K K').symm

end BipolarBusemann

end
