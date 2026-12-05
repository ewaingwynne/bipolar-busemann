module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TMirrorClass
public import BipolarBusemann.Internal.Section4.RigidTkSlice

/-!
# `HTransport`, part 4: reading an abstract mirror isomorphism of stage restrictions through flags

A mirror partial isomorphism between two stage restrictions (`MirrorRestrPartIso`) obtained from an equality of
classes is abstract.  Its action on edges is read off by comparing it with a mirror partial isomorphism of the
same restrictions with a set `X` of edges flagged missing: the two agree (rigidity only uses `rot`, `edgeInv`
and the root), and the second one preserves the flags.

* `rotInv_agree`: two maps commuting with `rot` and `edgeInv` on `Reach r` that agree at the root agree on
  `Keep r` (the proof of `PartIso.unique`, without the flags).
* `ksub_flag_map`: two `KSub` witnesses of the same stage restriction with different flag sets are related by the
  identity on dart ids, which commutes with `rot`, `edgeInv` and the root.
* `mirrorRestr_flag_agree`: the comparison.
* `mirrorRestr_mem_iff`, `mirrorRestr_edge_eq`: the consequences used for the slices.
* `mirrorRestr_maps_reach`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball DirectedDistances.PlanarMap KState Filter

section Agree

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem rotInv_agree {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {f g : D → D'}
    (hf : ∀ d ∈ A.Reach r, f (A.rot d) = B.rot (f d))
    (hfi : ∀ d ∈ A.Reach r, f (A.edgeInv d) = B.edgeInv (f d))
    (hg : ∀ d ∈ A.Reach r, g (A.rot d) = B.rot (g d))
    (hgi : ∀ d ∈ A.Reach r, g (A.edgeInv d) = B.edgeInv (g d))
    (hroot : f A.root = g A.root) : ∀ d ∈ A.Keep r, f d = g d := by
  have hR : ∀ j ≤ r, ∀ d ∈ A.Reach j, f d = g d := by
    intro j
    induction j with
    | zero =>
      intro _ d hd
      exact PartIso.sameCycle_agree hf hg (root_mem_Reach A r) hroot hd
    | succ j ih =>
      intro hj d hd
      have ih' := ih (by omega)
      rcases hd with hd | ⟨e, he, hcyc⟩
      · exact ih' d hd
      · have heR : e ∈ A.Reach r := Reach_mono A (by omega) he
        have hed : A.edgeInv e ∈ A.Reach r := Reach_mono A hj (mem_Reach_succ_self A he)
        refine PartIso.sameCycle_agree hf hg hed ?_ hcyc
        rw [hfi e heR, hgi e heR, ih' e he]
  rintro d (hd | ⟨e, he, rfl⟩)
  · exact hR r le_rfl d hd
  · rw [hfi e he, hgi e he, hR r le_rfl e he]

end Agree

/-- Two `KSub` witnesses of the same stage restriction, with different flag sets. -/
theorem ksub_flag_map {s : KState} {D X X₂ : Set ℕ} {ρ N N₂ : ℕ} {A : RFMap N} {A₂ : RFMap N₂}
    (K : KSub s D X ρ A) (L : KSub s D X₂ ρ A₂) :
    ∃ φ : Fin N → Fin N₂, (∀ x, (L.e (φ x)).1 = (K.e x).1) ∧ (∀ x, φ (A.rot x) = A₂.rot (φ x)) ∧
      (∀ x, φ (A.edgeInv x) = A₂.edgeInv (φ x)) ∧ φ A.root = A₂.root := by
  let φ : Fin N → Fin N₂ := fun x => L.e.symm ⟨(K.e x).1, (K.e x).2⟩
  have hφ : ∀ x, (L.e (φ x)).1 = (K.e x).1 := fun x => by simp [φ]
  have hLinj : ∀ a b, (L.e a).1 = (L.e b).1 → a = b := fun a b h => L.e.injective (Subtype.ext h)
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · intro x
    apply hLinj
    obtain ⟨m, hm, hr, hmin⟩ := K.rot x
    obtain ⟨m', hm', hr', hmin'⟩ := L.rot (φ x)
    rw [hφ x] at hr' hmin'
    have := firstRet_unique hr hr' (K.e (A.rot x)).2 (L.e (A₂.rot (φ x))).2 hmin hmin' hm hm'
    rw [hφ, this]
  · intro x
    apply hLinj
    rw [hφ, K.edgeInv, L.edgeInv, hφ]
  · apply hLinj
    rw [hφ, K.root, L.root]

/-- **Comparison of an unflagged and a flagged mirror partial isomorphism of the same stage restrictions.** -/
theorem mirrorRestr_flag_agree {R : ℕ} {s s' : KState} {D D' X X' : Set ℕ} {ρ ρ' : ℕ} {f₀ f₁ : ℕ → ℕ}
    (h0 : MirrorRestrPartIso R s s' D ∅ D' ∅ ρ ρ' f₀) (h1 : MirrorRestrPartIso R s s' D X D' X' ρ ρ' f₁)
    {d : ℕ} (hd : SideReachId s D ∅ ρ R d) :
    f₁ d = f₀ d ∧
      ((s'.E[f₀ d / 2]?.map ERec.missing = some true) ↔ (s.E[d / 2]?.map ERec.missing = some true)) ∧
      ((f₀ d / 2 ∈ X' ∨ s'.E[f₀ d / 2]?.map ERec.missing = some true) ↔
        (d / 2 ∈ X ∨ s.E[d / 2]?.map ERec.missing = some true)) ∧
      (¬ (s.E[d / 2]?.map ERec.missing = some true) → f₀ d % 2 = d % 2) := by
  obtain ⟨N₀, N₀', A₀, A₀', K₀, K₀', ι₀, hι₀, hf₀⟩ := h0
  obtain ⟨N₁, N₁', A₁, A₁', K₁, K₁', ι₁, hι₁, hf₁⟩ := h1
  obtain ⟨x, hx, rfl⟩ := (sideReachId_iff K₀ R d).1 hd
  obtain ⟨φ, hφ, hφr, hφi, hφroot⟩ := ksub_flag_map K₀ K₁
  obtain ⟨φ', hφ', hφr', hφi', hφroot'⟩ := ksub_flag_map K₀' K₁'
  have hφinv : ∀ y, φ (A₀.rot⁻¹ y) = A₁.rot⁻¹ (φ y) := by
    intro y
    have := hφr (A₀.rot⁻¹ y)
    have h2 : A₀.rot (A₀.rot⁻¹ y) = y := by simp
    rw [h2] at this
    rw [this]
    simp
  have hRe := Reach_image A₀.mirror A₁.mirror R φ (fun y _ => hφinv y) (fun y _ => hφi y) hφroot
  have hxm : x ∈ A₀.mirror.Reach R := by rw [A₀.Reach_mirror]; exact hx
  have hφx : ∀ y ∈ A₀.mirror.Reach R, φ y ∈ A₁.mirror.Reach R := fun y hy => by
    rw [hRe R le_rfl]; exact ⟨y, hy, rfl⟩
  have agree := rotInv_agree (A := A₀.mirror) (B := A₁') (r := R) (f := fun y => ι₁ (φ y))
    (g := fun y => φ' (ι₀ y))
    (fun y hy => by
      show ι₁ (φ (A₀.rot⁻¹ y)) = _
      rw [hφinv]; exact hι₁.rot (φ y) (hφx y hy))
    (fun y hy => by
      show ι₁ (φ (A₀.edgeInv y)) = _
      rw [hφi]; exact hι₁.inv (φ y) (hφx y hy))
    (fun y hy => by
      show φ' (ι₀ (A₀.mirror.rot y)) = _
      rw [hι₀.rot y hy, hφr'])
    (fun y hy => by
      show φ' (ι₀ (A₀.mirror.edgeInv y)) = _
      rw [hι₀.inv y hy, hφi'])
    (by
      show ι₁ (φ A₀.root) = φ' (ι₀ A₀.root)
      rw [hφroot, show ι₀ A₀.root = A₀'.root from hι₀.root, hφroot']
      exact hι₁.root)
  have hxK : x ∈ A₀.mirror.Keep R := Or.inl hxm
  have hag : ι₁ (φ x) = φ' (ι₀ x) := agree x hxK
  have hxK0 : x ∈ A₀.Keep R := Or.inl hx
  have hφxK : φ x ∈ A₁.Keep R := by
    have := hφx x hxm
    rw [A₁.Reach_mirror] at this
    exact Or.inl this
  have hφxKm : φ x ∈ A₁.mirror.Keep R := Or.inl (hφx x hxm)
  have id1 : f₁ (K₀.e x).1 = f₀ (K₀.e x).1 := by
    rw [← hf₀ x hxK0, ← hφ x, ← hf₁ (φ x) hφxK, hag, hφ']
  have m0 : (A₀'.missing (ι₀ x) = true) ↔ (A₀.missing x = true) := by
    rw [hι₀.miss x hxK]; exact Iff.rfl
  have e0 := K₀.missing x
  have e0' := K₀'.missing (ι₀ x)
  rw [hf₀ x hxK0] at e0'
  simp only [Set.mem_empty_iff_false, false_or] at e0 e0'
  have hs : (s'.E[f₀ (K₀.e x).1 / 2]?.map ERec.missing = some true) ↔
      (s.E[(K₀.e x).1 / 2]?.map ERec.missing = some true) := e0'.symm.trans (m0.trans e0)
  have m1 : (A₁'.missing (ι₁ (φ x)) = true) ↔ (A₁.missing (φ x) = true) := by
    rw [hι₁.miss (φ x) hφxKm]; exact Iff.rfl
  have e1 := K₁.missing (φ x)
  rw [hφ x] at e1
  have e1' := K₁'.missing (ι₁ (φ x))
  rw [hf₁ (φ x) hφxK, hφ x, id1] at e1'
  refine ⟨id1, hs, e1'.symm.trans (m1.trans e1), fun hnm => ?_⟩
  have t0 : A₀'.tail (ι₀ x) = A₀.tail x := hι₀.tail x hxK
  have k0 := K₀.tail x
  have k0' := K₀'.tail (ι₀ x)
  rw [hf₀ x hxK0] at k0'
  have hA : A₀.missing x = false := by
    cases h : A₀.missing x
    · rfl
    · exact absurd (e0.1 h) hnm
  have hA' : A₀'.missing (ι₀ x) = false := by
    cases h : A₀'.missing (ι₀ x)
    · rfl
    · exact absurd (hs.1 (e0'.1 h)) hnm
  rw [hA] at k0
  rw [hA', t0] at k0'
  have hiff : f₀ (K₀.e x).1 % 2 = 0 ↔ (K₀.e x).1 % 2 = 0 := by
    constructor
    · intro h; exact (k0.1 (k0'.2 ⟨h, rfl⟩)).1
    · intro h; exact (k0'.1 (k0.2 ⟨h, rfl⟩)).1
  omega

/-- The slice membership is preserved, at stages where the edges of `E` and `E'` are present. -/
theorem mirrorRestr_mem_iff {R : ℕ} {s s' : KState} {D D' E E' : Set ℕ} {ρ ρ' : ℕ} {f₀ f₁ : ℕ → ℕ}
    (h0 : MirrorRestrPartIso R s s' D ∅ D' ∅ ρ ρ' f₀) (h1 : MirrorRestrPartIso R s s' D E D' E' ρ ρ' f₁)
    (hE : ∀ e ∈ E, ¬ (s.E[e]?.map ERec.missing = some true))
    (hE' : ∀ e ∈ E', ¬ (s'.E[e]?.map ERec.missing = some true))
    {d : ℕ} (hd : SideReachId s D ∅ ρ R d) : d / 2 ∈ E ↔ f₀ d / 2 ∈ E' := by
  obtain ⟨-, hs, hfl, -⟩ := mirrorRestr_flag_agree h0 h1 hd
  constructor
  · intro h
    rcases hfl.2 (Or.inl h) with h' | h'
    · exact h'
    · exact absurd (hs.1 h') (hE _ h)
  · intro h
    rcases hfl.1 (Or.inl h) with h' | h'
    · exact h'
    · exact absurd (hs.2 h') (hE' _ h)

/-- The image of a dart of a present edge `a`, when `a` and `a'` are the flagged edges. -/
theorem mirrorRestr_edge_eq {R : ℕ} {s s' : KState} {D D' : Set ℕ} {a a' ρ ρ' : ℕ} {f₀ f₁ : ℕ → ℕ}
    (h0 : MirrorRestrPartIso R s s' D ∅ D' ∅ ρ ρ' f₀)
    (h1 : MirrorRestrPartIso R s s' D {a} D' {a'} ρ ρ' f₁)
    (ha : ¬ (s.E[a]?.map ERec.missing = some true))
    {d : ℕ} (hd : SideReachId s D ∅ ρ R d) (hda : d / 2 = a) : f₀ d / 2 = a' ∧ f₀ d % 2 = d % 2 := by
  obtain ⟨-, hs, hfl, hpar⟩ := mirrorRestr_flag_agree h0 h1 hd
  rw [hda] at hs hfl hpar
  refine ⟨?_, hpar ha⟩
  rcases hfl.2 (Or.inl rfl) with h' | h'
  · exact h'
  · exact absurd (hs.1 h') ha

theorem mirrorRestr_maps_reach {R : ℕ} {s s' : KState} {D D' X X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (h : MirrorRestrPartIso R s s' D X D' X' ρ ρ' f) {j : ℕ} (hj : j ≤ R) {d : ℕ}
    (hd : SideReachId s D X ρ j d) : SideReachId s' D' X' ρ' j (f d) := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := h
  obtain ⟨x, hx, rfl⟩ := (sideReachId_iff K j d).1 hd
  refine ⟨N', A', K', ι x, ?_, hfι x (Or.inl (Reach_mono A hj hx))⟩
  rw [hι.reach_image j hj]
  exact ⟨x, by rw [A.Reach_mirror]; exact hx, rfl⟩

end BipolarBusemann

end
