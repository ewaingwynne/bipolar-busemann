module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasSameFirst
public import BipolarBusemann.Internal.Quadrant.BeadRestrictUnique
public import BipolarBusemann.Internal.Quadrant.Prop37SideEval
public import BipolarBusemann.Frozen.Quadrant.sliceMap
public import BipolarBusemann.Frozen.Maps.MapWM_ofRel

/-!
# Stage persistence and uniqueness of finite restrictions (packet B8b, `sliceG` class existence, part 1)

For a finite set `D` of edge ids, a `KSubDM` restriction of a stage `stageN ζ k₀` to `D` persists to every
later stage (new darts never reorder old ones: `firstRet_stageN`), provided the flags of the `D`-edges
are stable.  Two `KSubDM`s for the same data are `DIso` (`ksubDM_diso`).  Hence:

* `ksub_persist`: persistence of `KSubDM` along a first-return extension;
* `ofRel_eq_some_of_ksub`: if one planar acyclic restriction exists at a stage `k₀` after which the flags of `D`
  are stable, the class `MapWM.ofRel (∀ᶠ k, Nonempty (KSubDM (stageN ζ k) D ∅ o ·))` exists and equals it;
* `sliceMap_eq_some_of_ksub`: the same for `sliceMap` with its edge set.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState DirectedDistances.PlanarMap

section Persist

variable {s S : KState}

/-- Iterating the first-return clause: the `m`-th rotation of `s` is a later rotation of `S`, and the
intermediate `S`-iterates which are old darts are intermediate `s`-iterates. -/
theorem firstRet_iter (hs : Good s) (h : SameStart.FirstRet s S) (d : ℕ)
    (hd : d < 2 * s.E.length) (m : ℕ) :
    ∃ T : ℕ, (m = 0 → T = 0) ∧ (0 < m → 0 < T) ∧ S.rotIter? T d = s.rotIter? m d ∧
      ∀ t, 0 < t → t < T → ∀ z, S.rotIter? t d = some z →
        ¬ z < 2 * s.E.length ∨ ∃ i, 0 < i ∧ i < m ∧ s.rotIter? i d = some z := by
  have hex : ∀ i, ∃ y, s.rotIter? i d = some y := by
    intro i
    induction i with
    | zero => exact ⟨d, rfl⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      have hyl := (Internal.Quadrant.rotIter_vt hs i d hd y hy).1
      have := leftNb_eq_rot hs ⟨y, hyl⟩
      exact ⟨_, by simp only [rotIter?, hy, Option.bind_some]; exact this⟩
  induction m with
  | zero =>
    refine ⟨0, fun _ => rfl, fun h => absurd h (by omega), ?_, fun t ht htT => absurd htT (by omega)⟩
    simp [rotIter?]
  | succ m ih =>
    obtain ⟨T, hz0, hpos, hT, hmin⟩ := ih
    obtain ⟨y, hy⟩ := hex m
    have hyl := (Internal.Quadrant.rotIter_vt hs m d hd y hy).1
    obtain ⟨n, hn, hneq, hnmin⟩ := h y hyl
    refine ⟨T + n, fun h => by omega, fun _ => by omega, ?_, ?_⟩
    · rw [rotIter_add, hT, hy]
      simp only [Option.bind_some]
      rw [hneq]
      simp [rotIter?, hy]
    · intro t ht htT z hz
      by_cases h1 : t < T
      · rcases hmin t ht h1 z hz with h' | ⟨i, hi0, hij, hiz⟩
        · exact Or.inl h'
        · exact Or.inr ⟨i, hi0, by omega, hiz⟩
      · by_cases h2 : t = T
        · subst h2
          rw [hT, hy] at hz
          have hz' : z = y := (Option.some.inj hz).symm
          have hm0 : 0 < m := by
            by_contra hm
            have := hz0 (by omega)
            omega
          exact Or.inr ⟨m, hm0, by omega, by rw [hz']; exact hy⟩
        · obtain ⟨t', rfl⟩ : ∃ t', t = T + t' := ⟨t - T, by omega⟩
          rw [rotIter_add, hT, hy] at hz
          simp only [Option.bind_some] at hz
          exact Or.inl (hnmin t' (by omega) (by omega) z hz)

variable {N : ℕ} {D : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- **Persistence of a restriction of a state along a first-return extension.**  A `KSubDM` of `s` for a
set `D` of old edge ids with prescribed (empty) extra missing set is a `KSubDM` of the extension `S`,
provided the flags of the `D`-edges agree. -/
theorem ksub_persist (hs : Good s) (h : SameStart.FirstRet s S)
    (hlt : s.E.length ≤ S.E.length) (hD : ∀ e ∈ D, e < s.E.length)
    (hflag : ∀ e ∈ D, (S.E[e]?.map ERec.missing) = (s.E[e]?.map ERec.missing))
    (K : KSubDM s D ∅ o M) : Nonempty (KSubDM S D ∅ o M) := by
  have hiff : ∀ d : ℕ, (d < 2 * s.E.length ∧ d / 2 ∈ D) ↔ (d < 2 * S.E.length ∧ d / 2 ∈ D) := by
    intro d
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by have := hD _ h2; omega, h2⟩
  let e : Fin N ≃ {d : ℕ // d < 2 * S.E.length ∧ d / 2 ∈ D} :=
    K.e.trans (Equiv.subtypeEquivRight hiff)
  have hev : ∀ x, (e x).1 = (K.e x).1 := fun x => rfl
  refine ⟨⟨e, fun x => by rw [hev, hev]; exact K.edgeInv x, ?_, ?_, ?_, by rw [hev]; exact K.outer⟩⟩
  · intro x
    obtain ⟨m, hm, hrot, hmin⟩ := K.rot x
    have hd : (K.e x).1 < 2 * s.E.length := (K.e x).2.1
    obtain ⟨T, hz0, hpos, hT, hTmin⟩ := firstRet_iter hs h _ hd m
    refine ⟨T, hpos hm, ?_, ?_⟩
    · rw [hev, hT, hrot, hev]
    · intro t ht htT z hz
      rw [hev] at hz
      rcases hTmin t ht htT z hz with h' | ⟨i, hi0, him, hiz⟩
      · rintro ⟨h1, h2⟩
        exact h' (by have := hD _ h2; omega)
      · rintro ⟨h1, h2⟩
        exact hmin i hi0 him z hiz ⟨by have := hD _ h2; omega, h2⟩
  · intro x
    rw [hev]
    have hx := (K.e x).2
    rw [K.missing x]
    have := hflag _ hx.2
    simp only [Set.mem_empty_iff_false, false_or]
    rw [this]
  · intro x
    rw [hev, K.tail x]

end Persist

section OfRel

open Filter

variable {N : ℕ} {D : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The class `MapWM.ofRel` of the eventual `KSubDM` restrictions is the class of a planar acyclic
restriction `M` at a stage `k₀` after which the flags of the (old) `D`-edges are stable. -/
theorem ofRel_eq_some_of_ksub (ζ : ℕ → Step) (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic)
    {k₀ : ℕ} (K : KSubDM (stageN ζ k₀) D ∅ o M)
    (hD : ∀ e ∈ D, e < (stageN ζ k₀).E.length)
    (hflag : ∀ k, k₀ ≤ k → ∀ e ∈ D,
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing)) :
    MapWM.ofRel (fun _ M' => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) D ∅ o M')) =
      some (MapWM.mk M hM) := by
  have hpers : ∀ k, k₀ ≤ k → Nonempty (KSubDM (stageN ζ k) D ∅ o M) := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ksub_persist (good_stageN ζ k₀) (firstRet_stageN ζ k₀ j)
      (stageN_E_mono ζ hk) hD (hflag _ hk) K
  have hR : ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) D ∅ o M) :=
    eventually_atTop.2 ⟨k₀, hpers⟩
  have hex : ∃! c : MapWM, ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N'))
      (hM' : M'.toCombinatorialMap.IsPlanar ∧ M'.IsAcyclic),
      (∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) D ∅ o M')) ∧ MapWM.mk M' hM' = c := by
    refine ⟨MapWM.mk M hM, ⟨N, M, hM, hR, rfl⟩, ?_⟩
    rintro c ⟨N', M', hM', hR', rfl⟩
    obtain ⟨k, hk1, hk2⟩ := (hR.and hR').exists
    obtain ⟨K1⟩ := hk1
    obtain ⟨K2⟩ := hk2
    obtain ⟨e⟩ := BeadLink.ksubDM_diso K1 K2
    exact (Internal.Quadrant.mapWM_mk_eq hM hM' e).symm
  have hsome : MapWM.ofRel (fun _ M' => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) D ∅ o M')) =
      some hex.choose := by
    unfold MapWM.ofRel
    rw [dif_pos hex]
  rw [hsome]
  congr 1
  exact (hex.choose_spec.2 _ ⟨N, M, hM, hR, rfl⟩).symm

/-- **Class existence for `sliceMap` from one planar acyclic restriction.** -/
theorem sliceMap_eq_some_of_ksub (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) {o : ℕ}
    (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) {k₀ : ℕ}
    (K : KSubDM (stageN ζ k₀) ({e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e} ∪
      {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}) ∅ o M)
    (hD : ∀ e ∈ ({e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e} ∪
      {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}),
        e < (stageN ζ k₀).E.length)
    (hflag : ∀ k, k₀ ≤ k → ∀ e ∈ ({e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e} ∪
      {e | ∃ f ∈ R, faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}),
      ((stageN ζ k).E[e]?.map ERec.missing) = ((stageN ζ k₀).E[e]?.map ERec.missing)) :
    sliceMap ζ p q θ R o = some (MapWM.mk M hM) :=
  ofRel_eq_some_of_ksub ζ hM K hD hflag

end OfRel

end BipolarBusemann.Internal.Section4

end
