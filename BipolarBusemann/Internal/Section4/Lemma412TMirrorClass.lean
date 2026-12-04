module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TMirror

/-!
# `HTransportQuad` (packet T6bF-2), part T2: the class form of the mirror transport

* `MirrorRestrPartIso`: the mirror analogue of `RestrPartIso` (a partial isomorphism `PartIso A.mirror A' r ι`
  between the witnesses of two stage restrictions);
* `ksubDM_iff_of_mirrorRestrPartIso`: for every `M`, `M` is a finite restriction of `s` to `E` (root dart `o`) iff
  `M.mirror` is one of `s'` to `E'` (root dart `o' ^^^ 1`);
* `ofRel_map_mirror`: `MapWM.ofRel` and `MapWM.mirror`;
* `ofRel_ksubDM_mirror_congr`: the class of the eventual finite restrictions of `ζ'` to `E'` (root `o' ^^^ 1`) is
  the `MapWM.mirror` of the class for `ζ`, `E` (root `o`), given late mirror `RestrPartIso`s.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball DirectedDistances.PlanarMap KState Filter

/-- A radius-`r` mirror partial isomorphism between two stage restrictions, read on dart ids `f`. -/
def MirrorRestrPartIso (r : ℕ) (s s' : KState) (D X D' X' : Set ℕ) (ρ ρ' : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (N N' : ℕ) (A : RFMap N) (A' : RFMap N') (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A')
    (ι : Fin N → Fin N'), PartIso A.mirror A' r ι ∧ ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = f (K.e x).1

theorem RFMapOn_mirror_mirror {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) :
    A.mirror.mirror = A := by
  unfold RFMapOn.mirror
  cases A
  simp

/-- The partial isomorphism the other way, for the mirror. -/
theorem PartIso.mirror_symm {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'} (h : PartIso A.mirror B r ι) :
    ∃ κ : D' → D, PartIso B.mirror A r κ ∧ ∀ d ∈ A.Keep r, κ (ι d) = d := by
  obtain ⟨κ, hκ, hl⟩ := h.symm
  refine ⟨κ, ?_, fun d hd => hl d (by rw [RFMapOn.Keep_mirror]; exact hd)⟩
  have := hκ.mirror_both
  rwa [RFMapOn_mirror_mirror] at this

/-- **Two-sided mirror transport of finite stage restrictions.** -/
theorem ksubDM_iff_of_mirrorRestrPartIso {s s' : KState} {D0 D0' E E' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    {r R : ℕ} (hrR : r + 1 ≤ R) (hf : MirrorRestrPartIso R s s' D0 ∅ D0' ∅ ρ ρ' f) (hE : E ⊆ D0)
    (hE' : E' ⊆ D0')
    (hreach : ∀ e0 ∈ E, ∃ d, SideReachId s D0 ∅ ρ r d ∧ d / 2 = e0)
    (hreach' : ∀ e0 ∈ E', ∃ d, SideReachId s' D0' ∅ ρ' r d ∧ d / 2 = e0)
    (hmap : ∀ d, SideReachId s D0 ∅ ρ R d → (d / 2 ∈ E ↔ f d / 2 ∈ E'))
    {o o' : ℕ} (hoR : SideReachId s D0 ∅ ρ R o) (hfo : f o = o')
    {Nm : ℕ} (M : DirectedMapWithMissing (Fin Nm)) :
    Nonempty (KSubDM s E ∅ o M) ↔ Nonempty (KSubDM s' E' ∅ (o' ^^^ 1) M.mirror) := by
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
  constructor
  · rintro ⟨K1⟩
    exact ksubDM_transport_mirror K K' hrR hι hE hE' hreachW hreachW' hmapW hoW K1
  · rintro ⟨K1⟩
    obtain ⟨κ, hκ, hκι⟩ := hι.mirror_symm
    have hreachι : A'.Reach R = ι '' A.Reach R := by
      have := hι.reach_image R le_rfl
      rwa [RFMapOn.Reach_mirror] at this
    have hmapW' : ∀ y ∈ A'.Reach R, ((K'.e y).1 / 2 ∈ E' ↔ (K.e (κ y)).1 / 2 ∈ E) := by
      intro y hy
      rw [hreachι] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hκι x (Or.inl hx)]
      exact (hmapW x hx).symm
    obtain ⟨x1, hx1, hx1o⟩ := (sideReachId_iff K R o).1 hoR
    have hinvι : ι (A.edgeInv x1) = A'.edgeInv (ι x1) := hι.inv x1 (by rw [RFMapOn.Reach_mirror]; exact hx1)
    have hoW' : ∀ y0 ∈ A'.Reach R, (K'.e y0).1 = o' ^^^ 1 → (K.e (κ y0)).1 = o ^^^ 1 := by
      intro y0 _ h
      have : y0 = ι (A.edgeInv x1) := by
        apply K'.e.injective
        apply Subtype.ext
        rw [hinvι, K'.edgeInv, hoW x1 hx1 hx1o, h]
      rw [this, hκι _ (Or.inr ⟨x1, hx1, rfl⟩), K.edgeInv, hx1o]
    have := ksubDM_transport_mirror K' K hrR hκ hE' hE hreachW' hreachW hmapW' hoW' K1
    rw [DirectedMapWithMissing.mirror_mirror, KState.xor1_xor1] at this
    exact this

theorem ofRel_map_mirror (R R' : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop)
    (h : ∀ N M, R' N M ↔ R N M.mirror) : MapWM.ofRel R' = (MapWM.ofRel R).map MapWM.mirror := by
  classical
  have hP : ∀ c : MapWM, (∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R' N M ∧ MapWM.mk M hM = c) ↔
      (∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c.mirror) := by
    intro c
    constructor
    · rintro ⟨N, M, hM, hR, rfl⟩
      exact ⟨N, M.mirror, ⟨(CombinatorialMap.isPlanar_mirror_iff _).2 hM.1,
        (DirectedMapWithMissing.mirror_isAcyclic_iff M).2 hM.2⟩, (h N M).1 hR, (MapWM.mirror_mk M hM).symm⟩
    · rintro ⟨N, M, hM, hR, hc⟩
      refine ⟨N, M.mirror, ⟨(CombinatorialMap.isPlanar_mirror_iff _).2 hM.1,
        (DirectedMapWithMissing.mirror_isAcyclic_iff M).2 hM.2⟩, (h N M.mirror).2 (by
          rw [DirectedMapWithMissing.mirror_mirror]; exact hR), ?_⟩
      rw [← MapWM.mirror_mk M hM, hc, MapWM.mirror_mirror]
  have hiff : (∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R' N M ∧ MapWM.mk M hM = c) ↔
      (∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c) := by
    refine (existsUnique_congr hP).trans ?_
    exact Equiv.existsUnique_congr MapWM.mirrorEquiv (fun a => Iff.rfl)
  unfold MapWM.ofRel
  by_cases hex : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c
  · have hex' := hiff.2 hex
    simp only [hex, hex', ↓reduceDIte]
    have h1 := (hP _).1 hex'.choose_spec.1
    have h2 : hex'.choose.mirror = hex.choose := hex.unique h1 hex.choose_spec.1
    show some hex'.choose = some hex.choose.mirror
    rw [← h2, MapWM.mirror_mirror]
  · have hex' : ¬ ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R' N M ∧ MapWM.mk M hM = c :=
      fun H => hex (hiff.1 H)
    simp only [hex, hex', ↓reduceDIte]
    rfl

open Filter in
/-- **The class form of the mirror transport.** -/
theorem ofRel_ksubDM_mirror_congr {ζ ζ' : ℕ → Step} {D0 D0' E E' : Set ℕ} {e e' o o' r R : ℕ}
    (hrR : r + 1 ≤ R) (hE : E ⊆ D0) (hE' : E' ⊆ D0')
    (hreach : ∀ᶠ k in atTop, ∀ e0 ∈ E, ∃ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) r d ∧ d / 2 = e0)
    (hreach' : ∀ᶠ k in atTop, ∀ e0 ∈ E', ∃ d, SideReachId (stageN ζ' k) D0' ∅ (2 * e') r d ∧ d / 2 = e0)
    (hiso : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso R (stageN ζ k) (stageN ζ' k') D0 ∅ D0' ∅ (2 * e) (2 * e') f ∧
      (∀ d, SideReachId (stageN ζ k) D0 ∅ (2 * e) R d → (d / 2 ∈ E ↔ f d / 2 ∈ E')) ∧
      SideReachId (stageN ζ k) D0 ∅ (2 * e) R o ∧ f o = o') :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ' k) E' ∅ (o' ^^^ 1) M)) =
      (MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) E ∅ o M))).map
        MapWM.mirror := by
  refine ofRel_map_mirror _ _ (fun Nm M => ?_)
  have key : ∀ (M : DirectedMapWithMissing (Fin Nm)),
      (∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) E ∅ o M)) ↔
        (∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ' k) E' ∅ (o' ^^^ 1) M.mirror)) := by
    intro M
    constructor
    · intro H
      obtain ⟨k0, hk0, hI, hr⟩ := (H.and (hiso.and hreach)).exists
      filter_upwards [hI, hreach'] with k' hk' hr'
      obtain ⟨f, hf, hmap, hoR, hfo⟩ := hk'
      exact (ksubDM_iff_of_mirrorRestrPartIso hrR hf hE hE' hr hr' hmap hoR hfo M).1 hk0
    · intro H'
      filter_upwards [hiso, hreach] with k hk hr
      obtain ⟨k', hH, hI, hr'⟩ := (H'.and (hk.and hreach')).exists
      obtain ⟨f, hf, hmap, hoR, hfo⟩ := hI
      exact (ksubDM_iff_of_mirrorRestrPartIso hrR hf hE hE' hr hr' hmap hoR hfo M).2 hH
  exact ((key M.mirror).trans (by rw [DirectedMapWithMissing.mirror_mirror])).symm

end BipolarBusemann

end
