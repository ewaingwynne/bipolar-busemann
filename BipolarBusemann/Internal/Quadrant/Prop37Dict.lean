/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideIso
public import BipolarBusemann.Internal.Quadrant.Prop37SideUniq
public import BipolarBusemann.Internal.Quadrant.Prop37Lambda
public import BipolarBusemann.Internal.CutGlue.PartsIso
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Frozen.Maps.MapWM_mk
public import BipolarBusemann.Frozen.Maps.dmapSetoid

/-!
# Prop 3.7, reading balls off finite sides (packet G6b; G4)

* `dmRF M d`: the rooted flagged rotation system of a finite directed map with missing edges `M`, rooted
  at the dart `d` (forget the planar structure and the external face);
* `Qroot side M d`: `d` is the dart at the source on the external face used as the root of the infinite
  side map: for `side = true` the dart whose reverse is external, for `side = false` the external dart;
* `Qroot_unique`: in a bipolar map such a dart is unique;
* `gRead side r o`: the radius-`r` ball of the finite side `o`, rooted at the `Qroot` dart (when this
  is well defined on the whole isomorphism class); `gRead_eq_some`, `gRead_correct`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue

/-- The rooted flagged rotation system of a finite directed map with missing edges. -/
def dmRF {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : RFMap N where
  edgeInv := M.edgeInv
  inv_invol := M.edgeInv_invol
  inv_ne := M.edgeInv_ne
  rot := M.rot
  missing x := decide (M.missing x)
  tail x := decide (M.tail x)
  missing_inv x := by
    by_cases h : M.missing x
    · simp [h, (M.missing_edgeInv x).mp h]
    · have : ¬ M.missing (M.edgeInv x) := fun h' => h ((M.missing_edgeInv x).mpr h')
      simp [h, this]
  tail_missing x h := by
    have hm : M.missing x := by simpa using h
    simpa using M.tail_missing x hm
  tail_inv x h := by
    have hm : ¬ M.missing x := by simpa using h
    have := M.tail_iff x hm
    by_cases ht : M.tail x
    · have : ¬ M.tail (M.edgeInv x) := this.mp ht
      simp [ht, this]
    · have : M.tail (M.edgeInv x) := by
        by_contra hc
        exact ht (this.mpr hc)
      simp [ht, this]
  root := d

/-- The root of the infinite side map seen in a finite side: the dart at the source on the
external face. -/
def Qroot (side : Bool) {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : Prop :=
  IsSourceV M (dartTailVertex M d) ∧ (if side then M.IsOuter (M.edgeInv d) else M.IsOuter d)

theorem Qroot_map {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (h : DIso M M') (side : Bool) {d : Fin N} (hd : Qroot side M d) : Qroot side M' (h.e d) := by
  refine ⟨?_, ?_⟩
  · rw [← vtxEquiv_tail]; exact (isSourceV_iff h _).mpr hd.1
  · have := hd.2
    cases side
    · simpa using (h.outer d).mp this
    · simp only [↓reduceIte] at this ⊢
      rw [← h.edgeInv]; exact (h.outer _).mp this

def RFIso_dmRF {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (h : DIso M M') (d : Fin N) : RFIso (dmRF M d) (dmRF M' (h.e d)) where
  e := h.e
  edgeInv := h.edgeInv
  rot := h.rot
  missing x := by simp [dmRF, h.missing x]
  tail x := by simp [dmRF, h.tail x]
  root := rfl

theorem Qroot_unique {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hB : IsBipolar M) (side : Bool)
    {d d' : Fin N} (hd : Qroot side M d) (hd' : Qroot side M d') : d = d' := by
  obtain ⟨s, hs, hsu⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  have e1 : dartTailVertex M d = s := hsu _ hd.1
  have e2 : dartTailVertex M d' = s := hsu _ hd'.1
  cases side
  · -- the external dart at the source
    have key : ∀ x : Fin N, dartTailVertex M x = s → M.IsOuter x → M.rot x = a₀ := by
      intro x hx ox
      apply ha₀.2.1
      · rw [vtx_rot']; exact hx
      · have hφ : M.toCombinatorialMap.faceSucc.symm x = M.edgeInv (M.rot x) := by
          rw [Equiv.symm_apply_eq]
          change x = M.rot.symm (M.edgeInv (M.edgeInv (M.rot x)))
          rw [M.edgeInv_invol]; simp
        have : M.IsOuter (M.toCombinatorialMap.faceSucc.symm x) := by
          change M.toCombinatorialMap.faceSucc.SameCycle M.outer _
          have h1 : M.toCombinatorialMap.faceSucc.SameCycle M.outer x := ox
          have hsc : M.toCombinatorialMap.faceSucc.SameCycle (M.toCombinatorialMap.faceSucc.symm x) x :=
            ⟨1, by simp⟩
          exact h1.trans hsc.symm
        rw [hφ] at this
        exact this
    have := (key d e1 (by simpa using hd.2)).trans (key d' e2 (by simpa using hd'.2)).symm
    exact M.rot.injective this
  · exact ha₀.2.1 d e1 (by simpa using hd.2) |>.trans (ha₀.2.1 d' e2 (by simpa using hd'.2)).symm

/-- The ball reading of a finite side: the radius-`r` ball class of any representative rooted at the
`Qroot` dart, if this is the same for all representatives and roots. -/
def gRead (side : Bool) (r : ℕ) (o : Option MapWM) : Option BallClass :=
  if h : ∃! c : BallClass, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (d : Fin N),
      o = some (MapWM.mk M hM) ∧ Qroot side M d ∧ ballCls (dmRF M d) r = c
  then some h.choose else none

theorem gRead_eq_some (side : Bool) (r : ℕ) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (hB : IsBipolar M) {d : Fin N}
    (hQ : Qroot side M d) :
    gRead side r (some (MapWM.mk M hM)) = some (ballCls (dmRF M d) r) := by
  have hex : ∃! c : BallClass, ∃ (N₁ : ℕ) (M₁ : DirectedMapWithMissing (Fin N₁))
      (hM₁ : M₁.toCombinatorialMap.IsPlanar ∧ M₁.IsAcyclic) (d₁ : Fin N₁),
      some (MapWM.mk M hM) = some (MapWM.mk M₁ hM₁) ∧ Qroot side M₁ d₁ ∧
        ballCls (dmRF M₁ d₁) r = c := by
    refine ⟨ballCls (dmRF M d) r, ⟨N, M, hM, d, rfl, hQ, rfl⟩, ?_⟩
    rintro c ⟨N', M', hM', d', ho, hQ', rfl⟩
    have hmk : MapWM.mk M hM = MapWM.mk M' hM' := Option.some.inj ho
    obtain ⟨h⟩ := Quotient.exact hmk
    have hQm := Qroot_map h side hQ
    have hB' := isBipolar_of_diso h hB
    have hd : d' = h.e d := Qroot_unique hB' side hQ' hQm
    subst hd
    exact (Internal.LocalLimit.Ball.ballCls_eq_of_iso _ _ (RFIso_dmRF h d) r)
  unfold gRead
  rw [dif_pos hex]
  congr 1
  exact hex.unique hex.choose_spec.1 ⟨N, M, hM, d, rfl, hQ, rfl⟩

theorem gRead_correct (side : Bool) (r : ℕ) {o : Option MapWM} {c : BallClass}
    (hread : gRead side r o = some c) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (ho : o = some (MapWM.mk M hM)) {d : Fin N}
    (hQ : Qroot side M d) : c = ballCls (dmRF M d) r := by
  unfold gRead at hread
  by_cases hex : ∃! c : BallClass, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (d : Fin N),
      o = some (MapWM.mk M hM) ∧ Qroot side M d ∧ ballCls (dmRF M d) r = c
  · rw [dif_pos hex] at hread
    have := hex.unique hex.choose_spec.1 ⟨N, M, hM, d, ho, hQ, rfl⟩
    rw [← Option.some.inj hread, this]
  · rw [dif_neg hex] at hread
    exact absurd hread (by simp)

end BipolarBusemann.Internal.Quadrant

end
