/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideIso
public import BipolarBusemann.Internal.Quadrant.Prop37SideKSub2
public import BipolarBusemann.Internal.CutGlue.Restrict

/-!
# Prop 3.7, geometry, step 16: evaluation of the side map on a bead (packet G5b; S37.6)

`side_eval`: for a good sample path, a cut stage `m`, the bead `M`, and the side piece `Ml` of the
q-most geodesic with `Ml ≅ A` for a representative `A` of the class `x`, the infinite-side class
`sideMapZ` (as the `MapWM.ofRel` of the stage restrictions) is the finite-side class `sideMapF side s (some x)`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod

variable {ζ : ℕ → Step}

/-- `MapWM.ofRel` depends only on the set of classes it selects. -/
theorem MapWM_ofRel_congr (R1 R2 : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop)
    (h : ∀ c : MapWM, (∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R1 N M ∧ MapWM.mk M hM = c) ↔
      (∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R2 N M ∧ MapWM.mk M hM = c)) :
    MapWM.ofRel R1 = MapWM.ofRel R2 := by
  unfold MapWM.ofRel
  by_cases hex : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R2 N M ∧ MapWM.mk M hM = c
  · have hex1 : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R1 N M ∧ MapWM.mk M hM = c := by
      obtain ⟨c, hc, hu⟩ := hex
      exact ⟨c, (h c).mpr hc, fun y hy => hu y ((h y).mp hy)⟩
    rw [dif_pos hex1, dif_pos hex]
    congr 1
    exact hex.unique ((h _).mp hex1.choose_spec.1) hex.choose_spec.1
  · have hex1 : ¬ ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R1 N M ∧ MapWM.mk M hM = c := by
      rintro ⟨c, hc, hu⟩
      exact hex ⟨c, (h c).mp hc, fun y hy => hu y ((h y).mpr hy)⟩
    rw [dif_neg hex1, dif_neg hex]

theorem mapWM_mk_eq {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) (hM' : M'.toCombinatorialMap.IsPlanar ∧ M'.IsAcyclic)
    (h : DIso M M') : MapWM.mk M hM = MapWM.mk M' hM' :=
  Quotient.sound ⟨h⟩

theorem DsetZ_lt (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) {p : ℕ → ℕ} (side : Bool) (s : ℕ) {u : ℕ}
    (hu : bdyVtxZ ζ side s = some u) (hul : u < (stageN ζ m).nv) {e : ℕ} (he : e ∈ DsetZ ζ side p s) :
    e < m + 1 := by
  obtain ⟨-, hact, a, b, u', ha, hb, hu', h1, h2⟩ := he
  rw [hu] at hu'
  obtain rfl := Option.some.inj hu'
  exact edge_lt_of_ends_lt hg hc hact ha hb (ancestor_lt hg hc h1 hul) (ancestor_lt hg hc h2 hul)

/-- **Evaluation of the side map on a bead.** -/
theorem side_eval (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {N Nl : ℕ}
    {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M) (K : KIso (stageN ζ m) M)
    {g : List (Fin N)} (hgt : ∀ d ∈ g, M.tail d) {p : ℕ → ℕ}
    (hP : ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, eid K d = e)) (side : Bool)
    {Ml : DirectedMapWithMissing (Fin Nl)} {ι : Fin Nl ↪ Fin N} (hR : IsRestriction M Ml ι)
    (hr : Set.range ι = SideDarts M g side) (s : ℕ) (u0 : MapVertex Ml)
    (hu0 : bdyVtxZ ζ side s = some (phiV K hR u0)) (hu0' : ∀ u, bdyVtxF Ml side s u ↔ u = u0)
    {e0 : ℕ} (he0 : markEdgeZ ζ side = some e0) {y0 : Fin Nl} (hy0 : bdyDartF side Ml y0)
    (hyK : (K.e (ι y0)).1 = 2 * e0 + (if side then 0 else 1)) (hbl : IsBipolar Ml)
    {x : MAll} {A : Rep x.1 x.2.1 x.2.2.1} (hxA : x.2.2.2 = Quotient.mk (isoSetoid _ _ _) A)
    (φ : DIso A.1 Ml) :
    MapWM.ofRel (fun _ M0 => ∃ e0z, markEdgeZ ζ side = some e0z ∧
      ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅
        (2 * e0z + (if side then 0 else 1)) M0)) = MapWM.ofRel (sideRel x side s) := by
  have hmissM : ∀ f, ¬ Ml.missing f := fun f hf => hb.noMissing _ ((hR.2.2.1 f).mp hf)
  have hS : ∀ x ∈ (dslF Ml side s), Ml.edgeInv x ∈ (dslF Ml side s) := by
    rintro d ⟨f, hf, ht, hm, hrest⟩
    refine ⟨f, ?_, ht, hm, hrest⟩
    rcases hf with h | h
    · exact Or.inr (by rw [Ml.edgeInv_invol]; exact h)
    · exact Or.inl h
  have hdict := dsl_dict hg hc K hb.noMissing hgt hP side hR hr s u0 hu0 hu0'
  have hE := E_length_at_cut hg.1 hc.1
  have hnv : phiV K hR u0 < (stageN ζ m).nv := vid_lt K _
  have hDlt : ∀ e, e ∈ DsetZ ζ side p s → e < m + 1 := fun e he =>
    DsetZ_lt hg hc K side s hu0 hnv he
  have hbdy_unique : ∀ {n : ℕ} {A' : DirectedMapWithMissing (Fin n)} (ψ : DIso A' Ml) (w : Fin n),
      bdyDartF side A' w → ψ.e w = y0 := fun ψ w hw => bdyDartF_unique hbl side (bdyDartF_map ψ side hw) hy0
  -- the class of `A'` for any representative
  have hiso : ∀ {A' : Rep x.1 x.2.1 x.2.2.1}, x.2.2.2 = Quotient.mk (isoSetoid _ _ _) A' →
      Nonempty (DIso A'.1 Ml) := by
    intro A' hA'
    have : Quotient.mk (isoSetoid _ _ _) A = Quotient.mk (isoSetoid _ _ _) A' := hxA.symm.trans hA'
    obtain ⟨h1⟩ := Quotient.exact this
    exact ⟨dtrans (dsymm h1) φ⟩
  -- the marker edge
  have hmarkdart : (K.e (ι y0)).1 / 2 = e0 := by rw [hyK]; split_ifs <;> omega
  by_cases hy0S : y0 ∈ (dslF Ml side s)
  · -- the restriction of `Ml` to `(dslF Ml side s)`
    obtain ⟨N1, M1, ι1, hR1, hr1, o1', hι1, hout1⟩ :=
      exists_restriction Ml hmissM (dslF Ml side s) hS y0 hy0S
    -- stage restrictions
    have hK3 : ∀ k, m ≤ k → ∃ K3 : KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅
        (2 * e0 + (if side then 0 else 1)) M1, True := by
      intro k hk
      obtain ⟨K1, hK1⟩ := ksubDM_of_kiso_val hg.1 hc.1 K hk (o := (K.e M.outer).1) rfl
      obtain ⟨K2, hK2⟩ := ksubDM_comp_val (s := stageN ζ k) hR K1
        (D := {e | e < m + 1 ∧ e ∈ SideEdgesHalf ζ (Set.range p) side}) (fun e he => he.1)
        (fun x => by
          have h1 : (K1.e x).1 / 2 = eid K x := by rw [hK1]; rfl
          rw [h1]
          have h2 := eid_mem_iff_range hg.1 hc.1 hc.2 K hb.noMissing hgt hP side hr x
          have hl := eid_lt K hg.1 hc.1 x
          constructor
          · intro h; exact ⟨hl, h2.mpr h⟩
          · intro h; exact h2.mp h.2)
        (o := (K.e (ι Ml.outer)).1) (by rw [hK1])
      obtain ⟨K3, hK3⟩ := ksubDM_comp_val (s := stageN ζ k) hR1 K2 (D := DsetZ ζ side p s)
        (fun e he => ⟨hDlt e he, he.1⟩)
        (fun x => by
          have h1 : (K2.e x).1 / 2 = eid K (ι x) := by rw [hK2, hK1]; rfl
          rw [h1]
          constructor
          · intro h; rw [hr1] at h; exact (hdict x).mpr h
          · intro h; rw [hr1]; exact (hdict x).mp h)
        (o := 2 * e0 + (if side then 0 else 1)) (by
          rw [hK2, hK1, hout1, hι1, hyK])
      exact ⟨K3, trivial⟩
    have hRζ1 : ∃ e0z, markEdgeZ ζ side = some e0z ∧ ∀ᶠ k in Filter.atTop,
        Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅ (2 * e0z + (if side then 0 else 1)) M1) := by
      refine ⟨e0, he0, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      obtain ⟨K3, -⟩ := hK3 k hk
      exact ⟨K3⟩
    -- `M1` as a restriction of `A`
    have hRF1 : sideRel x side s N1 M1 := by
      refine ⟨A, hxA, ι1.trans (dsymm φ).e.toEmbedding, isRestriction_of_diso (dsymm φ) hR1, ?_, ?_⟩
      · ext d
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Set.mem_range]
        constructor
        · rintro ⟨w, rfl⟩
          have h1 : ι1 w ∈ Set.range ι1 := ⟨w, rfl⟩
          rw [hr1] at h1
          exact (dslF_iff φ side s _).mp (by simpa [dsymm] using h1)
        · intro hd
          have h1 := (dslF_iff φ side s d).mpr hd
          rw [← hr1] at h1
          obtain ⟨w, hw⟩ := h1
          exact ⟨w, by simp [dsymm, hw]⟩
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        rw [hout1, hι1]
        exact bdyDartF_map (dsymm φ) side hy0
    -- uniqueness
    have hU1 : ∀ {N0} {M0 : DirectedMapWithMissing (Fin N0)}, (∃ e0z, markEdgeZ ζ side = some e0z ∧
        ∀ᶠ k in Filter.atTop, Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅
          (2 * e0z + (if side then 0 else 1)) M0)) → Nonempty (DIso M0 M1) := by
      rintro N0 M0 ⟨e0z, he0z, hev⟩
      rw [he0] at he0z
      obtain rfl : e0z = e0 := (Option.some.inj he0z).symm
      obtain ⟨k, hk1, ⟨K0⟩⟩ := ((Filter.eventually_ge_atTop m).and hev).exists
      obtain ⟨K3, -⟩ := hK3 k hk1
      exact BeadLink.ksubDM_diso K0 K3
    have hU2 : ∀ {N0} {M0 : DirectedMapWithMissing (Fin N0)}, sideRel x side s N0 M0 →
        Nonempty (DIso M0 M1) := by
      rintro N0 M0 ⟨A', hA', ι', hR', hrg', hmk'⟩
      obtain ⟨ψ⟩ := hiso hA'
      have hR'' := isRestriction_of_diso ψ hR'
      have hrg'' : Set.range (ι'.trans ψ.e.toEmbedding) = (dslF Ml side s) := by
        ext d
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Set.mem_range]
        constructor
        · rintro ⟨w, rfl⟩
          have : ι' w ∈ Set.range ι' := ⟨w, rfl⟩
          rw [hrg'] at this
          exact (dslF_iff ψ side s _).mpr this
        · intro hd
          have : ψ.e.symm d ∈ dslF A'.1 side s := by
            rw [← dslF_iff ψ side s]; simpa using hd
          rw [← hrg'] at this
          obtain ⟨w, hw⟩ := this
          exact ⟨w, by rw [hw]; simp⟩
      have hmk'' : ψ.e (ι' M0.outer) = y0 := hbdy_unique ψ _ hmk'
      exact restriction_diso hR'' hR1 (hrg''.trans hr1.symm) (d₁ := M0.outer) (d₂ := o1')
        (by simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]; rw [hmk'', hι1])
        (Equiv.Perm.SameCycle.refl _ _) (by rw [← hout1]; exact Equiv.Perm.SameCycle.refl _ _)
    refine MapWM_ofRel_congr _ _ (fun c => ⟨?_, ?_⟩)
    · rintro ⟨N0, M0, hM0, hR0, rfl⟩
      obtain ⟨d⟩ := hU1 hR0
      have hM1 : M1.toCombinatorialMap.IsPlanar ∧ M1.IsAcyclic :=
        ⟨isPlanar_of_diso d hM0.1, isAcyclic_of_diso d hM0.2⟩
      exact ⟨N1, M1, hM1, hRF1, (mapWM_mk_eq hM0 hM1 d).symm⟩
    · rintro ⟨N0, M0, hM0, hR0, rfl⟩
      obtain ⟨d⟩ := hU2 hR0
      have hM1 : M1.toCombinatorialMap.IsPlanar ∧ M1.IsAcyclic :=
        ⟨isPlanar_of_diso d hM0.1, isAcyclic_of_diso d hM0.2⟩
      exact ⟨N1, M1, hM1, hRζ1, (mapWM_mk_eq hM0 hM1 d).symm⟩
  · -- the marker is not in the submap: both relations are empty
    refine MapWM_ofRel_congr _ _ (fun c => ⟨?_, ?_⟩)
    · rintro ⟨N0, M0, hM0, ⟨e0z, he0z, hev⟩, rfl⟩
      exfalso
      rw [he0] at he0z
      have hee : e0z = e0 := (Option.some.inj he0z).symm
      obtain ⟨k, hk1, ⟨K0⟩⟩ := ((Filter.eventually_ge_atTop m).and hev).exists
      have h2 := (K0.e M0.outer).2.2
      rw [K0.outer] at h2
      have h3 : e0 ∈ DsetZ ζ side p s := by
        have : (2 * e0z + (if side then 0 else 1)) / 2 = e0 := by rw [hee]; split_ifs <;> omega
        simpa [this] using h2
      apply hy0S
      rw [← hdict y0]
      rw [show eid K (ι y0) = e0 from hmarkdart]
      exact h3
    · rintro ⟨N0, M0, hM0, ⟨A', hA', ι', hR', hrg', hmk'⟩, rfl⟩
      exfalso
      obtain ⟨ψ⟩ := hiso hA'
      have hw : ι' M0.outer ∈ dslF A'.1 side s := by rw [← hrg']; exact ⟨_, rfl⟩
      have := hbdy_unique ψ _ hmk'
      apply hy0S
      rw [← this]
      exact dslF_map ψ side s hw

end BipolarBusemann.Internal.Quadrant

end
