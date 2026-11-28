/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37DictRead

/-!
# Prop 3.7, the side piece of a bead is the finite side at its boundary length (packet G6b; G4)

`BeadPiece.exists_pinned`: the side piece `Ml` of the bead of a cut stage `m`, with the external dart moved
to the boundary dart of the root edge, is a bipolar map which is a `KSubDM` restriction of every stage
`k ≥ m` to the edge set `DsetZ ζ side p (bdyLen ζ m side)`, and has `Qroot` dart of stage dart `2 * p 0`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod
  BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

theorem ksubdm_cast_val {s : KState} {N : ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {S S' : Set ℕ} (h : S = S') (K : KSubDM s S ∅ o M) (x : Fin N) :
    ((h ▸ K : KSubDM s S' ∅ o M).e x).1 = (K.e x).1 := by
  subst h; rfl

theorem BeadPiece.exists_pinned {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)
    (hg : BeadGood ζ) (hc : IsCut ζ m) :
    ∃ (Mp : DirectedMapWithMissing (Fin BP.Nl)) (_ : Mp.toCombinatorialMap.IsPlanar ∧ Mp.IsAcyclic)
      (g0 : Fin BP.Nl) (e0 : ℕ), IsBipolar Mp ∧ Qroot side Mp g0 ∧ markEdgeZ ζ side = some e0 ∧
      ∀ k, m ≤ k → ∃ K3 : KSubDM (stageN ζ k) (DsetZ ζ side BP.p (bdyLen ζ m side)) ∅
        (2 * e0 + (if side then 0 else 1)) Mp, (K3.e g0).1 = 2 * BP.p 0 := by
  obtain ⟨g0, hQ, hval⟩ := BP.exists_root hg hc
  have hLR : 0 < (stageN ζ m).LR.length := List.length_pos_iff.mpr (inv_stageN ζ m).lrne
  obtain ⟨yy, e0, he0, hyyval, hyyouter⟩ : ∃ (yy : Fin BP.Nl) (e0 : ℕ), markEdgeZ ζ side = some e0 ∧
      (BP.K.e (BP.ι yy)).1 = 2 * e0 + (if side then 0 else 1) ∧ BP.Ml.IsOuter yy := by
    cases side
    · obtain ⟨z0, hrot, hz0K⟩ := BP.exists_rot_link_right hg hc hQ
      refine ⟨z0, (stageN ζ m).LR[0]'hLR, ?_, by simpa using hz0K, ?_⟩
      · unfold markEdgeZ
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lrEntry_eq ζ hLR]
      · have hφ : BP.Ml.toCombinatorialMap.faceSucc z0 = g0 := by
          change BP.Ml.rot.symm (BP.Ml.edgeInv z0) = g0
          rw [← hrot]; simp
        have := hQ.2
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [← outer_faceSucc_iff, hφ]; exact this
    · obtain ⟨y0, hrot, hy0K⟩ := BP.exists_rot_link_left hg hc hQ
      refine ⟨y0, (stageN ζ m).UL[0]'(ul_pos hg m), ?_, by simpa using hy0K, ?_⟩
      · unfold markEdgeZ
        simp only [↓reduceIte]
        rw [ulEntry_at_cut hg.1 hc.1 hc.2 (ul_pos hg m)]
        simp
      · have hφ : BP.Ml.toCombinatorialMap.faceSucc (BP.Ml.edgeInv g0) = y0 := by
          change BP.Ml.rot.symm (BP.Ml.edgeInv (BP.Ml.edgeInv g0)) = y0
          rw [BP.Ml.edgeInv_invol, ← hrot]; simp
        have := hQ.2
        simp only [↓reduceIte] at this
        rw [← hφ, outer_faceSucc_iff]; exact this
  let Mp : DirectedMapWithMissing (Fin BP.Nl) :=
    { BP.Ml with outer := yy, missing_outer := fun d hd => absurd hd (BP.hbl.noMissing d) }
  let hdiso : DIso BP.Ml Mp :=
    { e := Equiv.refl _
      edgeInv := fun _ => rfl
      rot := fun _ => rfl
      missing := fun _ => Iff.rfl
      tail := fun _ => Iff.rfl
      outer := fun d => by
        change BP.Ml.toCombinatorialMap.faceSucc.SameCycle BP.Ml.outer d ↔
          BP.Ml.toCombinatorialMap.faceSucc.SameCycle yy d
        have h1 : BP.Ml.toCombinatorialMap.faceSucc.SameCycle BP.Ml.outer yy := hyyouter
        exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩ }
  refine ⟨Mp, ⟨isPlanar_of_diso hdiso BP.hbl.planar, isAcyclic_of_diso hdiso BP.hbl.acyclic⟩, g0, e0,
    isBipolar_of_diso hdiso BP.hbl, (by exact Qroot_map hdiso side hQ), he0, ?_⟩
  intro k hk
  obtain ⟨K1, hK1⟩ := ksubDM_of_kiso_val hg.1 hc.1 BP.K hk (o := (BP.K.e BP.M.outer).1) rfl
  have hD1 := BP.dset_bdyLen hg hc
  obtain ⟨K2, hK2⟩ := ksubDM_comp_val (s := stageN ζ k) (M := Mp) BP.hR K1
    (D := {e | e ∈ SideEdgesHalf ζ (Set.range BP.p) side ∧ e < m + 1}) (fun e he => he.2)
    (fun x => by
      have h1 : (K1.e x).1 / 2 = eid BP.K x := by rw [hK1]; rfl
      rw [h1]
      have h2 := BP.eid_mem hg hc x
      have hl := eid_lt BP.K hg.1 hc.1 x
      constructor
      · intro h; exact ⟨h2.mpr h, hl⟩
      · intro h; exact h2.mp h.1)
    (o := 2 * e0 + (if side then 0 else 1)) (by rw [hK1]; exact hyyval)
  refine ⟨hD1.symm ▸ K2, ?_⟩
  rw [ksubdm_cast_val hD1.symm K2, hK2, hK1]
  exact hval

/-- **Frequent correctness of the readings.** -/
theorem read_frequently (hg : BeadGood ζ) (X : XDPKind) (q side : Bool) {p : ℕ → ℕ}
    (hqg : qGeod q X ζ 0 = some p) {x : LocalMap}
    (hx : ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0) = some x) (r : ℕ) (s0 : ℕ) :
    ∃ s, s0 ≤ s ∧ gRead side r (sideMapZ side q X s ζ) = some (x.1 r) := by
  obtain ⟨m0, -, hc0⟩ := exists_cut_ge hg 0
  obtain ⟨BP0⟩ := BeadPiece.exists hg X q side hc0
  have hp0 : BP0.p = p := Option.some.inj (BP0.hqg.symm.trans hqg)
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  have h0 : edgeEnd ζ (p 0) false = some 0 := by
    have := BP0.edgeEnd_p0 hg hc0
    rwa [hp0] at this
  obtain ⟨x', hx', hspec⟩ := ballOfSub_spec hg _ hD h0
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨M1, hM1⟩ := hspec r
  obtain ⟨Mr, hMr⟩ := gball_cutInt hg r
  obtain ⟨M00, hM00⟩ := gball_cutInt hg 0
  obtain ⟨m, hc, hmge, hlen⟩ := exists_cut_bdyLen_gt hg side s0 (max (max M1 Mr) M00)
  have hmM1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmge
  have hmMr : Mr ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmge
  have hmM00 : M00 ≤ m := le_trans (le_max_right _ _) hmge
  obtain ⟨BP⟩ := BeadPiece.exists hg X q side hc
  have hpp : BP.p = p := Option.some.inj (BP.hqg.symm.trans hqg)
  subst hpp
  have hEm := E_length_at_cut hg.1 hc.1
  have hp0lt := BP.p0_lt hg hc
  have h2m : 2 * BP.p 0 < 2 * (stageN ζ m).E.length := by omega
  have hcI : cutInt ζ m 0 := hM00 m hc hmM00 0 rfl
  obtain ⟨Mp, hMp, g0, e0, hbip, hQ, he0, hK⟩ := BP.exists_pinned hg hc
  refine ⟨bdyLen ζ m side, hlen.le, ?_⟩
  obtain ⟨K3, hg0⟩ := hK m le_rfl
  have hZ : sideMapZ side q X (bdyLen ζ m side) ζ = some (MapWM.mk Mp hMp) := by
    rw [sideMapZ_eq_ofRel X q side _ hqg]
    unfold MapWM.ofRel
    have hex : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
        (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic),
        (∃ e0, markEdgeZ ζ side = some e0 ∧ ∀ᶠ k in Filter.atTop,
          Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side BP.p (bdyLen ζ m side)) ∅
            (2 * e0 + (if side then 0 else 1)) M)) ∧ MapWM.mk M hM = c := by
      refine ⟨MapWM.mk Mp hMp, ⟨_, Mp, hMp, ⟨e0, he0, ?_⟩, rfl⟩, ?_⟩
      · filter_upwards [Filter.eventually_ge_atTop m] with k hk
        obtain ⟨K, -⟩ := hK k hk
        exact ⟨K⟩
      · rintro c ⟨N', M', hM', ⟨e0', he0', hev'⟩, rfl⟩
        rw [he0] at he0'
        obtain rfl : e0' = e0 := (Option.some.inj he0').symm
        obtain ⟨k, hk1, ⟨K'⟩⟩ := ((Filter.eventually_ge_atTop m).and hev').exists
        obtain ⟨K, -⟩ := hK k hk1
        obtain ⟨hh⟩ := BeadLink.ksubDM_diso K' K
        exact mapWM_mk_eq hM' hMp hh
    rw [dif_pos hex]
    congr 1
    exact hex.unique hex.choose_spec.1 ⟨_, Mp, hMp, ⟨e0, he0, by
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      obtain ⟨K, -⟩ := hK k hk
      exact ⟨K⟩⟩, rfl⟩
  rw [hZ, gRead_eq_some side r hMp hbip hQ]
  congr 1
  -- the ball class
  have hvtm : (stageN ζ m).vt (2 * BP.p 0) = 0 := root_vt hg BP hc
  have A1 := ksubdm_to_ksub K3 g0 hg0
  obtain ⟨Nm, Am, ⟨Km⟩⟩ := exists_ksub (KState.good_stageN ζ m) (SideEdgesHalf ζ (Set.range BP.p) side)
    (r0 := 2 * BP.p 0) ⟨h2m, by simpa using hD⟩
  have hD1sub : DsetZ ζ side BP.p (bdyLen ζ m side) ⊆ SideEdgesHalf ζ (Set.range BP.p) side :=
    fun e he => he.1
  have e1 : ballCls Am r = ballCls (dmRF Mp g0) r := by
    refine ksub_ball_eq (KState.good_stageN ζ m) (KState.good_stageN ζ m) A1 Km hD1sub le_rfl r
      (cutInt ζ m) ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (fun _ _ _ => Iff.rfl)
    · intro y hy
      exact hMr m hc hmMr _ (ksub_reach_gball hg A1 hvtm r y hy)
    · intro y hy hv hyD
      refine ⟨hy, ?_⟩
      rw [BP.dset_bdyLen hg hc]
      exact ⟨hyD, by omega⟩
  rw [← e1]
  exact hM1 m hc hmM1 _ _ Km

end BipolarBusemann.Internal.Quadrant

end
