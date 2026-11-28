module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaVtx
public import BipolarBusemann.Internal.Section4.BetaLOut
public import BipolarBusemann.Internal.Boundary.FaceEx
public import BipolarBusemann.Internal.LocalLimit.PropsGlue
public import BipolarBusemann.Internal.LocalLimit.BallWindow
public import BipolarBusemann.Internal.Infinite.LocalInt
public import BipolarBusemann.Internal.Infinite.OrbitVtx
public import BipolarBusemann.Internal.Infinite.PlaneConst

/-!
# The rotation system at a vertex of `M_{-∞,∞}` (packet B2, S41.2)

For a vertex `v = [(j, σ)]` of the whole-plane map, `ring_exists` produces the counterclockwise
successor relation `N` on the darts `(t, b)` at `v` (`b = false`: the tail dart of `λ_t`, `b = true`:
the head dart), read in an interior stage `m_{a₀, a₀+k₀}`:

* `N d d'` implies that `d'` is the dart following `d` around `v` and that the face on the left of `d`
  is the face on the right of `d'` (`dartLeftFace`, `dartRightFace`);
* any two darts at `v` are joined by a chain of `N`;
* every dart at `v` has an `N`-successor;
* an outgoing dart followed by an incoming dart is the leftmost outgoing dart.
-/

@[expose] public section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

open KState BipolarBusemann.Internal.LocalLimit.PropsInOut Internal.LocalLimit.Ball
open Internal.LocalLimit.PropsGlue (eqv_glue)

theorem faceIdOfDart_phiInv {s : KState} (hs : Good s) (hsh : FacesShape s) {d p : ℕ}
    (hd : d < 2 * s.E.length) (hno : d ∉ s.outerCycle) (hp : s.phiInv? d = some p) :
    faceIdOfDart s d = faceIdOfDart s p := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs hd hno
  obtain ⟨lam, T, hl, -⟩ := hsh rl hrl
  have hc := KState.faceCycle_mem_cycles hrl
  unfold KState.phiInv? at hp
  obtain ⟨c, hcfind, hcp⟩ := Option.bind_eq_some_iff.mp hp
  have hcmem := List.mem_of_find?_eq_some hcfind
  have hdc : d ∈ c := by simpa using List.find?_some hcfind
  have hnd : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  have hcc : c = KState.faceCycle rl := CycPart.cyc_unique hnd hcmem hc hdc hdl
  have hpl : p ∈ c := List.mem_of_mem_drop (List.mem_of_mem_head? hcp)
  rw [hcc] at hpl
  rw [KState.faceIdOfDart_eq hs hsh hrl hl hdl, KState.faceIdOfDart_eq hs hsh hrl hl hpl]


theorem leftOut_eq_of_corner (ζ : ℕ → Step) {k : ℕ} {vid : ℕ} (hv : IntV (stageN ζ k) vid)
    {D : ℕ} (hD : D < 2 * (stageN ζ k).E.length) (hDv : (stageN ζ k).vt D = vid)
    (hDev : D % 2 = 0)
    (hDr : ((kmapCM (stageN ζ k) (good_stageN ζ k)).rot ⟨D, hD⟩).1 % 2 = 1) :
    (stageN ζ k).leftOut vid = some (D / 2) := by
  set s := stageN ζ k with hsdef
  set v := vid with hvdef
  have hs : Good s := good_stageN ζ k
  have hQ := isQ_kmapQ hs (qExtra_stageN ζ k)
  have hF := QMap.fsHyp_of_isQ hQ
  set x : Fin (2 * s.E.length) := ⟨D, hD⟩ with hx
  set z := (kmapCM s hs).rot x with hz
  have hxv : s.vt x.1 = v := hDv
  have hzv : s.vt z.1 = v := by
    rw [hz, Good.vt_rot hs x]; exact hxv
  have hxz : (kmapCM s hs).rot.SameCycle x z := ⟨1, by simp [hz]⟩
  have hxt : (kmapQ s hs).B.tail x := by
    show x.1 % 2 = 0; exact hDev
  have hzt : ¬ (kmapQ s hs).B.tail z := by
    show ¬ (z.1 % 2 = 0); omega
  obtain ⟨d, hdt, hxd, hdn, huniq⟩ := FaceShape.leftmost_out_unique hF hxt hzt hxz
  have hdv : s.vt d.1 = v := (Good.vt_eq_iff hs).mpr hxd |>.symm.trans hxv
  -- presentFwd at the vertex
  have hpf : ∀ d' : Fin (2 * s.E.length), s.vt d'.1 = v → (s.presentFwd d'.1 = true ↔ d'.1 % 2 = 0) := by
    intro d' hd'
    rw [presentFwd_iff d'.2]
    exact ⟨fun h => h.1, fun h => ⟨h, IntV.present hs hv hd' d'.2⟩⟩
  have hrotv : ∀ d' : Fin (2 * s.E.length), s.vt d'.1 = v → s.vt ((kmapCM s hs).rot d').1 = v := by
    intro d' hd'
    rw [Good.vt_rot hs d']; exact hd'
  -- the filter
  have hmem : ∀ y, y ∈ (s.outDarts v).filter s.isLeftOut ↔ y = d.1 := by
    intro y
    simp only [List.mem_filter, mem_outDarts]
    constructor
    · rintro ⟨⟨hy, hpy, hvy⟩, hly⟩
      set Y : Fin (2 * s.E.length) := ⟨y, hy⟩ with hY
      have hYev : Y.1 % 2 = 0 := (hpf Y hvy).mp hpy
      have hnot : y ∉ s.outerCycle := IntV.not_outer hv hvy
      have hxY : (kmapCM s hs).rot.SameCycle x Y := (Good.vt_eq_iff hs).mp (hxv.trans hvy.symm)
      unfold KState.isLeftOut at hly
      rw [leftNb_eq_rot hs Y] at hly
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.not_eq_true'] at hly
      have hYn : ¬ (kmapQ s hs).B.tail ((kmapCM s hs).rot Y) := by
        rcases hly.2 with h | h | h
        · exact absurd h hnot
        · exfalso
          have hfix : (kmapCM s hs).rot Y = Y := Fin.ext h
          have := (hxY.symm.eq_of_left hfix)
          have hYz : (kmapCM s hs).rot.SameCycle Y z := hxY.symm.trans hxz
          have := hYz.eq_of_left hfix
          rw [← this] at hzt
          exact hzt (show Y.1 % 2 = 0 from hYev)
        · intro hh
          have := (hpf _ (hrotv Y hvy)).mpr hh
          rw [h] at this; exact absurd this (by simp)
      exact congrArg Fin.val (huniq Y (show Y.1 % 2 = 0 from hYev) hxY hYn)
    · rintro rfl
      refine ⟨⟨d.2, (hpf d hdv).mpr hdt, hdv⟩, ?_⟩
      unfold KState.isLeftOut
      rw [leftNb_eq_rot hs d]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.not_eq_true']
      refine ⟨(hpf d hdv).mpr hdt, Or.inr (Or.inr ?_)⟩
      by_contra hh
      apply hdn
      have : s.presentFwd ((kmapCM s hs).rot d).1 = true := by simpa using hh
      exact (hpf _ (hrotv d hdv)).mp this
  have hnd := (outDarts_nodup s v).filter s.isLeftOut
  have hfil : (s.outDarts v).filter s.isLeftOut = [d.1] := by
    generalize (s.outDarts v).filter s.isLeftOut = L at hmem hnd
    rcases L with _ | ⟨a, tl⟩
    · exact absurd ((hmem _).mpr rfl) (by simp)
    · have ha : a = d.1 := (hmem a).mp (by simp)
      subst ha
      have : tl = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have := (hmem y).mp (by simp [hy])
        subst this
        exact (List.nodup_cons.mp hnd).1 hy
      rw [this]
  have hdx : d = x := by
    have := huniq x hxt (Equiv.Perm.SameCycle.refl _ _) hzt
    exact this.symm
  have hfil' : (s.outDarts v).filter s.isLeftOut = [D] := by
    rw [hdx] at hfil
    exact hfil
  unfold KState.leftOut
  rw [hfil']


/-- Every dart of the plane at the vertex `[(j, σ)]` is a dart of the stage `m_{a₀, a₀+k₀}` at the
interior vertex, as the dart of `λ_{a₀+i}`. -/
theorem plane_dart_stage {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {j : ℤ} {σ : Bool}
    (hj : a₀ ≤ j) (hjk : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) {t : ℤ} {b : Bool}
    (h : Quot.mk (Glue ξ) (t, b) = Quot.mk (Glue ξ) (j, σ)) :
    ∃ i : ℕ, i ≤ k₀ ∧ t = a₀ + (i : ℤ) ∧
      (stage ξ a₀ k₀).vt (2 * lamId (shiftSeq ξ a₀) i + if b then 1 else 0) =
        endId (shiftSeq ξ a₀) (j - a₀).toNat σ := by
  obtain ⟨a₁, ha₁, hall⟩ := eqv_glue ξ h
  set a : ℤ := min a₁ a₀ with hadef
  have ha1 : a ≤ a₁ := min_le_left _ _
  have ha0 : a ≤ a₀ := min_le_right _ _
  have hat : a ≤ t := le_trans ha1 (le_trans ha₁ (min_le_left _ _))
  have haj : a ≤ j := le_trans ha1 (le_trans ha₁ (min_le_right _ _))
  set δ := (a₀ - a).toNat with hδ
  have hζ : ∀ n, shiftSeq ξ a (δ + n) = shiftSeq ξ a₀ n := fun n => shiftSeq_shift ξ ha0 n
  obtain ⟨π, ψ, hE, hlam, hend⟩ := embed_run (ζ := shiftSeq ξ a₀) (ζ' := shiftSeq ξ a) δ hζ k₀
  set K := max (δ + k₀) (t - a).toNat with hK
  have hloc : Loc (stageN (shiftSeq ξ a₀) k₀) (stageN (shiftSeq ξ a) K) π ψ :=
    loc_comp_id hE.loc (loc_stageN_ext (shiftSeq ξ a) (le_max_left _ _))
  have hs := good_stageN (shiftSeq ξ a₀) k₀
  have hS := good_stageN (shiftSeq ξ a) K
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a₀) hjk σ
  have hint' : IntV (stageN (shiftSeq ξ a₀) k₀) ((stageN (shiftSeq ξ a₀) k₀).vt d0) := by
    rw [hvt]; exact hint
  have htK : (t - a).toNat ≤ K := le_max_right _ _
  set D'' := 2 * lamId (shiftSeq ξ a) (t - a).toNat + (if b then 1 else 0) with hD''
  have hD''lt : D'' < 2 * (stageN (shiftSeq ξ a) K).E.length := by
    have hl := lamId_lt_ext (shiftSeq ξ a) htK
    have hb1 : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    rw [hD'']; omega
  have e1 : (j - a).toNat = δ + (j - a₀).toNat := by omega
  have hv1 : (stageN (shiftSeq ξ a) K).vt D'' = endId (shiftSeq ξ a) (t - a).toNat b :=
    vt_sideDart (shiftSeq ξ a) htK b
  have hv2 : endId (shiftSeq ξ a) (t - a).toNat b = endId (shiftSeq ξ a) (j - a).toNat σ := hall a ha1
  have hv3 : endId (shiftSeq ξ a) (j - a).toNat σ = ψ (endId (shiftSeq ξ a₀) (j - a₀).toNat σ) := by
    rw [e1]; exact hend _ hjk σ
  have hv4 : (stageN (shiftSeq ξ a) K).vt (pD π d0) = ψ ((stageN (shiftSeq ξ a₀) k₀).vt d0) :=
    vt_pD hloc hd0
  have hv'' : (stageN (shiftSeq ξ a) K).vt D'' = (stageN (shiftSeq ξ a) K).vt (pD π d0) := by
    rw [hv1, hv2, hv3, hv4, hvt]
  obtain ⟨D, hD, hDv, hDD⟩ := Loc.orbit hs hS hloc hint' hd0 rfl hD''lt hv''
  have hpres := IntV.present hs hint' hDv hD
  obtain ⟨i, hik, hli⟩ := present_is_lam (shiftSeq ξ a₀) k₀ (D / 2) (by omega) hpres
  have h1 : D'' / 2 = π (D / 2) := by rw [hDD, pD_div]
  have hb1 : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have h2 : D'' / 2 = lamId (shiftSeq ξ a) (t - a).toNat := by rw [hD'']; omega
  have h3 : lamId (shiftSeq ξ a) (t - a).toNat = lamId (shiftSeq ξ a) (δ + i) := by
    rw [← h2, h1, ← hli]; exact hlam i hik
  have h4 := lamId_inj _ h3
  have hpar : D'' % 2 = D % 2 := by rw [hDD, pD_mod]
  refine ⟨i, hik, by omega, ?_⟩
  have hDeq : D = 2 * lamId (shiftSeq ξ a₀) i + (if b then 1 else 0) := by
    have : D'' % 2 = if b then 1 else 0 := by rw [hD'']; omega
    rw [hli]; omega
  rw [← hDeq]
  change (stageN (shiftSeq ξ a₀) k₀).vt D = _
  rw [hDv, hvt]


end BipolarBusemann

end
