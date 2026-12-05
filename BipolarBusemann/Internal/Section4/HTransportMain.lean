module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HTransportClass
public import BipolarBusemann.Internal.Section4.Lemma412RRegion
public import BipolarBusemann.Internal.Section4.Lemma412RClass
public import BipolarBusemann.Internal.Section4.SliceRigidRadius
public import BipolarBusemann.Internal.Section4.SliceRegionBasic
public import BipolarBusemann.Internal.Section4.Prop18QMain

/-!
# `HTransport`: the mirror transport of the slices `H_k`

* `rightPath_bdy`: the edges of the rightmost path of `M_{0,∞}(η)` from a boundary vertex `x_j`, `j ≥ 1`, are the
  boundary edges `λ_{τ_{j+m}}` and have the external face on their right.
* `sliceH_mirror_at`: the deterministic statement for one `k ≥ 1`, from H1 (`geodY_mirror`), H3
  (`sliceEdges_mirror`) and the class identity `mirror_class_core`.
* **`hTransport`**: `HTransport W xdp left` (`Lemma412Main.HTransport`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory Relation Filter BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The rightmost path of `M_{0,∞}(η)` from `x_j`, `j ≥ 1`, runs along the boundary. -/
theorem rightPath_bdy {η : ℤ → Step} (hO : OscZ η) (hV : VertexExh η)
    (hright : ∀ (k : ℕ+) (m : ℕ), tauK (shiftSeq η 0) (k : ℤ) = some m → betaR η 0 k = some (m : ℤ))
    {j : ℕ} (hj : 1 ≤ j) {x : ℕ} (hx : xk (shiftSeq η 0) (j : ℤ) = some x) :
    ∀ e ∈ rightPathEdgesHalf (shiftSeq η 0) x, faceSideHalf (shiftSeq η 0) e true = none := by
  have hR := hR_of_oscZ hO
  have hbeta : ∀ i : ℕ, rightPathPlane η i (0, true) = some ((eta (shiftSeq η 0) (i + 1) : ℕ) : ℤ) := by
    intro i
    have := hright (Nat.succPNat i) (eta (shiftSeq η 0) (i + 1)) (by
      have := tauK_pos hR (i + 1)
      simpa using this)
    simpa [betaR] using this
  have step1 : ∀ i : ℕ, rightOutPlane η ((eta (shiftSeq η 0) (i + 1) : ℕ) : ℤ) false =
      some ((eta (shiftSeq η 0) (i + 1) : ℕ) : ℤ) := by
    intro i
    cases i with
    | zero =>
      have h0 : rightOutPlane η 0 true = some ((eta (shiftSeq η 0) 1 : ℕ) : ℤ) := hbeta 0
      have hg := (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 (rightOutPlane_vtx h0)
      have := rightOutPlane_glue η hg
      rw [this]; exact h0
    | succ i =>
      have h1 := hbeta (i + 1)
      rw [rightPathPlane_succ_right, hbeta i] at h1
      simp only [Option.bind_some] at h1
      have hg := (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 (rightOutPlane_vtx h1)
      have := rightOutPlane_glue η hg
      rw [this]; exact h1
  have step2 : ∀ i : ℕ, rightOutHalf (shiftSeq η 0) (endId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1)) false) =
      some (lamId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1))) := by
    intro i
    have := rightOut_half_plane_nodef hO hV (m := 0) (i := eta (shiftSeq η 0) (i + 1)) (σ := false)
      (t := ((eta (shiftSeq η 0) (i + 1) : ℕ) : ℤ)) (by rw [zero_add]; exact step1 i) (by positivity)
    simpa using this
  have step3 : ∀ (m i : ℕ), rightPathHalf (shiftSeq η 0) m
      (endId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1)) false) =
      some (lamId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1 + m))) := by
    intro m
    induction m with
    | zero => intro i; exact step2 i
    | succ m ih =>
      intro i
      have hb := (sliceBdy_edge hR (i + 1)).2.2.1
      have hxk := xk_pos hR (k := i + 1 + 1) (by omega)
      have he : edgeEnd (shiftSeq η 0) (lamId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1))) true =
          some (endId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1 + 1)) false) := by
        rw [hb, ← hxk]
        push_cast
        rfl
      simp only [rightPathHalf, step2 i, Option.bind_some, he]
      have := ih (i + 1)
      rw [this]
      congr 3
      omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hxe : x = endId (shiftSeq η 0) (eta (shiftSeq η 0) (i + 1)) false := by
    have := xk_pos hR (k := i + 1) (by omega)
    rw [this] at hx
    exact (Option.some.inj hx).symm
  rintro e ⟨m, hm⟩
  rw [hxe, step3 m i] at hm
  rw [← Option.some.inj hm]
  exact (sliceBdy_edge hR (i + 1 + m)).2.2.2

section Slice

variable {ξ η : ℤ → Step} {n n' : ℕ} {I : MirrorPlaneIso ξ η} {x : LocalMap}

/-- **The mirror transport of one slice**, deterministic form. -/
theorem sliceH_mirror_at (Mv : QMirrorV ξ η n n' I) (hV : VertexExh ξ) (hVη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror)
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j))
    (hGξ : ZlGoodSeq (shiftSeq ξ (n : ℤ))) (hGη : ZlGoodSeq (shiftSeq η 0))
    {left : Bool} {X : XDPKind} {Ph Ph' : ℕ → ℕ}
    (hPh : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 Ph)
    (hPh' : IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) 0 Ph')
    (hPP : ∀ m, EdgeCorr ξ η n n' I.tm (Ph m) (Ph' m))
    (hsideG : SideEdgesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range Ph') false =
      hatEdgeId η n' '' SideEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) (Set.range Ph') false)
    {k : ℕ} (hk : 1 ≤ k)
    {a a₂ : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))} {b b₂ : UsedHP (Zhat (shiftSeq η (n' : ℤ)))}
    {p q p' q' : ℕ → ℕ}
    (ha : HatReach ξ n a) (hb : HatReach η n' b)
    (hab : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ))
    (ha₂ : HatReach ξ n a₂) (hb₂ : HatReach η n' b₂)
    (hab₂ : hatPlaneVtx η (n' : ℤ) b₂ = I.vtx (hatPlaneVtx ξ (n : ℤ) a₂ : Vtx ξ))
    (hp : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a.1 p)
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) a₂.1 q)
    (hp' : IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b.1 p')
    (hq' : IsQMostGeodesic (!left) X (Zhat (shiftSeq η (n' : ℤ))) b₂.1 q')
    (hpp : ∀ m, EdgeCorr ξ η n n' I.tm (p m) (p' m)) (hqq : ∀ m, EdgeCorr ξ η n n' I.tm (q m) (q' m))
    (hGp : qGeod (!left) X (shiftSeq η 0) (k : ℤ) = some (fun i => hatEdgeId η n' (p' i)))
    (hGq : qGeod (!left) X (shiftSeq η 0) ((k : ℤ) + 1) = some (fun i => hatEdgeId η n' (q' i)))
    (hHp : qGeodY left X (shiftSeq ξ (n : ℤ)) (k - 1) =
      some (fun i => canonId (shiftSeq ξ (n : ℤ)) (p i)))
    (hHq : qGeodY left X (shiftSeq ξ (n : ℤ)) k = some (fun i => canonId (shiftSeq ξ (n : ℤ)) (q i)))
    (hset : ∀ θ : ℕ × ℕ, sliceDSet (shiftSeq ξ (n : ℤ)) (fun i => canonId (shiftSeq ξ (n : ℤ)) (p i))
        (fun i => canonId (shiftSeq ξ (n : ℤ)) (q i)) θ
        (sliceRegionH (shiftSeq ξ (n : ℤ)) (fun i => canonId (shiftSeq ξ (n : ℤ)) (p i))
          (fun i => canonId (shiftSeq ξ (n : ℤ)) (q i))) =
      canonId (shiftSeq ξ (n : ℤ)) '' sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) p q θ
        (sliceRegionH (Zhat (shiftSeq ξ (n : ℤ))) p q))
    (hJ : RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') ∩
      LeftFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') = ∅)
    (hnc : hatEdgeId η n' '' Set.range p' ⊆
      SideEdgesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range q') true)
    (hback : ∀ f ∈ RightFacesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range p'),
      ∃ f' e s, faceSideHalf (Zhat (shiftSeq η (n' : ℤ))) e s = some f' ∧ f = hatEdgeId η n' f')
    (hbdy : ∀ e ∈ hatEdgeId η n' '' rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b.1,
      faceSideHalf (shiftSeq η 0) e true = none)
    (hbdy₂ : ∀ e ∈ hatEdgeId η n' '' rightPathEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) b₂.1,
      faceSideHalf (shiftSeq η 0) e true = none)
    (hsub : ∀ θ : ℕ × ℕ, sliceDSet (shiftSeq η 0) (fun t => hatEdgeId η n' (p' t))
        (fun t => hatEdgeId η n' (q' t)) θ
        (RightFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (p' t)) ∩
          LeftFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (q' t))) ⊆
      SideEdgesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range Ph') false)
    (hreach : ∀ θ : ℕ × ℕ, coalescence? (fun t => hatEdgeId η n' (p' t)) (fun t => hatEdgeId η n' (q' t)) =
        some θ → ∃ r, ∀ᶠ K in atTop, ∀ e0 ∈ sliceDSet (shiftSeq η 0) (fun t => hatEdgeId η n' (p' t))
        (fun t => hatEdgeId η n' (q' t)) θ
        (RightFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (p' t)) ∩
          LeftFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (q' t))),
        ∃ d, SideReachId (stageN (shiftSeq η 0) K)
          (SideEdgesHalf (shiftSeq η 0) (hatEdgeId η n' '' Set.range Ph') false) ∅
          (2 * hatEdgeId η n' (Ph' 0)) r d ∧ d / 2 = e0)
    (hroot : ∀ θ : ℕ × ℕ, coalescence? (fun t => hatEdgeId η n' (p' t)) (fun t => hatEdgeId η n' (q' t)) =
        some θ → hatEdgeId η n' (p' 0) ∈ sliceDSet (shiftSeq η 0) (fun t => hatEdgeId η n' (p' t))
        (fun t => hatEdgeId η n' (q' t)) θ
        (RightFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (p' t)) ∩
          LeftFacesHalf (shiftSeq η 0) (Set.range fun t => hatEdgeId η n' (q' t)))) :
    sliceH left X (shiftSeq ξ (n : ℤ)) k =
      (sliceG (!left) X (shiftSeq η 0) ((k : ℤ) + 1)).map MapWM.mirror := by
  have M := Mv.M
  have hpa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (p t) := fun t => (hp.1.2.1 t).1
  have hqa : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) (q t) := fun t => (hq.1.2.1 t).1
  have hpa' : ∀ t, IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) (p' t) := fun t => (hp'.1.2.1 t).1
  have hqa' : ∀ t, IsActiveEdge (Zhat (shiftSeq η (n' : ℤ))) (q' t) := fun t => (hq'.1.2.1 t).1
  -- the coalescence numbers
  have hcoH : coalescence? (fun i => canonId (shiftSeq ξ (n : ℤ)) (p i))
      (fun i => canonId (shiftSeq ξ (n : ℤ)) (q i)) = coalescence? p q := by
    refine coalescence_congr (fun u v => ⟨fun h t => ?_, fun h t => ?_⟩)
    · exact canonId_inj M.hc (hpa _) (hqa _) (h t)
    · exact congrArg _ (h t)
  have hcoG : coalescence? (fun t => hatEdgeId η n' (p' t)) (fun t => hatEdgeId η n' (q' t)) =
      coalescence? p q := by
    refine coalescence_congr (fun u v => ⟨fun h t => ?_, fun h t => ?_⟩)
    · have h2 := hatEdgeId_inj η n' M.hc' (hpa' _) (hqa' _) (h t)
      exact EdgeCorr.left_unique M (hpp (t + u)) (h2 ▸ hqq (t + v))
    · have h2 := EdgeCorr.right_unique M (hpp (t + u)) (h t ▸ hqq (t + v))
      exact congrArg _ h2
  have hk1 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
  simp only [sliceH, hk, ↓reduceIte, hHp, hHq, Option.bind_some, sliceG, hk1, hGp, hGq]
  rw [hcoH, hcoG]
  cases hθ : coalescence? p q with
  | none => rfl
  | some θ =>
    simp only [Option.bind_some]
    have hθG : coalescence? (fun t => hatEdgeId η n' (p' t)) (fun t => hatEdgeId η n' (q' t)) = some θ := by
      rw [hcoG]; exact hθ
    obtain ⟨r, hreachG⟩ := hreach θ hθG
    have hPc := setCorr_range M hPP
    have hDZ := sideEdges_active M.hg hPh.1 true
    have hDZ' := sideEdges_active M.hg' hPh'.1 false
    have hD : SetCorr ξ η n n' I.tm (SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Ph) true)
        (SideEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) (Set.range Ph') false) := fun e e' hc =>
      ⟨fun h => sideEdges_mirror M hPc (side := true) hc h,
        fun h => sideEdges_mirror M.symm hPc.symm (side := false) hc.symm h⟩
    obtain ⟨i₀, i₀', e1, e2, ht₀⟩ := hPP 0
    have hr : lamId (Zhat (shiftSeq ξ (n : ℤ))) i₀ ∈
        SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range Ph) true := Or.inl ⟨0, e1⟩
    have hr' : lamId (Zhat (shiftSeq η (n' : ℤ))) i₀' ∈
        SideEdgesHalf (Zhat (shiftSeq η (n' : ℤ))) (Set.range Ph') false := Or.inl ⟨0, e2⟩
    rw [hsideG, e2] at hreachG
    have hEGsub := hsub θ
    rw [hsideG] at hEGsub
    have key := mirror_class_core M hV hVη h1 h2 htm htm' hGξ hGη hDZ hDZ' hD hr hr' ht₀
      (EZ := sliceDSet (Zhat (shiftSeq ξ (n : ℤ))) p q θ (sliceRegionH (Zhat (shiftSeq ξ (n : ℤ))) p q))
      (sliceDSet_hat_active_n M.hg hpa hqa)
      (fun e e' hc => sliceEdges_mirror Mv θ ha hb hab ha₂ hb₂ hab₂ hp hq hp' hq' hpp hqq hJ hnc hback hbdy
        hbdy₂ hc)
      hEGsub hreachG (hpp 0) (hroot θ hθG)
    rw [← hset θ] at key
    exact key

end Slice

/-- **`HTransport`** (`Lemma412Main.HTransport`): almost surely, for every `k ≥ 1`, the slice `H^q_k` of
`M_{τ₁,∞}(ξ)` is the mirror image of the slice `G^{q̄}_{k+1}` of `M_{0,∞}(Ψ ξ)`. -/
theorem hTransport (W : Weights) (xdp : XDPKind) (left : Bool) : HTransport W xdp left := by
  have tr : ∀ {p : (ℤ → Step) → Prop}, (∀ᵐ η ∂W.dual.lawZ, p η) → ∀ᵐ ξ ∂W.lawZ, p (Transport.Psi ξ) :=
    fun h => ae_of_ae_map (Transport.aemeasurable_Psi W) (by rw [Transport.coup_law]; exact h)
  filter_upwards [ae_vertexExh W, Transport.coup_iso W, tr (ae_vertexExh W.dual), ae_qMirrorV W,
    ae_goodSeq_all W, tr (ae_goodSeq_all W.dual), geodMirror W xdp left,
    tr (ae_qGeod_hat W.dual xdp (!left)), tr (ae_sideEdges_right_hat W.dual xdp (!left)),
    ae_qmEta_psi W xdp, ae_qmost_hat_tau W xdp left, tr (ae_qmost_hat_tau W.dual xdp (!left)),
    ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, tr (ae_tauK_isSome W.dual),
    tr (ae_rightFaces_inter_leftFaces_empty W.dual xdp (!left)), tr (ae_nc W.dual xdp (!left)),
    tr (ae_rightFaces_mono W.dual xdp (!left)), tr (ae_sliceDSet_subset_side W.dual xdp (!left)),
    tr (ae_exists_sideRadius W.dual xdp (!left)), tr (ae_root_mem_sliceDSet W.dual xdp (!left)),
    ae_halfHat_tau W xdp left, ae_qGeod_hat W xdp left]
    with ξ hV hiso hVΨ hMv hG hG' hgeoM hgeoE hsideE hqm huq huq' hR hR' hτ hτ' hJall hncall hmono hsuball
      hreachall hrootall hHH hgeoX k
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  obtain ⟨I, htm, htm'⟩ := exists_mirrorPlaneIso_data hV hVΨ hx hiso
  obtain ⟨n, hn⟩ := hτ 1
  obtain ⟨n', hn'⟩ := hτ' 1
  have Mv := hMv x I hx hiso htm htm'
  obtain ⟨Ph, Ph', hPh0, hPh0', hPPt⟩ := hgeoM x I hx hiso htm htm'
  obtain ⟨g1, g2⟩ := geo_root hR.osc hR'.osc I (by rw [hn]; rfl) (by rw [hn']; rfl)
  rw [tau1Z_eq_tauN] at g1 g2
  rw [tauN_of_tauK hn] at Mv hPh0 hPPt g1
  rw [tauN_of_tauK hn'] at Mv hPh0' hPPt g2
  have M := Mv.M
  have hHHn : HalfHat left xdp (shiftSeq ξ (n : ℤ)) := by
    have := hHH
    rwa [tau1Z_of_tauK hn] at this
  rw [tau1Z_of_tauK hn]
  -- the root geodesics
  obtain ⟨Q1, hQ1a, hQ1q, hQ1G⟩ := hgeoE 1 n' hn'
  obtain rfl : Ph' = Q1 := Option.some.inj (hPh0'.symm.trans hQ1a)
  obtain ⟨Q0, hQ0a, hQ0q, -⟩ := hgeoX 1 n hn
  obtain rfl : Ph = Q0 := Option.some.inj (hPh0.symm.trans hQ0a)
  have hPP : ∀ m, EdgeCorr ξ (Transport.Psi ξ) n n' I.tm (Ph m) (Ph' m) := by
    intro m
    obtain ⟨t, ht, ht'⟩ := hPPt m
    obtain ⟨i, hi, rfl⟩ := quadTime_some_idx ht
    obtain ⟨i', hi', hti⟩ := quadTime_some_idx ht'
    exact ⟨i, i', hi, hi', hti⟩
  have hsideG := hsideE 1 n' hn' Ph' hQ1q
  have hrangeP : Set.range (fun i => hatEdgeId (Transport.Psi ξ) n' (Ph' i)) =
      hatEdgeId (Transport.Psi ξ) n' '' Set.range Ph' := by
    ext y; simp [Set.mem_range, Set.mem_image, eq_comm]
  -- the slices
  have hE := hqm n' hn'
  have hK : 1 ≤ (k : ℕ) := k.pos
  obtain ⟨a, b, p, p', ha, hb, hab, hy, hp, hpY, hpp, hp', hxk, hGp⟩ :=
    geodY_mirror Mv hE g1 g2 (huq 1 n hn) (huq' 1 n' hn') ((k : ℕ) - 1)
  obtain ⟨a₂, b₂, q, q', ha₂, hb₂, hab₂, hy₂, hq, hqY, hqq, hq', hxk₂, hGq⟩ :=
    geodY_mirror Mv hE g1 g2 (huq 1 n hn) (huq' 1 n' hn') (k : ℕ)
  have hkk : (((k : ℕ) - 1 : ℕ) : ℤ) + 1 = ((k : ℕ) : ℤ) := by omega
  rw [hkk] at hxk hGp
  obtain ⟨p₀, q₀, hp₀, hq₀, -, -, hHp, hHq, hset⟩ := hHHn (k : ℕ) hK
  obtain rfl : p₀ = p := Option.some.inj (hp₀.symm.trans hpY)
  obtain rfl : q₀ = q := Option.some.inj (hq₀.symm.trans hqY)
  have hrp : Set.range (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) =
      hatEdgeId (Transport.Psi ξ) n' '' Set.range p' := by
    ext y; simp [Set.mem_range, Set.mem_image, eq_comm]
  have hrq : Set.range (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) =
      hatEdgeId (Transport.Psi ξ) n' '' Set.range q' := by
    ext y; simp [Set.mem_range, Set.mem_image, eq_comm]
  have hJ := hJall _ _ hGq
  rw [hrq] at hJ
  have hnc := (hncall (((k : ℕ) : ℤ) + 1) ((k : ℕ) : ℤ) _ _ hGq hGp).2 (by omega)
  rw [hrp, hrq] at hnc
  have hn'e : n' = eta (shiftSeq (Transport.Psi ξ) 0) 1 :=
    Option.some.inj (hn'.symm.trans (tauK_pos (hR_of_oscZ hR'.osc) 1))
  have hback : ∀ f ∈ RightFacesHalf (shiftSeq (Transport.Psi ξ) 0)
      (hatEdgeId (Transport.Psi ξ) n' '' Set.range p'),
      ∃ f' e s, faceSideHalf (Zhat (shiftSeq (Transport.Psi ξ) (n' : ℤ))) e s = some f' ∧
        f = hatEdgeId (Transport.Psi ξ) n' f' := by
    intro f hf
    have h1' := (hmono 1 ((k : ℕ) : ℤ) _ _ hQ1G hGp (by exact_mod_cast hK)).1
    rw [hrp, hrangeP] at h1'
    obtain ⟨f', hf', hff⟩ := rightFaces_back M.hc' M.hg' hQ1q.1 hn'e f (h1' hf)
    obtain ⟨e, s, hs⟩ := rightFaces_side hf'
    exact ⟨f', e, s, hs, hff⟩
  have hout' : ∀ i, HasOut (Zhat (shiftSeq (Transport.Psi ξ) (n' : ℤ)))
      (endId (Zhat (shiftSeq (Transport.Psi ξ) (n' : ℤ))) i true) :=
    fun i => Mv.out' (usedEnd (Transport.Psi ξ) n' i true)
  have hbdyOf : ∀ (c : UsedHP (Zhat (shiftSeq (Transport.Psi ξ) (n' : ℤ)))) (j : ℕ), 1 ≤ j →
      HatReach (Transport.Psi ξ) n' c →
      xk (shiftSeq (Transport.Psi ξ) 0) (j : ℤ) = some (hatToHalf0 (Transport.Psi ξ) n' c).1 →
      ∀ e ∈ hatEdgeId (Transport.Psi ξ) n' ''
        rightPathEdgesHalf (Zhat (shiftSeq (Transport.Psi ξ) (n' : ℤ))) c.1,
        faceSideHalf (shiftSeq (Transport.Psi ξ) 0) e true = none := by
    intro c j hj hc hxc e he
    have hB := barrier_hat_eq M.hc' hout' true c hc (Mv.out' c)
    simp only [barEdges, ↓reduceIte] at hB
    rw [← hB] at he
    exact rightPath_bdy hR'.osc hR'.exh hE.right hj hxc e he
  have hbdy := hbdyOf b (k : ℕ) hK hb hxk
  have hbdy₂ := hbdyOf b₂ ((k : ℕ) + 1) (by omega) hb₂ (by exact_mod_cast hxk₂)
  have hsub : ∀ θ : ℕ × ℕ, sliceDSet (shiftSeq (Transport.Psi ξ) 0)
        (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) θ
        (RightFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) ∩
          LeftFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (q' t))) ⊆
      SideEdgesHalf (shiftSeq (Transport.Psi ξ) 0)
        (hatEdgeId (Transport.Psi ξ) n' '' Set.range Ph') false := by
    intro θ
    have := (hsuball 1 (((k : ℕ) : ℤ) + 1) _ _ _ θ hQ1G (by rw [add_sub_cancel_right]; exact hGp) hGq).1
      (by omega)
    rwa [hrangeP] at this
  have hreach : ∀ θ : ℕ × ℕ, coalescence? (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t))
        (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) = some θ →
      ∃ r, ∀ᶠ K in atTop, ∀ e0 ∈ sliceDSet (shiftSeq (Transport.Psi ξ) 0)
        (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) θ
        (RightFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) ∩
          LeftFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (q' t))),
        ∃ d, SideReachId (stageN (shiftSeq (Transport.Psi ξ) 0) K)
          (SideEdgesHalf (shiftSeq (Transport.Psi ξ) 0)
            (hatEdgeId (Transport.Psi ξ) n' '' Set.range Ph') false) ∅
          (2 * hatEdgeId (Transport.Psi ξ) n' (Ph' 0)) r d ∧ d / 2 = e0 := by
    intro θ hθ
    have := hreachall 1 (((k : ℕ) : ℤ) + 1) _ _ _ θ false hQ1G
      (by rw [add_sub_cancel_right]; exact hGp) hGq hθ
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    rwa [hrangeP] at this
  have hroot : ∀ θ : ℕ × ℕ, coalescence? (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t))
        (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) = some θ →
      hatEdgeId (Transport.Psi ξ) n' (p' 0) ∈ sliceDSet (shiftSeq (Transport.Psi ξ) 0)
        (fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) (fun t => hatEdgeId (Transport.Psi ξ) n' (q' t)) θ
        (RightFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (p' t)) ∩
          LeftFacesHalf (shiftSeq (Transport.Psi ξ) 0)
            (Set.range fun t => hatEdgeId (Transport.Psi ξ) n' (q' t))) := by
    intro θ hθ
    exact (hrootall (((k : ℕ) : ℤ) + 1) _ _ θ (by rw [add_sub_cancel_right]; exact hGp) hGq hθ).2 _
  exact sliceH_mirror_at Mv hV hVΨ hx hiso htm htm' (hG (n : ℤ)) (hG' 0) hQ0q hQ1q hPP hsideG hK ha hb hab
    ha₂ hb₂ hab₂ hp hq hp' hq' hpp hqq hGp hGq hHp hHq hset hJ hnc hback hbdy hbdy₂ hsub hreach hroot

end BipolarBusemann.Internal.Section4

end
