module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18QMirror
public import BipolarBusemann.Internal.Section4.Prop18QBdy
public import BipolarBusemann.Internal.Section4.Prop18QBus
public import BipolarBusemann.Internal.Section4.BdDictLaw
public import BipolarBusemann.Internal.Section4.BdDictBus
public import BipolarBusemann.Internal.Section4.BR2QFinal
public import BipolarBusemann.Internal.Section4.Thm16Main

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 5: the deterministic coupling identity

Let `ξ`, `η` be plane step sequences related by a mirror isomorphism `I`, `n = τ₁(ξ)` and `n' = τ₁(η)`.
`I` carries the plane quiver of `M̂_{n,∞}(ξ)` onto that of `M̂_{n',∞}(η)` (`geo_quad`).  The left boundary of the
quadrant `M̂_{n,∞}(ξ)` goes to the right boundary `{x_k}_{k ≥ 1}` of `M_{0,∞}(η)` (`β_n ↦ β_0^R`), and
Busemann functions are carried by quiver embeddings.  Hence

`qm_bus_det`: `bdPhi X Ẑ_n(ξ) j = busLim X (shiftSeq η 0) (j+1) - busLim X (shiftSeq η 0) 1` for all `j`.

`QmEta` collects the almost sure hypotheses on `η`; `ae_qmEta` is its non-vacuity.
-/


@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation Filter BipolarBusemann.Internal.Quadrant

/-- The almost sure facts about `η` (the mirrored sequence) used by `qm_bus_det`, at `n' = τ₁(η)`. -/
structure QmEta (X : XDPKind) (η : ℤ → Step) (n' : ℕ) : Prop where
  hc : HatCtx η n'
  tau : ∀ k : ℕ, ∃ m : ℕ, tauK (shiftSeq η 0) ((k : ℤ) + 1) = some m
  right : ∀ (k : ℕ+) (m : ℕ), tauK (shiftSeq η 0) (k : ℤ) = some m → betaR η 0 k = some (m : ℤ)
  adm : ∀ u : ℤ → HalfPlane (shiftSeq η 0), (∀ k : ℤ, xk (shiftSeq η 0) k = some (hpNat (u k))) →
    Admissible Set.univ u (seqOf (shiftSeq η 0) (eastVtx (shiftSeq η 0)))
  bus : BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq η 0) (xk (shiftSeq η 0))
    (fun k => busLim X (shiftSeq η 0) k.1)

/-- **Non-vacuity of `QmEta`**: it holds almost surely, at every `n' = τ₁`. -/
theorem ae_qmEta (W : Weights) (X : XDPKind) : ∀ᵐ η ∂W.lawZ, ∀ n' : ℕ,
    tauK (shiftSeq η 0) 1 = some n' → QmEta X η n' := by
  filter_upwards [ae_hatCtx W, ae_tauK_isSome W, lemma_4_3_right W, ae_east_admissible W,
    ae_thm16 W X] with η hH htau hr hadm hbus n' hn'
  refine ⟨hH 1 n' hn', fun k => htau _, fun k m hm => ?_, hadm, hbus.2⟩
  exact (hr k).2.2 k.pos m (by exact_mod_cast hm)

variable {ξ η : ℤ → Step} {n n' : ℕ}

/-- **The deterministic coupling identity.** -/
theorem qm_bus_det (X : XDPKind) (I : MirrorPlaneIso ξ η)
    (hcξ : CmpCtx ξ n) (hHξ : HatCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (hE : QmEta X η n')
    (hgeo : I.tm '' hatEdges ξ (n : ℤ) = hatEdges η (n' : ℤ))
    (h1 : leftOutPlane η 0 true = some (I.tm (n : ℤ))) (h2 : rightOutPlane η 0 true = some (n' : ℤ)) (j : ℕ) :
    bdPhi X (Zhat (shiftSeq ξ (n : ℤ))) j =
      busLim X (shiftSeq η 0) ((j : ℤ) + 1) - busLim X (shiftSeq η 0) 1 := by
  classical
  set ζ' := shiftSeq η 0 with hζ'
  let zh := Zhat (shiftSeq ξ (n : ℤ))
  -- the left boundary of `M̂_{n,∞}(ξ)`
  choose a t ha hta hy hb hpl using leftBdy_plane hcξ hout
  let K : Set ℤ := Set.Ici 0
  have h0 : (0 : ℤ) ∈ K := Set.mem_Ici.2 le_rfl
  let a' : ℤ → UsedHP zh := fun k => a k.toNat
  let Ufun : K → ℤ := fun k => qbBus zh X (a' k).1 (a' 0).1
  have hQ : IsBusemann (V := HalfPlane zh) X K h0 (fun k => (a' k).1) Ufun :=
    qb_isBusemann hHξ.hg X K h0 _ (fun k _ => qbCreated_of_used (a' k))
  have hbd : ∀ j : ℕ, bdPhi X zh j = Ufun ⟨(j : ℤ), Set.mem_Ici.2 (by positivity)⟩ := by
    intro j
    unfold bdPhi
    rw [hy j, hy 0]
    exact busAlong_cut_eq_qbBus hHξ.hg X (qbCreated_of_used (a j)) (qbCreated_of_used (a 0))
  have h1' : IsBusemann (V := UsedHP zh) X K h0 a' Ufun :=
    ((usedHPEmbHalf zh).isBusemann_iff X K h0 a' Ufun).1 hQ
  have h2' : IsBusemann (V := PlaneSubV ξ (hatEdges ξ (n : ℤ))) X K h0
      (fun k => hatPlaneVtx ξ (n : ℤ) (a' k)) Ufun :=
    ((hatPlaneQEmb hcξ.hL hcξ.hR hcξ.hlink).isBusemann_iff X K h0 a' Ufun).2 h1'
  have h3' : IsBusemann (V := PlaneSubV η (hatEdges η (n' : ℤ))) X K h0
      (fun k => toSub η (hatEdges η (n' : ℤ)) (I.vtx (hatPlaneVtx ξ (n : ℤ) (a' k) : Vtx ξ))) Ufun := by
    have := ((mirrorSubQEmb' I hgeo).isBusemann_iff X K h0
      (fun k => hatPlaneVtx ξ (n : ℤ) (a' k)) Ufun).2 h2'
    simpa only [mirrorSubQEmb'_f] using this
  -- the root of `M̂_{n',∞}(η)` and the glueing of the root vertices
  have hq1 : (Quot.mk (Glue η) (I.tm (n : ℤ), false) : Vtx η) = Quot.mk (Glue η) (0, true) :=
    leftOutPlane_vtx h1
  have hq2 : (Quot.mk (Glue η) ((n' : ℤ), false) : Vtx η) = Quot.mk (Glue η) (0, true) :=
    rightOutPlane_vtx h2
  have hglue : Glue η (0, true) (I.tm (n : ℤ), false) :=
    (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 hq1.symm
  have hrootv : I.vtx (Quot.mk (Glue ξ) ((n : ℤ), false)) = Quot.mk (Glue η) ((n' : ℤ), false) := by
    rw [I.vtx_mk]; exact hq1.trans hq2.symm
  -- the mirrored family in `M̂_{n',∞}(η)`
  have hb_ex : ∀ k : ℕ, ∃ b : UsedHP (Zhat (shiftSeq η (n' : ℤ))),
      hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) (a k) : Vtx ξ) ∧ HatReach η n' b ∧
      ∃ m : ℕ, tauK (shiftSeq η 0) ((k : ℤ) + 1) = some m ∧
        (hatToHalf0 η n' b).1 = endId (shiftSeq η 0) m false := by
    intro k
    obtain ⟨m, hm⟩ := hE.tau k
    have hR : betaR η 0 (Nat.succPNat k) = some (m : ℤ) :=
      hE.right (Nat.succPNat k) m (by simpa using hm)
    have hmap := I.betaV_betaR (n : ℤ) (m := 0) hglue (Nat.succPNat k)
    rw [hb k, hR] at hmap
    have htm : I.tm (t k) = (m : ℤ) := by simpa using hmap
    have hw : I.vtx (hatPlaneVtx ξ (n : ℤ) (a k) : Vtx ξ) = Quot.mk (Glue η) ((m : ℤ), false) := by
      rw [hpl k, I.vtx_mk, htm]
    -- the vertex is in the range of the plane embedding of `η`
    obtain ⟨j, hj⟩ := hta k
    have hjE : (n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ) ∈ hatEdges ξ (n : ℤ) :=
      (hcξ.hlink _).1 (canon_lam_S1c hcξ.hL hcξ.hR j)
    have hpj := hatPlaneVtx_eq hcξ.hL hcξ.hR (u := a k) (i := j) (σ := false) hj
    have hjE' : I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)) ∈ hatEdges η (n' : ℤ) := by
      rw [← hgeo]; exact ⟨_, hjE, rfl⟩
    have hqq : (Quot.mk (Glue η) (I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)), false) : Vtx η) =
        Quot.mk (Glue η) ((m : ℤ), false) := by
      rw [← hw, hpj, I.vtx_mk]
    have hmem := (hatPlaneQEmb hE.hc.hL hE.hc.hR hE.hc.hlink).surj_inc
      (toSub η (hatEdges η (n' : ℤ)) (Quot.mk (Glue η) ((m : ℤ), false)))
      ⟨toSub η (hatEdges η (n' : ℤ)) (Quot.mk (Glue η)
          (I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)), true)),
        Or.inl ⟨⟨I.tm ((n : ℤ) + (jdict (shiftSeq ξ (n : ℤ)) j : ℕ)), hjE', hqq, rfl⟩⟩⟩
    obtain ⟨b, hb'⟩ := hmem
    have hbv : hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) (a k) : Vtx ξ) := by
      rw [hw]; exact hb'
    refine ⟨b, hbv, ?_, m, hm, ?_⟩
    · -- reachability from the root of `M̂_{n',∞}(η)`
      have hr := reach_mirror I (ha k)
      rw [hgeo, hrootv] at hr
      unfold HatReach
      rw [hbv]
      exact hr
    · -- the vertex of `M_{0,∞}(η)`
      have h5 := hatToHalf0_plane hE.hc.hL hE.hc.hR b
      have h6 : planeVtxOf η 0 (hatToHalf0 η n' b).1 = Quot.mk (Glue η) ((m : ℤ), false) := by
        have : (halfToPlaneQEmb (halfToPlaneAt η 0)).f (hatToHalf0 η n' b) =
            planeVtxOf η 0 (hatToHalf0 η n' b).1 := rfl
        rw [← this, h5, hbv, hw]
      refine planeVtxOf_injOn η 0 (hatToHalf0 η n' b).2 ⟨m, false, rfl⟩ ?_
      rw [h6, planeVtxOf_endId]
      exact congrArg (fun z : ℤ => (Quot.mk (Glue η) (z, false) : Vtx η)) (by omega)
  choose b hbv hbr m hm hbh using hb_ex
  let b' : ℤ → UsedHP (Zhat (shiftSeq η (n' : ℤ))) := fun k => b k.toNat
  have hbK : ∀ k ∈ K, (hatPlaneVtx η (n' : ℤ) (b' k) : PlaneSubV η {t : ℤ | 0 ≤ t}) ∈
      hatReachSet η (n' : ℤ) := fun k _ => hbr k.toNat
  have h4' : IsBusemann (V := PlaneSubV η (hatEdges η (n' : ℤ))) X K h0
      (fun k => hatPlaneVtx η (n' : ℤ) (b' k)) Ufun := by
    have : (fun k => hatPlaneVtx η (n' : ℤ) (b' k)) =
        fun k => toSub η (hatEdges η (n' : ℤ)) (I.vtx (hatPlaneVtx ξ (n : ℤ) (a' k) : Vtx ξ)) :=
      funext fun k => hbv k.toNat
    rw [this]; exact h3'
  have h5' : IsBusemann (V := UsedHP (Zhat (shiftSeq η (n' : ℤ)))) X K h0 b' Ufun :=
    ((hatPlaneQEmb hE.hc.hL hE.hc.hR hE.hc.hlink).isBusemann_iff X K h0 b' Ufun).1 h4'
  have h6' := (hat_isBusemann_half0 hE.hc.hL hE.hc.hR hE.hc.hlink hE.hc.hO hE.hc.hV hE.hc.hA
    hE.hc.h213 hE.hc.hmin X K h0 b' Ufun hbK).1 h5'
  -- compare with the Busemann function of `thm_1_6`
  obtain ⟨u0, hu0, hI0⟩ := hE.bus
  have hadm0 := hE.adm u0 (fun k => hu0 k (Set.mem_univ k))
  let u' : ℤ → HalfPlane ζ' := fun k => u0 (k + 1)
  have hfam : ∀ k ∈ K, (hatToHalf0 η n' (b' k)).1 = u' k := by
    intro k hk
    have hk0 : (0 : ℤ) ≤ k := hk
    obtain ⟨v, hv, hnv, -⟩ := tauK_spec (hm k.toNat)
    have h7 := hu0 (k + 1) (Set.mem_univ _)
    have e1 : ((k.toNat : ℕ) : ℤ) + 1 = k + 1 := by omega
    rw [e1] at hv
    rw [h7] at hv
    have := Option.some.inj hv
    show (hatToHalf0 η n' (b k.toNat)).1 = u0 (k + 1)
    rw [hbh k.toNat, hnv]
    exact this.symm
  have h7' : IsBusemann (V := HalfPlane ζ') X K h0 u' Ufun :=
    (bd_isBusemann_congr X K h0 hfam Ufun).1 h6'
  have hadm' : Admissible K u' (seqOf ζ' (eastVtx ζ')) := admissible_shift_Ici hadm0
  have hd1 := busAlong_diff_of_isBusemann hadm' h7' ⟨0, h0⟩ ⟨(j : ℤ), Set.mem_Ici.2 (by positivity)⟩
  have hd2 := busAlong_diff_of_isBusemann hadm0 hI0 ⟨1, Set.mem_univ _⟩ ⟨(j : ℤ) + 1, Set.mem_univ _⟩
  have hU0 : Ufun ⟨0, h0⟩ = 0 := h7'.1
  have hu'0 : u' 0 = u0 1 := by simp [u']
  rw [hbd j]
  have e : Ufun ⟨(j : ℤ), Set.mem_Ici.2 (by positivity)⟩ = Ufun ⟨(j : ℤ), Set.mem_Ici.2 (by positivity)⟩ - Ufun ⟨0, h0⟩ := by
    rw [hU0]; ring
  rw [e, hd1]
  change _ = busLim X ζ' ((j : ℤ) + 1) - busLim X ζ' 1
  have hd2' : busLim X ζ' ((j : ℤ) + 1) - busLim X ζ' 1 =
      busAlong X ζ' (eastVtx ζ') (hpNat (u0 ((j : ℤ) + 1))) (hpNat (u0 1)) := hd2
  rw [hd2']
  show busAlong X ζ' (eastVtx ζ') (hpNat (u' j)) (hpNat (u' 0)) = _
  rw [hu'0]

end BipolarBusemann.Internal.Section4

end
