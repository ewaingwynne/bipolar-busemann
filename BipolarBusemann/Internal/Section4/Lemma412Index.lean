module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18QCore

/-!
# `lemma_4_12` (packet T6bF-pre), part 6: the index shift of the mirror coupling

`qm_y_x_index` (Lean-checked probe of the index claim of the slice transport): under the hypotheses of the
deterministic coupling identity `qm_bus_det`, the vertex `y_k` of the left boundary of the quadrant map
`M̂_{n,∞}(ξ)` (`yVtx (Zhat (shiftSeq ξ n)) k`) is carried by the mirror isomorphism `I` to the vertex `x_{k+1}` of
`M_{0,∞}(η)`, `η = Ψ ξ` (NOT `x_k`): the shift `+1` of the corrected slice transport (`HTransport`).  The same
shift appears in `qm_bus_det` as `busLim (j+1) - busLim 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation Filter BipolarBusemann.Internal.Quadrant

variable {ξ η : ℤ → Step} {n n' : ℕ}

theorem qm_y_x_index (X : XDPKind) (I : MirrorPlaneIso ξ η)
    (hcξ : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (hE : QmEta X η n')
    (hgeo : I.tm '' hatEdges ξ (n : ℤ) = hatEdges η (n' : ℤ))
    (h1 : leftOutPlane η 0 true = some (I.tm (n : ℤ))) (h2 : rightOutPlane η 0 true = some (n' : ℤ)) (k : ℕ) :
    ∃ (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (b : UsedHP (Zhat (shiftSeq η (n' : ℤ)))) (m : ℕ),
      yVtx (Zhat (shiftSeq ξ (n : ℤ))) k = some a.1 ∧
      tauK (shiftSeq η 0) ((k : ℤ) + 1) = some m ∧
      hatPlaneVtx η (n' : ℤ) b = I.vtx (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ) ∧
      (hatToHalf0 η n' b).1 = endId (shiftSeq η 0) m false ∧
      xk (shiftSeq η 0) ((k : ℤ) + 1) = some (endId (shiftSeq η 0) m false) := by
  classical
  choose a t ha hta hy hb hpl using leftBdy_plane hcξ hout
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
  obtain ⟨b, hbv, -, m, hm, hbh⟩ := hb_ex k
  obtain ⟨v, hv, hnv, -⟩ := tauK_spec hm
  refine ⟨a k, b, m, hy k, hm, hbv, hbh, ?_⟩
  rw [hv, hnv]

end BipolarBusemann.Internal.Section4

end

end
