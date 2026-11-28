module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaRing
public import BipolarBusemann.Internal.Boundary.RightOut
public import BipolarBusemann.Internal.Transport.SelBridgeSel

/-!
# The rotation system at a vertex, with the rightmost-out corner (packet B6a)

`ring_exists_R` is `ring_exists` (B2) with the fourth clause replaced by its right-handed analogue:
an incoming dart followed (counterclockwise) by an outgoing dart is the *rightmost* outgoing dart.
It is read in an interior stage via `rightOut_iff_isSel`: the rightmost outgoing dart is the unique
tail dart whose rotation predecessor is not a tail dart.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust
open Internal.LocalLimit.PropsGlue (eqv_glue)

theorem ring_exists_R {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ N : ℤ × Bool → ℤ × Bool → Prop,
      (∀ d d', N d d' → Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) ∧
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) ∧
          ∃ f, dartLeftFace ξ d = some f ∧ dartRightFace ξ d' = some f) ∧
      (∀ d d', Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) → ReflTransGen N d d') ∧
      (∀ d, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) → ∃ d', N d d') ∧
      (∀ d d', N d d' → d.2 = true → d'.2 = false → rightOutPlane ξ j σ = some d'.1) := by
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV j σ
  have hjk : (j - a₀).toNat ≤ k₀ := by omega
  have hs : Good (stage ξ a₀ k₀) := good_stage ξ a₀ k₀
  set rot := (kmapCM (stage ξ a₀ k₀) hs).rot with hrot
  have hrv : ∀ D : Fin (2 * (stage ξ a₀ k₀).E.length),
      (stage ξ a₀ k₀).vt (rot D).1 = (stage ξ a₀ k₀).vt D.1 := fun D => Good.vt_rot hs D
  refine ⟨fun d d' => ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
    (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
      d = stageDart ξ a₀ k₀ D.1 ∧ d' = stageDart ξ a₀ k₀ (rot D).1, ?_, ?_, ?_, ?_⟩
  · rintro d d' ⟨D, hDv, rfl, rfl⟩
    have hDv' : (stage ξ a₀ k₀).vt (rot D).1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D).trans hDv
    refine ⟨stageDart_vtx h1 hint D.2 hDv, stageDart_vtx h1 hint (rot D).2 hDv', ?_⟩
    have hno : D.1 ∉ (stage ξ a₀ k₀).outerCycle := IntV.not_outer hint hDv
    obtain ⟨jj, -, hjj⟩ := faceT_isSome_of_nonouter ξ a₀ k₀ D.2 hno
    refine ⟨a₀ + (jj : ℤ), ?_, ?_⟩
    · rw [(stageDart_faces hint D.2 hDv).1]; exact hjj
    · rw [(stageDart_faces hint (rot D).2 hDv').2]
      exact (stageDart_corner hint D.2 hDv).symm.trans hjj
  · intro d d' hd hd'
    obtain ⟨D, hDv, rfl⟩ := plane_dart_exists h1 hjk hint hd
    obtain ⟨D', hDv', rfl⟩ := plane_dart_exists h1 hjk hint hd'
    have hsc : rot.SameCycle D D' := (Good.vt_eq_iff hs).mp (hDv.trans hDv'.symm)
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have := (rtg_of_pow rot (fun D : Fin (2 * (stage ξ a₀ k₀).E.length) =>
      stageDart ξ a₀ k₀ D.1) (fun d d' => ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
        (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
          d = stageDart ξ a₀ k₀ D.1 ∧ d' = stageDart ξ a₀ k₀ (rot D).1)
      (fun D => (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ)
      (fun D hD => (hrv D).trans hD) (fun D hD => ⟨D, hD, rfl, rfl⟩) hDv n).1
    rwa [hn] at this
  · intro d hd
    obtain ⟨D, hDv, rfl⟩ := plane_dart_exists h1 hjk hint hd
    exact ⟨_, D, hDv, rfl, rfl⟩
  · rintro d d' ⟨D, hDv, rfl, rfl⟩ hb hb'
    have hDv' : (stage ξ a₀ k₀).vt (rot D).1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D).trans hDv
    obtain ⟨i, hik, hli, hsd, hDe⟩ := stageDart_spec hint D.2 hDv
    obtain ⟨i', hik', hli', hsd', hDe'⟩ := stageDart_spec hint (rot D).2 hDv'
    rw [hsd] at hb
    rw [hsd'] at hb' ⊢
    simp only [decide_eq_true_eq] at hb
    simp only [decide_eq_false_iff_not] at hb'
    have hDodd : D.1 % 2 = 1 := hb
    have hRev : (rot D).1 % 2 = 0 := by omega
    -- the rightmost outgoing edge exists
    obtain ⟨t, ht⟩ := rightOutPlane_isSome hO hV j σ
    have ht' := ht
    rw [rightOutPlane_eq_of_interior ξ j σ h1 hjk hint] at ht'
    unfold selTime at ht'
    obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp ht'
    have hs' : Good (stage ξ a₀ k₀) := hs
    have hDv2 : (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ := hDv
    have hv : IntV (stage ξ a₀ k₀) ((stage ξ a₀ k₀).vt D.1) := by rw [hDv2]; exact hint
    obtain ⟨d0, hd0, hde0⟩ := (rightOut_iff_isSel hs' D (d0 := D) hv e).mp (by rw [hDv2]; exact he)
    -- the dart `rot D` is a selected dart, hence equal to `d0`
    have hpf : ∀ d' : Fin (2 * (stage ξ a₀ k₀).E.length), (stage ξ a₀ k₀).vt d'.1 = (stage ξ a₀ k₀).vt D.1 →
        ((stage ξ a₀ k₀).presentFwd d'.1 = true ↔ d'.1 % 2 = 0) := by
      intro d' hd'
      rw [presentFwd_iff d'.2]
      exact ⟨fun h => h.1, fun h => ⟨h, IntV.present hs' hv hd' d'.2⟩⟩
    have hrotv : (stage ξ a₀ k₀).vt (rot D).1 = (stage ξ a₀ k₀).vt D.1 := hrv D
    have htail : (kRF (stage ξ a₀ k₀) hs' D).tail (rot D) = true := by
      rw [← presentFwd_eq_tail hs' D]
      exact (hpf (rot D) hrotv).mpr hRev
    have hnt : (kRF (stage ξ a₀ k₀) hs' D).tail D = false := by
      rw [← presentFwd_eq_tail hs' D]
      have : ¬ ((stage ξ a₀ k₀).presentFwd D.1 = true) := fun h => by have := (hpf D rfl).mp h; omega
      simpa using this
    have hsel : RFMapOn.isRightOut (kRF (stage ξ a₀ k₀) hs' D) (rot D) = true := by
      simp only [RFMapOn.isRightOut, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨htail, Or.inr ?_⟩
      have : (kRF (stage ξ a₀ k₀) hs' D).rot⁻¹ ((kRF (stage ξ a₀ k₀) hs' D).rot D) = D := by simp
      have e2 : ((kRF (stage ξ a₀ k₀) hs' D).rot)⁻¹ (rot D) = D := by
        change (kRF (stage ξ a₀ k₀) hs' D).rot⁻¹ ((kRF (stage ξ a₀ k₀) hs' D).rot D) = D
        exact this
      rw [e2]
      exact hnt
    have hsc : (kRF (stage ξ a₀ k₀) hs' D).rot.SameCycle D (rot D) := ⟨1, by simp [hrot]; rfl⟩
    have hdd : rot D = d0 := (hd0.2.2 (rot D) hsc hsel).symm ▸ rfl
    have hee : e = (rot D).1 / 2 := by rw [← hde0, ← hdd]
    have hrt : rightOutPlane ξ j σ = _ := rightOutPlane_eq_of_interior ξ j σ h1 hjk hint
    rw [hrt]
    unfold selTime
    rw [he, hee, Option.bind_some, ← hli', edgeTime_lamId (shiftSeq ξ a₀) hik']
    rfl

end BipolarBusemann

end
