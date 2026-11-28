module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainRing
public import BipolarBusemann.Internal.Transport.MirrorSelIn
public import BipolarBusemann.Internal.Transport.Window

/-!
# GEO-D: the rotation system at a vertex, with rightmost corners and injectivity

`ring_full` is `ring_exists_R` (B6a) together with
* the rightmost-in corner: if `rightInPlane j σ = some r` then the dart `(r, true)` is followed by an
  outgoing dart;
* injectivity of the successor relation `N`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust
open Internal.LocalLimit.PropsGlue (eqv_glue)

theorem stageDart_inj {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {vid : ℕ}
    (hint : IntV (stage ξ a₀ k₀) vid) {D D' : ℕ} (hD : D < 2 * (stage ξ a₀ k₀).E.length)
    (hD' : D' < 2 * (stage ξ a₀ k₀).E.length) (hDv : (stage ξ a₀ k₀).vt D = vid)
    (hDv' : (stage ξ a₀ k₀).vt D' = vid) (h : stageDart ξ a₀ k₀ D = stageDart ξ a₀ k₀ D') :
    D = D' := by
  obtain ⟨i, -, hli, hsd, -⟩ := stageDart_spec hint hD hDv
  obtain ⟨i', -, hli', hsd', -⟩ := stageDart_spec hint hD' hDv'
  rw [hsd, hsd'] at h
  have h1 : (i : ℤ) = i' := by
    have := congrArg Prod.fst h
    simp only at this
    omega
  have h2 := congrArg Prod.snd h
  simp only [decide_eq_decide] at h2
  have h3 : i = i' := by exact_mod_cast h1
  subst h3
  have h4 : D / 2 = D' / 2 := by rw [← hli, ← hli']
  omega

theorem ring_full {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ N : ℤ × Bool → ℤ × Bool → Prop,
      (∀ d d', N d d' → Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) ∧
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) ∧
          ∃ f, dartLeftFace ξ d = some f ∧ dartRightFace ξ d' = some f) ∧
      (∀ d d', Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) → ReflTransGen N d d') ∧
      (∀ d, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) → ∃ d', N d d') ∧
      (∀ d d', N d d' → d.2 = true → d'.2 = false → rightOutPlane ξ j σ = some d'.1) ∧
      (∀ r, rightInPlane ξ j σ = some r → ∃ d', N (r, true) d' ∧ d'.2 = false) ∧
      (∀ d d' d'', N d d'' → N d' d'' → d = d') := by
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV j σ
  have hjk : (j - a₀).toNat ≤ k₀ := by omega
  have hs : Good (stage ξ a₀ k₀) := good_stage ξ a₀ k₀
  set rot := (kmapCM (stage ξ a₀ k₀) hs).rot with hrot
  have hrv : ∀ D : Fin (2 * (stage ξ a₀ k₀).E.length),
      (stage ξ a₀ k₀).vt (rot D).1 = (stage ξ a₀ k₀).vt D.1 := fun D => Good.vt_rot hs D
  refine ⟨fun d d' => ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
    (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
      d = stageDart ξ a₀ k₀ D.1 ∧ d' = stageDart ξ a₀ k₀ (rot D).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

  · -- the rightmost incoming corner
    intro r hr
    have hs' : Good (stage ξ a₀ k₀) := hs
    rw [rightInPlane_eq_of_interior ξ j σ h1 hjk hint] at hr
    unfold selTime at hr
    obtain ⟨e, he, hre⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨D0, hD0v, -⟩ := plane_dart_exists h1 hjk hint (d := (j, σ)) rfl
    have hv : IntV (stage ξ a₀ k₀) ((stage ξ a₀ k₀).vt D0.1) := by rw [hD0v]; exact hint
    obtain ⟨d0, hd0, hde0⟩ :=
      (rightIn_iff_isSel hs' D0 (d0 := D0) hv e).mp (by rw [hD0v]; exact he)
    have hvd0 : (stage ξ a₀ k₀).vt D0.1 = (stage ξ a₀ k₀).vt d0.1 :=
      (kRF_sameCycle_iff hs' D0 D0 d0).mp hd0.1
    have hv0 : IntV (stage ξ a₀ k₀) ((stage ξ a₀ k₀).vt d0.1) := by rw [← hvd0]; exact hv
    have hsel := hd0.2.1
    rw [← isRightIn_eq_of_interior hs' D0 d0 hv0] at hsel
    have hnot : d0.1 ∉ (stage ξ a₀ k₀).outerCycle := IntV.not_outer hv0 rfl
    have hrv0 : (stage ξ a₀ k₀).vt (rot d0).1 = (stage ξ a₀ k₀).vt d0.1 := hrv d0
    have hv1 : IntV (stage ξ a₀ k₀) ((stage ξ a₀ k₀).vt (rot d0).1) := by rw [hrv0]; exact hv0
    unfold KState.isRightIn at hsel
    rw [kRF_leftNb hs' D0 d0] at hsel
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at hsel
    obtain ⟨hpb, hsel2⟩ := hsel
    have hodd : d0.1 % 2 = 1 := ((presentBwd_iff d0.2).mp hpb).1
    have hrot_ne : (rot d0).1 ≠ d0.1 := by
      intro hfix
      have hfix' : rot d0 = d0 := Fin.ext hfix
      -- an outgoing dart at the vertex
      obtain ⟨t, ht⟩ := rightOutPlane_isSome hO hV j σ
      have ht' := ht
      rw [rightOutPlane_eq_of_interior ξ j σ h1 hjk hint] at ht'
      unfold selTime at ht'
      obtain ⟨eo, heo, -⟩ := Option.bind_eq_some_iff.mp ht'
      obtain ⟨do', hdo, -⟩ := (rightOut_iff_isSel hs' D0 (d0 := D0) hv eo).mp
        (by rw [hD0v]; exact heo)
      have hsc1 : (kRF (stage ξ a₀ k₀) hs' D0).rot.SameCycle d0 do' := by
        have a1 : (kRF (stage ξ a₀ k₀) hs' D0).rot.SameCycle D0 d0 := hd0.1
        exact a1.symm.trans hdo.1
      have heq : do' = d0 := (hsc1.eq_of_left hfix').symm
      have hev : do'.1 % 2 = 0 := by
        have h2 := hdo.2.1
        rw [← isRightOut_eq_of_interior hs' D0 do' (by
          rw [← (kRF_sameCycle_iff hs' D0 D0 do').mp hdo.1]; exact hv)] at h2
        unfold KState.isRightOut at h2
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.not_eq_true'] at h2
        exact ((presentFwd_iff do'.2).mp h2.1).1
      rw [heq] at hev
      omega
    have hrev : (rot d0).1 % 2 = 0 := by
      rcases hsel2 with h | h | h
      · exact absurd h hnot
      · exact absurd h hrot_ne
      · by_contra hodd'
        have : (rot d0).1 % 2 = 1 := by omega
        have h' := (presentBwd_iff (rot d0).2).mpr ⟨this, IntV.present hs' hv1 rfl (rot d0).2⟩
        change (stage ξ a₀ k₀).presentBwd (rot d0).1 = false at h
        rw [h'] at h
        exact absurd h (by simp)
    have hdv0 : (stage ξ a₀ k₀).vt d0.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ := by
      rw [← hvd0]; exact hD0v
    refine ⟨stageDart ξ a₀ k₀ (rot d0).1, ⟨d0, hdv0, ?_, rfl⟩, ?_⟩
    · -- the dart `(r, true)` is `stageDart d0`
      obtain ⟨n, hn, hnr⟩ : ∃ n : ℕ, edgeTime (shiftSeq ξ a₀) k₀ e = some n ∧ a₀ + (n : ℤ) = r := by
        cases hh : edgeTime (shiftSeq ξ a₀) k₀ e with
        | none => simp [hh] at hre
        | some n => simp [hh] at hre; exact ⟨n, rfl, hre⟩
      unfold stageDart
      rw [hde0, hn]
      simp only [Option.getD_some]
      rw [hnr]
      simp [hodd]
    · unfold stageDart
      simp only [decide_eq_false_iff_not]
      omega
  · -- injectivity of the successor relation
    rintro d d' d'' ⟨D, hDv, rfl, rfl⟩ ⟨D', hDv', rfl, h⟩
    have hDv1 : (stage ξ a₀ k₀).vt (rot D).1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D).trans hDv
    have hDv2 : (stage ξ a₀ k₀).vt (rot D').1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D').trans hDv'
    have e1 := stageDart_inj hint (rot D).2 (rot D').2 hDv1 hDv2 h
    have e2 : rot D = rot D' := Fin.ext e1
    have e3 : D = D' := rot.injective e2
    rw [e3]

end BipolarBusemann

end
