module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaRingStage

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

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball
open Internal.LocalLimit.PropsGlue (eqv_glue)

/-- The face on the left of the dart `(t, b)` at its vertex (`b = false`: tail dart, the left face of
`λ_t`; `b = true`: head dart, pointing back along `λ_t`, so the right face of `λ_t`). -/
noncomputable def dartLeftFace (ξ : ℤ → Step) (d : ℤ × Bool) : Option ℤ := faceSidePlane ξ d.1 d.2

/-- The face on the right of the dart `(t, b)`. -/
noncomputable def dartRightFace (ξ : ℤ → Step) (d : ℤ × Bool) : Option ℤ := faceSidePlane ξ d.1 (!d.2)

/-- The plane dart of a stage dart (`D = 2 e + b` where `e` is the edge `λ_{a₀+i}`). -/
noncomputable def stageDart (ξ : ℤ → Step) (a₀ : ℤ) (k₀ : ℕ) (D : ℕ) : ℤ × Bool :=
  (a₀ + ((edgeTime (shiftSeq ξ a₀) k₀ (D / 2)).getD 0 : ℕ), decide (D % 2 = 1))

theorem stageDart_spec {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {vid : ℕ}
    (hint : IntV (stage ξ a₀ k₀) vid) {D : ℕ} (hD : D < 2 * (stage ξ a₀ k₀).E.length)
    (hDv : (stage ξ a₀ k₀).vt D = vid) :
    ∃ i : ℕ, i ≤ k₀ ∧ lamId (shiftSeq ξ a₀) i = D / 2 ∧
      stageDart ξ a₀ k₀ D = (a₀ + (i : ℤ), decide (D % 2 = 1)) ∧
      D = 2 * lamId (shiftSeq ξ a₀) i + (if decide (D % 2 = 1) then 1 else 0) := by
  have hs := good_stageN (shiftSeq ξ a₀) k₀
  have hpres := IntV.present hs hint hDv hD
  obtain ⟨i, hik, hi⟩ := edgeTime_present (shiftSeq ξ a₀) k₀ (e := D / 2)
    (by have : D < 2 * (stageN (shiftSeq ξ a₀) k₀).E.length := hD; omega) hpres
  obtain ⟨-, hli⟩ := edgeTime_some (shiftSeq ξ a₀) hi
  refine ⟨i, hik, hli, ?_, ?_⟩
  · unfold stageDart; rw [hi]; rfl
  · rw [hli]
    split_ifs with h
    · simp at h; omega
    · simp at h; omega

theorem stageDart_vtx {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {j : ℤ} {σ : Bool} (hj : a₀ ≤ j)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) {D : ℕ}
    (hD : D < 2 * (stage ξ a₀ k₀).E.length)
    (hDv : (stage ξ a₀ k₀).vt D = endId (shiftSeq ξ a₀) (j - a₀).toNat σ) :
    Quot.mk (Glue ξ) (stageDart ξ a₀ k₀ D) = Quot.mk (Glue ξ) (j, σ) := by
  obtain ⟨i, hik, hli, hsd, hDe⟩ := stageDart_spec hint hD hDv
  rw [hsd]
  refine Quot.sound ⟨a₀, by simp only [le_min_iff]; omega, ?_⟩
  change endId (shiftSeq ξ a₀) (a₀ + (i : ℤ) - a₀).toNat _ = endId (shiftSeq ξ a₀) (j - a₀).toNat σ
  have h1 : (a₀ + (i : ℤ) - a₀).toNat = i := by omega
  rw [h1, ← hDv]
  have h2 := vt_sideDart (shiftSeq ξ a₀) hik (decide (D % 2 = 1))
  have h3 : (stage ξ a₀ k₀).vt D = (stage ξ a₀ k₀).vt (2 * lamId (shiftSeq ξ a₀) i +
      (if decide (D % 2 = 1) then 1 else 0)) := congrArg _ hDe
  rw [h3]
  exact h2.symm

theorem stageDart_faces {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {vid : ℕ}
    (hint : IntV (stage ξ a₀ k₀) vid) {D : ℕ} (hD : D < 2 * (stage ξ a₀ k₀).E.length)
    (hDv : (stage ξ a₀ k₀).vt D = vid) :
    dartLeftFace ξ (stageDart ξ a₀ k₀ D) = faceT ξ a₀ k₀ D ∧
      dartRightFace ξ (stageDart ξ a₀ k₀ D) = faceT ξ a₀ k₀ (D ^^^ 1) := by
  obtain ⟨i, hik, hli, hsd, hDe⟩ := stageDart_spec hint hD hDv
  have hs := good_stageN (shiftSeq ξ a₀) k₀
  have hi : lamId (shiftSeq ξ a₀) i < (stage ξ a₀ k₀).E.length := lamId_lt_ext (shiftSeq ξ a₀) hik
  have hno : D ∉ (stage ξ a₀ k₀).outerCycle := IntV.not_outer hint hDv
  have hno1 : (D ^^^ 1) ∉ (stage ξ a₀ k₀).outerCycle := IntV.xor1_not_outer hs hint hDv
  rw [hsd]
  refine ⟨?_, ?_⟩
  · unfold dartLeftFace
    have := faceSide_of_stage ξ a₀ k₀ i (decide (D % 2 = 1)) hi (by rw [← hDe]; exact hno)
    simp only at this ⊢
    rw [this, ← hDe]
  · unfold dartRightFace
    have hx : 2 * lamId (shiftSeq ξ a₀) i + (if (!decide (D % 2 = 1)) = true then 1 else 0) =
        D ^^^ 1 := by
      by_cases hb : D % 2 = 1
      · have : D = 2 * lamId (shiftSeq ξ a₀) i + 1 := by rw [hDe]; simp [hb]
        simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, if_false, Nat.add_zero]
        rw [this]; exact (xor1_odd _).symm
      · have : D = 2 * lamId (shiftSeq ξ a₀) i := by rw [hDe]; simp [hb]
        simp only [hb, decide_false, Bool.not_false, if_true]
        rw [this]; exact (xor1_even _).symm
    have := faceSide_of_stage ξ a₀ k₀ i (!decide (D % 2 = 1)) hi (by rw [hx]; exact hno1)
    simp only at this ⊢
    rw [this, hx]

theorem stageDart_corner {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {vid : ℕ}
    (hint : IntV (stage ξ a₀ k₀) vid) {D : ℕ} (hD : D < 2 * (stage ξ a₀ k₀).E.length)
    (hDv : (stage ξ a₀ k₀).vt D = vid) :
    faceT ξ a₀ k₀ D = faceT ξ a₀ k₀ ((((kmapCM (stageN (shiftSeq ξ a₀) k₀)
      (good_stageN (shiftSeq ξ a₀) k₀)).rot ⟨D, hD⟩).1) ^^^ 1) := by
  have hs := good_stageN (shiftSeq ξ a₀) k₀
  have hno : D ∉ (stage ξ a₀ k₀).outerCycle := IntV.not_outer hint hDv
  have e1 := leftNb_eq_rot hs ⟨D, hD⟩
  unfold KState.leftNb at e1
  obtain ⟨p, hp, hpx⟩ := Option.map_eq_some_iff.mp e1
  have hpe : p = ((kmapCM (stageN (shiftSeq ξ a₀) k₀) hs).rot ⟨D, hD⟩).1 ^^^ 1 := by
    rw [← hpx]; simp [Nat.xor_assoc]
  have key : faceIdOfDart (stage ξ a₀ k₀) D =
      faceIdOfDart (stage ξ a₀ k₀) (((kmapCM (stageN (shiftSeq ξ a₀) k₀) hs).rot ⟨D, hD⟩).1 ^^^ 1) := by
    rw [← hpe]
    exact faceIdOfDart_phiInv hs (facesShape_stageN (shiftSeq ξ a₀) k₀) hD hno hp
  unfold faceT
  rw [key]

theorem plane_dart_exists {ξ : ℤ → Step} {a₀ : ℤ} {k₀ : ℕ} {j : ℤ} {σ : Bool} (hj : a₀ ≤ j)
    (hjk : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) {d : ℤ × Bool}
    (h : Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ)) :
    ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
      (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
        stageDart ξ a₀ k₀ D.1 = d := by
  obtain ⟨t, b⟩ := d
  obtain ⟨i, hik, rfl, hvt⟩ := plane_dart_stage hj hjk hint h
  have hb1 : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hlt := lamId_lt_ext (shiftSeq ξ a₀) hik
  have hD : 2 * lamId (shiftSeq ξ a₀) i + (if b then 1 else 0) <
      2 * (stage ξ a₀ k₀).E.length := by
    have : lamId (shiftSeq ξ a₀) i < (stage ξ a₀ k₀).E.length := hlt
    omega
  refine ⟨⟨_, hD⟩, hvt, ?_⟩
  obtain ⟨i', hik', hli', hsd, hDe⟩ := stageDart_spec hint hD hvt
  have hdiv : (2 * lamId (shiftSeq ξ a₀) i + (if b then 1 else 0)) / 2 = lamId (shiftSeq ξ a₀) i := by
    omega
  rw [hdiv] at hli'
  have hii := lamId_inj _ hli'
  rw [hii] at hsd
  rw [hsd]
  have : decide ((2 * lamId (shiftSeq ξ a₀) i + (if b then 1 else 0)) % 2 = 1) = b := by
    cases b <;> simp <;> omega
  rw [this]

theorem rtg_of_pow {X Y : Type*} (f : Equiv.Perm X) (g : X → Y) (N : Y → Y → Prop) (P : X → Prop)
    (hP : ∀ x, P x → P (f x)) (hN : ∀ x, P x → N (g x) (g (f x))) {x : X} (hx : P x) (n : ℕ) :
    ReflTransGen N (g x) (g ((f ^ n) x)) ∧ P ((f ^ n) x) := by
  induction n with
  | zero => exact ⟨by simpa using ReflTransGen.refl, by simpa using hx⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨ih.1.tail (hN _ ih.2), hP _ ih.2⟩

theorem ring_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ N : ℤ × Bool → ℤ × Bool → Prop,
      (∀ d d', N d d' → Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) ∧
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) ∧
          ∃ f, dartLeftFace ξ d = some f ∧ dartRightFace ξ d' = some f) ∧
      (∀ d d', Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) → ReflTransGen N d d') ∧
      (∀ d, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) → ∃ d', N d d') ∧
      (∀ d d', N d d' → d.2 = false → d'.2 = true → leftOutPlane ξ j σ = some d.1) := by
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
    rw [hsd] at hb ⊢
    rw [hsd'] at hb'
    simp only [decide_eq_false_iff_not] at hb
    simp only [decide_eq_true_eq] at hb'
    have hev : D.1 % 2 = 0 := by omega
    have := leftOut_eq_of_corner (shiftSeq ξ a₀) hint D.2 hDv hev (by exact hb')
    rw [leftOutPlane_eq_of_interior ξ j σ h1 hjk hint]
    unfold selTime
    change (((stageN (shiftSeq ξ a₀) k₀).leftOut _).bind _) = _
    rw [this]
    simp only [Option.bind_some]
    rw [← hli, edgeTime_lamId (shiftSeq ξ a₀) hik]
    rfl

end BipolarBusemann

end
