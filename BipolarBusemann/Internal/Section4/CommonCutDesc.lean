module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.lemma_2_15_right
public import BipolarBusemann.Frozen.Anchors.lemma_2_13_submap
public import BipolarBusemann.Internal.Section4.CommonCutBead
public import BipolarBusemann.Internal.Section4.BetaPn

/-!
# Merging of the right boundaries: a common descendant of `x_k` and `x_{k'}` (packet B6b, S16.1)

The rightmost paths from `λ_n^+` and `λ_{n'}^+` merge (`lemma_2_15_right`).  Their edges `λ_t` all have times
`t > n ≥ 0` (`Sub213`), so the merged tail is a path of the plane quiver restricted to the times `≥ 0`, hence
(BH1) of `M_{0,∞}`.  Consequently, almost surely, for all `n, n' : ℕ` the vertices `λ_n^-` and `λ_{n'}^-` of
`H0 = HalfPlane (shiftSeq ξ 0)` have a common descendant (`ae_common_descendant`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory

/-- One edge of the plane with time `≥ 0`. -/
def StepGE0 (ξ : ℤ → Step) (u v : Vtx ξ) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧ Quot.mk (Glue ξ) (t, false) = u ∧ Quot.mk (Glue ξ) (t, true) = v

theorem path_of_stepGE0 {ξ : ℤ → Step} {a b : Vtx ξ} (h : ReflTransGen (StepGE0 ξ) a b) :
    Nonempty (@Quiver.Path (PlaneSubV ξ {t : ℤ | 0 ≤ t}) _ a b) := by
  induction h with
  | refl => exact ⟨Quiver.Path.nil⟩
  | @tail b c _ hs ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨t, ht, h1, h2⟩ := hs
    exact ⟨p.cons (show @Quiver.Hom (PlaneSubV ξ {t : ℤ | 0 ≤ t}) _ b c from
      ⟨t, ht, h1, h2⟩)⟩

/-- The `k`-th edge time of the rightmost path from `λ_n^+`, and its basic properties. -/
theorem rightPath_chain {ξ : ℤ → Step} {n : ℤ} (h213 : Sub213 ξ n) {e : ℕ → ℤ}
    (he : ∀ k, rightPathPlane ξ k (n, true) = some (e k)) :
    (∀ k, n < e k) ∧ (Quot.mk (Glue ξ) (e 0, false) : Vtx ξ) = Quot.mk (Glue ξ) (n, true) ∧
      ∀ k, (Quot.mk (Glue ξ) (e (k + 1), false) : Vtx ξ) = Quot.mk (Glue ξ) (e k, true) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · exact h213.2.2.2.2.2 (Nat.succPNat k) (e k) (by
      unfold betaR
      simpa using he k)
  · have h0 : rightOutPlane ξ n true = some (e 0) := he 0
    exact rightOutPlane_vtx h0
  · have h1 : rightPathPlane ξ (k + 1) (n, true) =
        (rightPathPlane ξ k (n, true)).bind fun t => rightOutPlane ξ t true :=
      rightPathPlane_succ_right ξ k (n, true)
    rw [he (k + 1), he k] at h1
    exact rightOutPlane_vtx h1.symm

theorem reach_rightPath {ξ : ℤ → Step} {n : ℕ} (h213 : Sub213 ξ (n : ℤ)) {e : ℕ → ℤ}
    (he : ∀ k, rightPathPlane ξ k ((n : ℤ), true) = some (e k)) (k : ℕ) :
    ReflTransGen (StepGE0 ξ) (Quot.mk (Glue ξ) ((n : ℤ), false)) (Quot.mk (Glue ξ) (e k, false)) := by
  obtain ⟨hlt, h0, hs⟩ := rightPath_chain h213 he
  have hge : ∀ k, 0 ≤ e k := fun k => le_trans (by positivity) (hlt k).le
  induction k with
  | zero =>
    rw [h0]
    exact ReflTransGen.single ⟨(n : ℤ), by positivity, rfl, rfl⟩
  | succ k ih =>
    rw [hs k]
    exact ih.tail ⟨e k, hge k, rfl, rfl⟩

/-- **Common descendant (S16.1).**  Almost surely, for all `n, n'`, the vertices `λ_n^-` and `λ_{n'}^-` of
`M_{0,∞}` reach a common vertex. -/
theorem ae_common_descendant (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n n' : ℕ,
    ∃ y : HalfPlane (shiftSeq ξ 0),
      Nonempty (Quiver.Path (hatSrc ξ n) y) ∧ Nonempty (Quiver.Path (hatSrc ξ n') y) := by
  filter_upwards [lemma_2_15_right W, lemma_2_13_submap W] with ξ h15 h213 n n'
  obtain ⟨hp, hq, s, t, hst⟩ := h15 ((n : ℤ), true) ((n' : ℤ), true)
  choose e he using fun k => Option.isSome_iff_exists.1 (hp k)
  choose e' he' using fun k => Option.isSome_iff_exists.1 (hq k)
  have hmerge : e s = e' t := by
    have := hst 0
    rw [he, he'] at this
    exact Option.some.inj this
  have r1 := reach_rightPath (h213 (n : ℤ)) he s
  have r2 := reach_rightPath (h213 (n' : ℤ)) he' t
  rw [hmerge] at r1
  have P1 := path_of_stepGE0 r1
  have P2 := path_of_stepGE0 r2
  let U := usedHPEmbHalf (shiftSeq ξ 0)
  let B := halfToPlaneQEmb (halfToPlaneAt ξ 0)
  have hB : ∀ m : ℕ, B.f (⟨endId (shiftSeq ξ 0) m false, m, false, rfl⟩ : UsedHP (shiftSeq ξ 0)) =
      (Quot.mk (Glue ξ) ((m : ℤ), false) : Vtx ξ) := by
    intro m
    show (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) m false) = _
    rw [(halfToPlaneAt ξ 0).f_endId]
    simp only [zero_add]
    rfl
  obtain ⟨b, hb, pb, -⟩ := B.lift_path_mem' (hB n) P1.some
  obtain ⟨b', hb', pb', -⟩ := B.lift_path_mem' (hB n') P2.some
  have hbb : b = b' := B.inj (hb.trans hb'.symm)
  subst hbb
  exact ⟨U.f b, ⟨U.mapPath pb⟩, ⟨U.mapPath pb'⟩⟩

end BipolarBusemann.Internal.Section4

end
