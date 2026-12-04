module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreDone

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 9: `SegGeodCoreOn` and `slices_determined`

* `segGeodCoreOn_good5`: **the geodesic core on the almost sure good set `SliceGood5`**: a partial isomorphism
  of the sides maps the darts of `p[0, θ^-)`, `q[0, θ)` onto the corresponding darts, and `θ' = θ`
  (`geod_transport` for `p` and `q` up to a common vertex of `P_m`, then the minimality of the coalescence
  numbers in both walks).
* `slices_determined`: **the slices are determined by the sides**, uniform form
  (`review/plans/chain47-interface.md` §4), unconditionally.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- **The geodesic core on `SliceGood5`.** -/
theorem segGeodCoreOn_good5 (left : Bool) (X : XDPKind) :
    SegGeodCoreOn (SliceGood5 left X) left X := by
  intro ζ ζ' hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨ap, bp, hap⟩ := hg.2.2.1 m (k - 1) pm p hpm hp
  obtain ⟨aq, bq, haq⟩ := hg.2.2.1 m k pm q hpm hq
  obtain ⟨ap', bp', hap'⟩ := hg'.2.2.1 m' (k' - 1) pm' p' hpm' hp'
  obtain ⟨aq', bq', haq'⟩ := hg'.2.2.1 m' k' pm' q' hpm' hq'
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ : ∃ N, bp < N ∧ bq < N ∧ bp' < N ∧ bq' < N :=
    ⟨bp + bq + bp' + bq' + 1, by omega, by omega, by omega, by omega⟩
  -- the positions of `P_{k-1}` and `P_k` on the side
  have hjp : (k - 1 = m ∧ k' - 1 = m') ∨
      ((if side then ∃ d : ℕ, k - 1 = m - d ∧ k' - 1 = m' - d
        else ∃ d : ℕ, k - 1 = m + 1 + d ∧ k' - 1 = m' + 1 + d) ∧
       (if side then ∃ d : ℕ, k - 1 + 1 = m - d ∧ k' - 1 + 1 = m' - d
        else ∃ d : ℕ, k - 1 + 1 = m + 1 + d ∧ k' - 1 + 1 = m' + 1 + d)) := by
    cases side
    · simp only [Bool.false_eq_true, ite_false] at hkk ⊢
      obtain ⟨d, hd, hd'⟩ := hkk
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · left; simp only [Nat.cast_zero] at hd hd'; omega
      · right
        obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        push_cast at hd hd'
        exact ⟨⟨e, by omega, by omega⟩, ⟨e + 1, by push_cast; omega, by push_cast; omega⟩⟩
    · simp only [ite_true] at hkk ⊢
      obtain ⟨d, hd, hd'⟩ := hkk
      right
      exact ⟨⟨d + 1, by push_cast; omega, by push_cast; omega⟩, ⟨d, by omega, by omega⟩⟩
  have hjq : (k = m ∧ k' = m') ∨
      ((if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d
        else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) ∧
       (if side then ∃ d : ℕ, k + 1 = m - d ∧ k' + 1 = m' - d
        else ∃ d : ℕ, k + 1 = m + 1 + d ∧ k' + 1 = m' + 1 + d)) := by
    cases side
    · simp only [Bool.false_eq_true, ite_false] at hkk ⊢
      obtain ⟨d, hd, hd'⟩ := hkk
      right
      exact ⟨⟨d, hd, hd'⟩, ⟨d + 1, by push_cast; omega, by push_cast; omega⟩⟩
    · simp only [ite_true] at hkk ⊢
      obtain ⟨d, hd, hd'⟩ := hkk
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · left; simp only [Nat.cast_zero] at hd hd'; omega
      · right
        obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        push_cast at hd hd'
        exact ⟨⟨e + 1, by push_cast; omega, by push_cast; omega⟩, ⟨e, by omega, by omega⟩⟩
  obtain ⟨Rp, hRp⟩ := geod_transport hg hg' side hpm hpm' hp hp' hjp hap hap' hN1 hN3
  obtain ⟨Rq, hRq⟩ := geod_transport hg hg' side hpm hpm' hq hq' hjq haq haq' hN2 hN4
  obtain ⟨xq, -, hQq⟩ := qGeod_isQMost hq
  obtain ⟨xq', -, hQq'⟩ := qGeod_isQMost hq'
  have hqinj := isInfGeodesic_injective hQq.1
  have hqinj' := isInfGeodesic_injective hQq'.1
  have hpq := coalescence_spec hθ
  have hpq' := coalescence_spec hθ'
  -- the tails on `P_m`
  have hpt : ∀ u, p (ap + (N - bp) + u) = pm (N + u) := fun u => by
    have := hap (N - bp + u)
    rwa [show N - bp + u + ap = ap + (N - bp) + u by omega, show N - bp + u + bp = N + u by omega]
      at this
  have hqt : ∀ u, q (aq + (N - bq) + u) = pm (N + u) := fun u => by
    have := haq (N - bq + u)
    rwa [show N - bq + u + aq = aq + (N - bq) + u by omega, show N - bq + u + bq = N + u by omega]
      at this
  have hpt' : ∀ u, p' (ap' + (N - bp') + u) = pm' (N + u) := fun u => by
    have := hap' (N - bp' + u)
    rwa [show N - bp' + u + ap' = ap' + (N - bp') + u by omega,
      show N - bp' + u + bp' = N + u by omega] at this
  have hqt' : ∀ u, q' (aq' + (N - bq') + u) = pm' (N + u) := fun u => by
    have := haq' (N - bq' + u)
    rwa [show N - bq' + u + aq' = aq' + (N - bq') + u by omega,
      show N - bq' + u + bq' = N + u by omega] at this
  have hle := hpq.2 (ap + (N - bp), aq + (N - bq)) (fun t => by
    show p (t + (ap + (N - bp))) = q (t + (aq + (N - bq)))
    rw [show t + (ap + (N - bp)) = ap + (N - bp) + t by omega,
      show t + (aq + (N - bq)) = aq + (N - bq) + t by omega, hpt, hqt])
  have hle' := hpq'.2 (ap' + (N - bp'), aq' + (N - bq')) (fun t => by
    show p' (t + (ap' + (N - bp'))) = q' (t + (aq' + (N - bq')))
    rw [show t + (ap' + (N - bp')) = ap' + (N - bp') + t by omega,
      show t + (aq' + (N - bq')) = aq' + (N - bq') + t by omega, hpt', hqt'])
  simp only at hle hle'
  have hoff : aq + (N - bq) + θ.1 = ap + (N - bp) + θ.2 := by
    have h1 := hpq.1 (ap + (N - bp) - θ.1)
    rw [show ap + (N - bp) - θ.1 + θ.1 = ap + (N - bp) + 0 by omega, hpt 0, ← hqt 0] at h1
    have := hqinj h1
    omega
  have hoff' : aq' + (N - bq') + θ'.1 = ap' + (N - bp') + θ'.2 := by
    have h1 := hpq'.1 (ap' + (N - bp') - θ'.1)
    rw [show ap' + (N - bp') - θ'.1 + θ'.1 = ap' + (N - bp') + 0 by omega, hpt' 0, ← hqt' 0] at h1
    have := hqinj' h1
    omega
  refine ⟨max (r + 1) (max Rp Rq), le_max_left _ _, ?_⟩
  filter_upwards [hRp _ (le_trans (le_max_left _ _) (le_max_right _ _)),
    hRq _ (le_trans (le_max_right _ _) (le_max_right _ _))] with K h1 h2
  filter_upwards [h1, h2] with K' h1' h2' f hf _
  obtain ⟨hip, hpf⟩ := h1' f hf
  obtain ⟨hiq, hqf⟩ := h2' f hf
  have hsp := restrSpec_of_restrPartIso hf
  -- `θ` is a coalescence pair of `(p', q')`
  have hA : ∀ t, p' (t + θ.1) = q' (t + θ.2) := by
    intro t
    by_cases h : t + θ.1 < ap + (N - bp)
    · have e1 := (hpf (t + θ.1) h).2
      have e2 := (hqf (t + θ.2) (by omega)).2
      rw [hpq.1 t, e2] at e1
      omega
    · obtain ⟨u, hu⟩ : ∃ u, t + θ.1 = ap + (N - bp) + u := ⟨t + θ.1 - (ap + (N - bp)), by omega⟩
      rw [show t + θ.1 = ap' + (N - bp') + u by omega,
        show t + θ.2 = aq' + (N - bq') + u by omega, hpt', hqt']
  have hB : ∀ t, p (t + θ'.1) = q (t + θ'.2) := by
    intro t
    by_cases h : t + θ'.1 < ap + (N - bp)
    · have e1 := hpf (t + θ'.1) h
      have e2 := hqf (t + θ'.2) (by omega)
      have e3 : f (2 * p (t + θ'.1)) = f (2 * q (t + θ'.2)) := by
        rw [e1.2, e2.2, hpq'.1 t]
      have := hsp.inj _ _ e1.1 e2.1 e3
      omega
    · obtain ⟨u, hu⟩ : ∃ u, t + θ'.1 = ap + (N - bp) + u := ⟨t + θ'.1 - (ap + (N - bp)), by omega⟩
      rw [hu, show t + θ'.2 = aq + (N - bq) + u by omega, hpt, hqt]
  have hl1 := hpq'.2 θ hA
  have hl2 := hpq.2 θ' hB
  have hθθ : θ' = θ := Prod.ext (le_antisymm hl1.1 hl2.1) (le_antisymm hl1.2 hl2.2)
  exact ⟨hθθ, fun t ht => (hpf t (by omega)).2, fun t ht => (hqf t (by omega)).2⟩

/-- **The slices are determined by the sides** (uniform form).  There are measurable functions `ΦL d`, `ΦR d`
such that almost surely, for every `m`, the slices `G_{m-d}` are functions of the left side map of `P_m` and
the slices `G_{m+1+d}` are functions of its right side map. -/
theorem slices_determined (W : Weights) (X : XDPKind) (left : Bool) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) :=
  slices_determined_of_coresOn W X left (SliceGood5 left X) (ae_sliceGood5 W X left)
    (fun _ h => h.1.1) (segGeodCoreOn_good5 left X)
    (fun h h' => segArcCoreOn_good4 left X h.1 h'.1)

end BipolarBusemann.Internal.Section4

end
