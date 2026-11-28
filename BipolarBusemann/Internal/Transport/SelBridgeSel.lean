module

public import Mathlib
public import BipolarBusemann.Internal.Transport.SelBridge

/-!
# The four stage selector bridges (packet LL-T4b)

`KState.leftOut_iff_isSel` and its three siblings: at a vertex off the outer cycle, the selector
`s.leftOut v` is `some e` exactly when the rotation orbit of any dart `d0` at `v` contains a unique
dart selected by `RFMapOn.isLeftOut` (in `kRF s hs r0`), lying on the edge `e`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Ball

namespace KState

/-- Generic core of the four bridges: a nodup list of darts characterised as the darts at the vertex of
`d0` satisfying a stage predicate `q` which agrees with a rotation-system predicate `p`. -/
theorem pick_iff_isSel {s : KState} (hs : Good s) (r0 d0 : Fin (2 * s.E.length))
    (darts : List ℕ) (q : ℕ → Bool) (p : RFMapOn (Fin (2 * s.E.length)) → Fin (2 * s.E.length) → Bool)
    (hnd : darts.Nodup)
    (hmem : ∀ d : ℕ, d ∈ darts ↔ ∃ hd : d < 2 * s.E.length, s.vt d = s.vt d0.1 ∧ q d = true)
    (hq : ∀ d : Fin (2 * s.E.length), s.vt d.1 = s.vt d0.1 → q d.1 = p (kRF s hs r0) d)
    (e : ℕ) :
    pickE darts = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel p d0 d ∧ d.1 / 2 = e := by
  have key : ∀ d : Fin (2 * s.E.length), d.1 ∈ darts ↔
      ((kRF s hs r0).rot.SameCycle d0 d ∧ p (kRF s hs r0) d = true) := by
    intro d
    rw [hmem]
    have hsc : (kRF s hs r0).rot.SameCycle d0 d ↔ s.vt d.1 = s.vt d0.1 := by
      rw [eq_comm]; exact (Good.vt_eq_iff hs (x := d0) (y := d)).symm
    constructor
    · rintro ⟨_, hv, hq'⟩
      exact ⟨hsc.mpr hv, by rw [← hq d hv]; exact hq'⟩
    · rintro ⟨h1, h2⟩
      have hv := hsc.mp h1
      exact ⟨d.2, hv, by rw [hq d hv]; exact h2⟩
  constructor
  · intro h
    match darts, h, hnd, key with
    | [d], h, _, key =>
      have hd : d < 2 * s.E.length := ((hmem d).mp (by simp)).1
      refine ⟨⟨d, hd⟩, ⟨((key ⟨d, hd⟩).mp (by simp)).1, ((key ⟨d, hd⟩).mp (by simp)).2, ?_⟩, ?_⟩
      · intro d' h1 h2
        have := (key d').mpr ⟨h1, h2⟩
        simp only [List.mem_singleton] at this
        exact Fin.ext this
      · simpa [pickE] using h
    | [], h, _, _ => simp [pickE] at h
    | _ :: _ :: _, h, _, _ => simp [pickE] at h
  · rintro ⟨d, ⟨h1, h2, h3⟩, rfl⟩
    have hd : d.1 ∈ darts := (key d).mpr ⟨h1, h2⟩
    have hall : ∀ x ∈ darts, x = d.1 := by
      intro x hx
      obtain ⟨hlt, _⟩ := (hmem x).mp hx
      have := (key ⟨x, hlt⟩).mp hx
      exact congrArg Fin.val (h3 ⟨x, hlt⟩ this.1 this.2)
    match darts, hd, hnd, hall with
    | [], hd, _, _ => simp at hd
    | [x], hd, _, hall =>
      have := hall x (by simp)
      simp [pickE, this]
    | x :: y :: l, _, hnd, hall =>
      have hx := hall x (by simp)
      have hy := hall y (by simp)
      have := List.nodup_cons.mp hnd
      exact absurd (by simp [hx, hy]) this.1

theorem filter_outDarts_nodup (s : KState) (v : ℕ) (q : ℕ → Bool) :
    ((s.outDarts v).filter q).Nodup :=
  List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_range))

theorem filter_inDarts_nodup (s : KState) (v : ℕ) (q : ℕ → Bool) :
    ((s.inDarts v).filter q).Nodup :=
  List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_range))

theorem leftOut_iff_isSel {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    {d0 : Fin (2 * s.E.length)} (hv : IntV s (s.vt d0.1)) (e : ℕ) :
    s.leftOut (s.vt d0.1) = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel RFMapOn.isLeftOut d0 d ∧ d.1 / 2 = e := by
  refine Iff.trans Iff.rfl (pick_iff_isSel hs r0 d0 ((s.outDarts (s.vt d0.1)).filter s.isLeftOut) s.isLeftOut
    RFMapOn.isLeftOut (filter_outDarts_nodup _ _ _) ?_ ?_ e)
  · intro d
    rw [List.mem_filter, mem_outDarts]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_, h3⟩, h4⟩
      simp only [isLeftOut, Bool.and_eq_true] at h4
      exact h4.1
  · intro d hd
    exact isLeftOut_eq_of_interior hs r0 d (hd ▸ hv)

theorem rightOut_iff_isSel {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    {d0 : Fin (2 * s.E.length)} (hv : IntV s (s.vt d0.1)) (e : ℕ) :
    s.rightOut (s.vt d0.1) = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel RFMapOn.isRightOut d0 d ∧ d.1 / 2 = e := by
  refine Iff.trans Iff.rfl (pick_iff_isSel hs r0 d0 ((s.outDarts (s.vt d0.1)).filter s.isRightOut) s.isRightOut
    RFMapOn.isRightOut (filter_outDarts_nodup _ _ _) ?_ ?_ e)
  · intro d
    rw [List.mem_filter, mem_outDarts]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_, h3⟩, h4⟩
      simp only [isRightOut, Bool.and_eq_true] at h4
      exact h4.1
  · intro d hd
    exact isRightOut_eq_of_interior hs r0 d (hd ▸ hv)

theorem leftIn_iff_isSel {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    {d0 : Fin (2 * s.E.length)} (hv : IntV s (s.vt d0.1)) (e : ℕ) :
    s.leftIn (s.vt d0.1) = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel RFMapOn.isLeftIn d0 d ∧ d.1 / 2 = e := by
  refine Iff.trans Iff.rfl (pick_iff_isSel hs r0 d0 ((s.inDarts (s.vt d0.1)).filter s.isLeftIn) s.isLeftIn
    RFMapOn.isLeftIn (filter_inDarts_nodup _ _ _) ?_ ?_ e)
  · intro d
    rw [List.mem_filter, mem_inDarts]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_, h3⟩, h4⟩
      simp only [isLeftIn, Bool.and_eq_true] at h4
      exact h4.1
  · intro d hd
    exact isLeftIn_eq_of_interior hs r0 d (hd ▸ hv)

theorem rightIn_iff_isSel {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    {d0 : Fin (2 * s.E.length)} (hv : IntV s (s.vt d0.1)) (e : ℕ) :
    s.rightIn (s.vt d0.1) = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel RFMapOn.isRightIn d0 d ∧ d.1 / 2 = e := by
  refine Iff.trans Iff.rfl (pick_iff_isSel hs r0 d0 ((s.inDarts (s.vt d0.1)).filter s.isRightIn) s.isRightIn
    RFMapOn.isRightIn (filter_inDarts_nodup _ _ _) ?_ ?_ e)
  · intro d
    rw [List.mem_filter, mem_inDarts]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_, h3⟩, h4⟩
      simp only [isRightIn, Bool.and_eq_true] at h4
      exact h4.1
  · intro d hd
    exact isRightIn_eq_of_interior hs r0 d (hd ▸ hv)

end KState

end BipolarBusemann

end
