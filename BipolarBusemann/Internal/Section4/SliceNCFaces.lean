module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterHout

/-!
# Non-crossing of the q-most geodesics (NC), part 1: the faces along the two segments of a slice

For the slice between `p = P_{k-1}` and `q = P_k`:

* `slice_left_face_last`: when `θ = 0`, the left face of the last edge of the first segment is on the left of `q`
  (the chain of `slice_left_link` around `x_k`, before its last step); this covers the degenerate slice.
* `ae_slice_seg_faces`: almost surely, the left face of every edge of `q[0, θ)` is on the right of `p`, and every
  edge of `p[0, θ^-)` has a face on the left of `q`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

open Classical in
/-- **The left face of the last edge of the first segment is on the left of `q` when `θ = 0`** (the chain of
`slice_left_link`, before its last step). -/
theorem slice_left_face_last {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 → edgeEnd ζ (p s) false ≠ edgeEnd ζ (q t) false)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc) (hBodd : ∀ d ∈ B, d % 2 = 1) (hθ2 : θ.2 = 0)
    (HU : ∀ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = x' → d ∈ B) :
    ∃ ψ, faceSideHalf ζ (p (θ.1 - 1)) false = some ψ ∧ ψ ∈ LeftFacesHalf ζ (Set.range q) := by
  have hs := good_stageN ζ K
  have W := slice_walkCol hp hq hθ hpos hd1 hV1 hpK hqK F
  have hz := sliceWalk_zero hp hq hθ hpos hd1 hV1 hpK hqK F
  set l := sliceWalk p q θ B with hl
  have hq0 : q 0 = p θ.1 := by have := hθ 0; simp only [Nat.zero_add, hθ2] at this; exact this.symm
  have hmem : 2 * p (θ.1 - 1) ∈ l := mem_sliceWalk.mpr (Or.inl ⟨θ.1 - 1, by omega, rfl⟩)
  obtain ⟨i, hi, hil⟩ := List.mem_iff_getElem.mp hmem
  have hlen : 0 < l.length := by omega
  obtain ⟨a, hw⟩ := W.walk
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨l[(i + 1) % l.length]'(Nat.mod_lt _ hlen),
    W.lt _ (List.getElem_mem _)⟩ with hA
  obtain ⟨m, hmpos, hmo, hsec, -⟩ := W.junction hi
  have hm := hmo
  rw [hil, xor1_even] at hm
  -- the forward dart of `q 0` at the vertex
  have hT0lt : 2 * p θ.1 < 2 * (stageN ζ K).E.length := by have := hpK θ.1 le_rfl; omega
  have hvx : (stageN ζ K).vt (2 * p θ.1) = x' := by
    rw [vt_fwd]
    have h1 := edgeEnd_tail_eq ζ (hpK θ.1 le_rfl)
    have h2 := hq.1
    rw [hq0] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have hvA : (stageN ζ K).vt A.1 = (stageN ζ K).en l[i] := hw.succ_closed hi
  have hven : (stageN ζ K).en l[i] = x' := by
    rw [hil, en_fwd]
    have h1 := edgeEnd_head_eq ζ (hpK (θ.1 - 1) (by omega))
    rw [(hp.2.1 (θ.1 - 1)).2, show θ.1 - 1 + 1 = θ.1 by omega, ← hq0, hq.1] at h1
    exact (Option.some.inj h1).symm
  have hsc : (kmapCM (stageN ζ K) hs).rot.SameCycle A ⟨2 * p θ.1, hT0lt⟩ :=
    (Good.vt_eq_iff hs).mp (by rw [hvA, hven, hvx])
  obtain ⟨n0, hn0⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ j, ((kmapCM (stageN ζ K) hs).rot ^ j) A = ⟨2 * p θ.1, hT0lt⟩ := ⟨n0, hn0⟩
  have hj0 := Nat.find_spec hex
  have hj0min : ∀ j < Nat.find hex, ((kmapCM (stageN ζ K) hs).rot ^ j) A ≠ ⟨2 * p θ.1, hT0lt⟩ :=
    fun j hj => Nat.find_min hex hj
  have hT0notl : 2 * p θ.1 ∉ l := by
    intro hh
    rcases mem_sliceWalk.mp hh with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | hb
    · have := isInfGeodesic_injective hp (show p θ.1 = p t by omega); omega
    · omega
    · have := hBodd _ hb; omega
  have hj0pos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h
    · rw [h0] at hj0
      have : A.1 = 2 * p θ.1 := by simpa using congrArg Fin.val hj0
      exact absurd (this ▸ List.getElem_mem _) hT0notl
    · exact h
  -- the dart of `q 0` comes before the reverse of the last segment edge
  have hj0m : Nat.find hex < m := by
    by_contra hge
    have hge' : m ≤ Nat.find hex := by omega
    obtain ⟨m', hm'pos, hm', hsec'⟩ := W.junction_inner hi
    have hTlt : l[i] ^^^ 1 < 2 * (stageN ζ K).E.length := xor1_lt (W.lt _ (List.getElem_mem hi))
    have hmT : ((kmapCM (stageN ζ K) hs).rot ^ m) A = ⟨l[i] ^^^ 1, hTlt⟩ := Fin.ext hmo
    have hsplit : ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex - m)) ⟨l[i] ^^^ 1, hTlt⟩ =
        ⟨2 * p θ.1, hT0lt⟩ := by
      rw [← hmT, ← Equiv.Perm.mul_apply, ← pow_add, show Nat.find hex - m + m = Nat.find hex by omega]
      exact hj0
    have hne0 : Nat.find hex - m ≠ 0 := by
      intro h0
      rw [h0] at hsplit
      have := congrArg Fin.val hsplit
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at this
      rw [hil, xor1_even] at this
      omega
    by_cases hlt' : Nat.find hex - m < m'
    · obtain ⟨-, -, s3, -⟩ := hsec' (Nat.find hex - m) (by omega) hlt' _ rfl
      rw [hsplit] at s3
      by_cases hdeg : l[i] ^^^ 1 ∈ l
      · have hsu := W.succ_unique hi hdeg (vt_xor1 _ _)
        have hAT : A = ⟨l[i] ^^^ 1, hTlt⟩ := Fin.ext hsu.symm
        rw [← hAT] at hsplit
        exact hj0min _ (by omega) hsplit
      · have h4 := W.flipRule l[i] (W.lt _ (List.getElem_mem hi))
        rw [hz _ (List.getElem_mem hi), W.cW_eq _ (W.lt _ (List.getElem_mem hi)),
          ite_eq_left (List.getElem_mem hi), ite_eq_right hdeg] at h4
        change hc (2 * p θ.1) = hc (l[i] ^^^ 1) at s3
        rw [F.tail0, h4] at s3
        exact absurd s3 (by decide)
    · have hmA : ((kmapCM (stageN ζ K) hs).rot ^ m') ⟨l[i] ^^^ 1, hTlt⟩ = A := Fin.ext hm'
      apply hj0min (Nat.find hex - m - m') (by omega)
      have h5 : ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex - m - m'))
          (((kmapCM (stageN ζ K) hs).rot ^ m') ⟨l[i] ^^^ 1, hTlt⟩) = ⟨2 * p θ.1, hT0lt⟩ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show Nat.find hex - m - m' + m' = Nat.find hex - m by omega]
        exact hsplit
      rw [hmA] at h5
      exact h5
  -- the chain of faces from the left face of `q 0`
  have hnotout : ∀ j, 0 < j → j < m →
      (((kmapCM (stageN ζ K) hs).rot ^ j) A).1 ∉ (stageN ζ K).outerCycle := by
    intro j hj hjm ho
    obtain ⟨s1, -, -, -⟩ := hsec j hj hjm _ rfl
    have hv : (stageN ζ K).vt (((kmapCM (stageN ζ K) hs).rot ^ j) A).1 = x' := by
      rw [vt_rot_pow, hvA, hven]
    exact s1 (mem_sliceWalk.mpr (Or.inr (Or.inr (HU _ ho hv))))
  obtain ⟨ψ0, hψ0⟩ := faceId_of_not_outer (((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex)) A).2
    (hnotout _ hj0pos hj0m)
  have hseed : faceSideHalf ζ (q 0) false = some ψ0 := by
    rw [hj0] at hψ0
    rw [hq0]
    exact sliceFaceSide_of_stage (σ := false) (by simpa using hψ0)
  have claim : ∀ n, Nat.find hex + n < m → ∃ ψ,
      faceIdOfDart (stageN ζ K) (((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex + n)) A).1 = some ψ ∧
      ReflTransGen (fun a b => FaceAdjHalf ζ (Set.range q) a b ∨ FaceAdjHalf ζ (Set.range q) b a) ψ0 ψ := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ψ0, hψ0, ReflTransGen.refl⟩
    | succ n ih =>
      intro hn
      obtain ⟨ψ, hψ, hr⟩ := ih (by omega)
      set E := ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex + n)) A with hE
      have hE' : ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex + (n + 1))) A =
          (kmapCM (stageN ζ K) hs).rot E := by
        rw [show Nat.find hex + (n + 1) = (Nat.find hex + n) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      have hx := faceId_rot_xor E (faceId_dart hs hψ).2
      rw [hψ] at hx
      obtain ⟨s1, s2, -, -⟩ := hsec (Nat.find hex + (n + 1)) (by omega) hn _ rfl
      rw [hE'] at s1 s2 ⊢
      obtain ⟨ψ', hψ'⟩ := faceId_of_not_outer ((kmapCM (stageN ζ K) hs).rot E).2 (by
        have := hnotout (Nat.find hex + (n + 1)) (by omega) hn
        rwa [hE'] at this)
      refine ⟨ψ', hψ', hr.tail ?_⟩
      have hoff : ((kmapCM (stageN ζ K) hs).rot E).1 / 2 ∉ Set.range q := by
        rintro ⟨a', ha'⟩
        have hv : (stageN ζ K).vt ((kmapCM (stageN ζ K) hs).rot E).1 = (stageN ζ K).en l[i] := by
          rw [← hE', vt_rot_pow, hvA]
        have hpa : ((kmapCM (stageN ζ K) hs).rot E).1 / 2 = p (θ.1 + a') := by
          rw [← ha']
          have := hθ a'
          rw [hθ2, Nat.add_zero, Nat.add_comm] at this
          exact this.symm
        have := sliceWalk_tail_dart hp hq hθ hpos hpK hqK F (List.getElem_mem hi)
          ((kmapCM (stageN ζ K) hs).rot E).2 hpa hv
        -- the dart of `q 0` would be met twice
        have hrep : ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex + (n + 1))) A =
            ((kmapCM (stageN ζ K) hs).rot ^ (Nat.find hex)) A := by
          rw [hE', hj0]; exact Fin.ext this
        have hfix : ((kmapCM (stageN ζ K) hs).rot ^ (n + 1)) A = A := by
          have := hrep
          rw [show Nat.find hex + (n + 1) = Nat.find hex + (n + 1) from rfl, pow_add,
            Equiv.Perm.mul_apply] at this
          exact (Equiv.injective _) this
        obtain ⟨t1, -, -, -⟩ := hsec (n + 1) (by omega) (by omega) _ rfl
        rw [hfix] at t1
        exact t1 (List.getElem_mem _)
      have ha := sliceFaceSide_of_stage_dart hψ'
      have hb := sliceFaceSide_of_stage_dart hx
      rw [xor1_div] at hb
      rcases Nat.even_or_odd' ((kmapCM (stageN ζ K) hs).rot E).1 with ⟨c, hc' | hc'⟩
      · have e1 : decide (((kmapCM (stageN ζ K) hs).rot E).1 % 2 = 1) = false := by rw [hc']; simp
        have e2 : decide ((((kmapCM (stageN ζ K) hs).rot E).1 ^^^ 1) % 2 = 1) = true := by
          rw [hc', xor1_even]; simp
        rw [e1] at ha
        rw [e2] at hb
        exact Or.inr ⟨_, hoff, ha, hb⟩
      · have e1 : decide (((kmapCM (stageN ζ K) hs).rot E).1 % 2 = 1) = true := by rw [hc']; simp
        have e2 : decide ((((kmapCM (stageN ζ K) hs).rot E).1 ^^^ 1) % 2 = 1) = false := by
          rw [hc', xor1_odd]; simp
        rw [e1] at ha
        rw [e2] at hb
        exact Or.inl ⟨_, hoff, hb, ha⟩
  obtain ⟨ψ, hψ, hr⟩ := claim (m - 1 - Nat.find hex) (by omega)
  rw [show Nat.find hex + (m - 1 - Nat.find hex) = m - 1 by omega] at hψ
  have hx := faceId_rot_xor _ (faceId_dart hs hψ).2
  rw [hψ] at hx
  have e : ((kmapCM (stageN ζ K) hs).rot (((kmapCM (stageN ζ K) hs).rot ^ (m - 1)) A)).1 =
      2 * p (θ.1 - 1) + 1 := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]; exact hm
  rw [e, xor1_odd] at hx
  have hleft : faceSideHalf ζ (p (θ.1 - 1)) false = some ψ :=
    sliceFaceSide_of_stage (σ := false) (by simpa using hx)
  exact ⟨ψ, hleft, ⟨q 0, ⟨0, rfl⟩, ψ0, hseed, hr⟩⟩


/-- **The faces along the two segments of a slice.**  Almost surely, for the slice between `p = P_{k-1}` and
`q = P_k`: the left face of every edge of `q[0, θ)` is on the right of `p`, and every edge of `p[0, θ^-)` has a
face on the left of `q`. -/
theorem ae_slice_seg_faces (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      (∀ t < θ.2, ∃ f, faceSideHalf (shiftSeq ξ 0) (q t) false = some f ∧
        f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p)) ∧
      (∀ t < θ.1, ∃ σ f, faceSideHalf (shiftSeq ξ 0) (p t) σ = some f ∧
        f ∈ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) := by
  filter_upwards [ae_sliceLate W X left, ae_planeReg W, ae_goodSeq_all W]
    with ξ hlate hreg hG k p q θ hp hq hθ
  have hR := hR_of_oscZ hreg.osc
  obtain ⟨hLz, hRz⟩ := hG 0
  obtain ⟨x, x', hev⟩ := hlate k p q θ hp hq hθ
  obtain ⟨x'', hx'', hqq⟩ := qGeod_isQMost hq
  have hU : ∀ᶠ K in atTop, 0 < k → ∀ d ∈ (stageN (shiftSeq ξ 0) K).outerCycle,
      (stageN (shiftSeq ξ 0) K).vt d = x'' →
      d = 2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1 := by
    by_cases hk : 0 < k
    · have hx3 : xk (shiftSeq ξ 0) (((k - 1).toNat : ℤ) + 1) = some x'' := by
        rw [show (((k - 1).toNat : ℤ) + 1) = k by omega]; exact hx''
      filter_upwards [east_outer_unique hLz hRz hR (k - 1).toNat hx3] with K hK _ using hK
    · exact Eventually.of_forall fun K hk' => absurd hk' hk
  obtain ⟨K, ⟨B, hc, L, hEast, hWest⟩, hUK⟩ := (hev.and hU).exists
  have hxx : x'' = x' := Option.some.inj (hqq.1.1.symm.trans L.hq.1)
  subst hxx
  have hBodd : ∀ d ∈ B, d % 2 = 1 := by
    intro d hd
    rcases lt_or_ge 0 k with hk | hk
    · rw [hEast hk] at hd
      rw [List.mem_singleton.mp hd]; omega
    · obtain ⟨e, -, rfl⟩ := hWest hk d hd; omega
  have W' := L.walkCol
  by_cases hdeg : ∃ e ∈ sliceWalk p q θ B, e ^^^ 1 ∈ sliceWalk p q θ B
  · obtain ⟨e₀, he₀, he₀'⟩ := hdeg
    have hall := W'.deg_all he₀ he₀'
    have hθ2 : θ.2 = 0 := by
      by_contra hne
      have h1 : 2 * q 0 + 1 ∈ sliceWalk p q θ B :=
        mem_sliceWalk.mpr (Or.inr (Or.inl ⟨0, by omega, rfl⟩))
      have h2 := hall _ h1
      rw [xor1_odd] at h2
      rcases mem_sliceWalk.mp h2 with ⟨s, hs, he⟩ | ⟨s, hs, he⟩ | hb
      · exact L.hd1 s 0 hs (by omega)
      · omega
      · have := hBodd _ hb; omega
    refine ⟨fun t ht => by omega, fun t ht => ?_⟩
    -- the reverse of a segment dart is the boundary dart
    have hrev : ∀ s < θ.1, 0 < k ∧ p s = lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) := by
      intro s hs
      have h1 : 2 * p s ∈ sliceWalk p q θ B := mem_sliceWalk.mpr (Or.inl ⟨s, hs, rfl⟩)
      have h2 := hall _ h1
      rw [xor1_even] at h2
      rcases mem_sliceWalk.mp h2 with ⟨s', hs', he⟩ | ⟨s', hs', he⟩ | hb
      · omega
      · omega
      · rcases lt_or_ge 0 k with hk | hk
        · rw [hEast hk] at hb
          exact ⟨hk, by have := List.mem_singleton.mp hb; omega⟩
        · exfalso
          obtain ⟨e, he, hde⟩ := hWest hk _ hb
          have hm := (good_stageN _ K).inv.wf.ll e he
          rw [show e = p s by omega, L.HPp s hs] at hm
          exact absurd hm (by simp)
    obtain ⟨hk, hpt⟩ := hrev t ht
    obtain ⟨-, hpl⟩ := hrev (θ.1 - 1) (by omega)
    have htl : θ.1 - 1 = t := isInfGeodesic_injective L.hp (hpl.trans hpt.symm)
    obtain ⟨ψ, hψ, hψL⟩ := slice_left_face_last L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F
      hBodd hθ2 (fun d hd hv => by rw [hEast hk, hUK hk d hd hv]; simp)
    rw [htl] at hψ
    exact ⟨false, ψ, hψ, hψL⟩
  · have hnd : ∀ e ∈ sliceWalk p q θ B, e ^^^ 1 ∉ sliceWalk p q θ B := fun e he he' =>
      hdeg ⟨e, he, he'⟩
    have hcol := slice_collar L.hp L.hq L.hθ L.hpos L.hd1 L.hV1 L.hpK L.hqK L.F L.hLq0 hnd
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨f, hf, hfR⟩ := hcol _ (mem_sliceWalk.mpr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
      rw [xor1_odd] at hf
      exact ⟨f, sliceFaceSide_of_stage (σ := false) (by simpa using hf), hfR.1⟩
    · obtain ⟨f, hf, hfR⟩ := hcol _ (mem_sliceWalk.mpr (Or.inl ⟨t, ht, rfl⟩))
      rw [xor1_even] at hf
      exact ⟨true, f, sliceFaceSide_of_stage (σ := true) (by simpa using hf), hfR.2⟩

end BipolarBusemann.Internal.Section4

end
