module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterInst

/-!
# Slice structure (packet SS), round 3: the collar of the slice is in the region

* `sliceFaceSide_of_stage`, `faceId_of_not_outer`, `phi_xor_eq_rot_inv`, `faceId_rot_xor`: stage faces and the
  rotation.
* `WalkCol.deg_all`: a closed boundary walk containing a dart and its reverse consists of these two darts.
* `sliceWalk_end`, `sliceWalk_tail_dart`: the vertices of the boundary walk of the slice; the only dart of an
  edge of the common tail at such a vertex is the forward dart of its first edge.
* `slice_collar`: in a late stage with a frame, the face on the right of every dart of a non-degenerate
  boundary walk is a face of the region `Right(p) ∩ Left(q)` (the `⊇` half of the finite model, for the faces
  along the boundary).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- A recorded face id of a stage is the face of `M_{0,∞}`. -/
theorem sliceFaceSide_of_stage {ζ : ℕ → Step} {K e f : ℕ} {σ : Bool}
    (h : faceIdOfDart (stageN ζ K) (2 * e + if σ then 1 else 0) = some f) : faceSideHalf ζ e σ = some f := by
  unfold faceSideHalf
  apply evLim_eq_some
  rw [eventually_atTop]
  exact ⟨K, fun K' hK' => faceIdOfDart_mono ζ hK' h⟩

/-- The same for a dart. -/
theorem sliceFaceSide_of_stage_dart {ζ : ℕ → Step} {K d f : ℕ}
    (h : faceIdOfDart (stageN ζ K) d = some f) : faceSideHalf ζ (d / 2) (decide (d % 2 = 1)) = some f := by
  apply sliceFaceSide_of_stage (K := K)
  rcases Nat.even_or_odd' d with ⟨a, rfl | rfl⟩
  · have e1 : 2 * a / 2 = a := by omega
    have e2 : ¬ (2 * a % 2 = 1) := by omega
    simpa [e1, e2] using h
  · have e1 : (2 * a + 1) / 2 = a := by omega
    have e2 : (2 * a + 1) % 2 = 1 := by omega
    simpa [e1, e2] using h

/-- A dart of a stage off the outer cycle has a recorded face id. -/
theorem faceId_of_not_outer {ζ : ℕ → Step} {K d : ℕ} (hd : d < 2 * (stageN ζ K).E.length)
    (ho : d ∉ (stageN ζ K).outerCycle) : ∃ f, faceIdOfDart (stageN ζ K) d = some f := by
  obtain ⟨t, x, y, ht, hz, hmem⟩ := dart_face_origin hd ho
  exact ⟨_, faceId_newFace_stage hz (by omega) hmem⟩

/-- The face permutation and the rotation: `phi (D xor 1) = rot⁻¹ D`. -/
theorem phi_xor_eq_rot_inv {s : KState} (hs : Good s) (D : Fin (2 * s.E.length)) :
    phiOf hs ⟨D.1 ^^^ 1, xor1_lt D.2⟩ = (kmapCM s hs).rot⁻¹ D := by
  rw [Equiv.Perm.eq_inv_iff_eq]
  show alphaPerm s.E.length ((phiOf hs)⁻¹ (phiOf hs ⟨D.1 ^^^ 1, xor1_lt D.2⟩)) = D
  have e : (phiOf hs)⁻¹ (phiOf hs ⟨D.1 ^^^ 1, xor1_lt D.2⟩) = ⟨D.1 ^^^ 1, xor1_lt D.2⟩ := by simp
  rw [e]
  apply Fin.ext
  simp [xor1_xor1]

/-- Two darts with the same recorded face: the reverse of `rot E` and `E`. -/
theorem faceId_rot_xor {ζ : ℕ → Step} {K : ℕ} (E : Fin (2 * (stageN ζ K).E.length))
    (ho : E.1 ∉ (stageN ζ K).outerCycle) :
    faceIdOfDart (stageN ζ K) (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot E).1 ^^^ 1) =
      faceIdOfDart (stageN ζ K) E.1 := by
  have hs := good_stageN ζ K
  set R := (kmapCM (stageN ζ K) hs).rot E with hR
  have h1 := phi_xor_eq_rot_inv hs R
  have e : (kmapCM (stageN ζ K) hs).rot⁻¹ R = E := by rw [hR]; simp
  rw [e] at h1
  have hsc : (phiOf hs).SameCycle ⟨R.1 ^^^ 1, xor1_lt R.2⟩ E := ⟨1, by simpa using h1⟩
  have ho' : (⟨R.1 ^^^ 1, xor1_lt R.2⟩ : Fin _).1 ∉ (stageN ζ K).outerCycle := fun hh =>
    ho (CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) hh hsc)
  exact (faceIdOfDart_iff_sameCycle hs (facesShape_stageN ζ K) ho' ho).mpr hsc

/-- If a closed boundary walk contains a dart and its reverse, it consists of these two darts. -/
theorem WalkCol.deg_all {s : KState} {hs : Good s} {hc cW : ℕ → ZMod 2} {l : List ℕ}
    (W : WalkCol s hs hc cW l) {d : ℕ} (hd : d ∈ l) (hd' : d ^^^ 1 ∈ l) : ∀ e ∈ l, e ^^^ 1 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hd'
  have h1 := W.succ_unique hi hd' (vt_xor1 s _)
  have h2 : l[i] = l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    refine W.succ_unique hj (List.getElem_mem hi) ?_
    rw [hje]
    have := vt_xor1 s (l[i] ^^^ 1); rw [xor1_xor1] at this; exact this
  have e1 : j = (i + 1) % l.length := (W.nodup.getElem_inj_iff).mp (hje.trans h1)
  have e2 : i = (j + 1) % l.length := (W.nodup.getElem_inj_iff).mp h2
  have hne : i ≠ j := by
    intro hij; subst hij
    have hx : l[i] ^^^ 1 = l[i] := hje.symm
    rcases Nat.even_or_odd' l[i] with ⟨a, ha | ha⟩
    · rw [ha, xor1_even] at hx; omega
    · rw [ha, xor1_odd] at hx; omega
  have hlen : l.length = 2 := by
    rcases Nat.lt_or_ge (i + 1) l.length with h | h
    · rw [Nat.mod_eq_of_lt h] at e1
      rcases Nat.lt_or_ge (j + 1) l.length with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at e2; omega
      · rw [show j + 1 = l.length by omega, Nat.mod_self] at e2; omega
    · rw [show i + 1 = l.length by omega, Nat.mod_self] at e1
      rcases Nat.lt_or_ge (j + 1) l.length with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at e2; omega
      · omega
  intro e he
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
  have hcases : n = i ∨ n = j := by omega
  rcases hcases with rfl | rfl
  · exact hd'
  · rw [hje, xor1_xor1]; exact hd

/-- The end of a dart of the boundary walk of the slice, in terms of `M_{0,∞}`. -/
theorem sliceWalk_end {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc) {d : ℕ} (hd : d ∈ sliceWalk p q θ B) :
    (∃ t < θ.1, d = 2 * p t ∧ edgeEnd ζ (p (t + 1)) false = some ((stageN ζ K).en d)) ∨
    (∃ t < θ.2, d = 2 * q t + 1 ∧ edgeEnd ζ (q t) false = some ((stageN ζ K).en d)) ∨
    (d ∈ B ∧ ((stageN ζ K).en d = x ∨ ¬ HasOut ζ ((stageN ζ K).en d))) := by
  rcases mem_sliceWalk.mp hd with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hb
  · refine Or.inl ⟨t, ht, rfl, ?_⟩
    rw [en_fwd, ← (hp.2.1 t).2]; exact edgeEnd_head_eq ζ (hpK t (by omega))
  · refine Or.inr (Or.inl ⟨t, ht, rfl, ?_⟩)
    rw [en_bwd]; exact edgeEnd_tail_eq ζ (hqK t (by omega))
  · refine Or.inr (Or.inr ⟨hb, ?_⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    by_cases hi' : i + 1 < B.length
    · have hstep := F.walk.step i hi'
      rcases F.vtB _ (List.getElem_mem hi') with h | h
      · exact absurd (hstep.symm.trans h) (F.enB_ne _ hb)
      · right; rw [← hstep]; exact h
    · left
      have hl := F.walk.end_last F.ne
      have : B.getLast F.ne = B[i] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [← this]; exact hl

theorem hasOut_of_tail {ζ : ℕ → Step} {e v : ℕ} (ha : IsActiveEdge ζ e) (hv : edgeEnd ζ e false = some v) :
    HasOut ζ v := by
  obtain ⟨k', rfl⟩ := ha
  have := edgeEnd_lamId ζ k' false
  rw [hv] at this
  exact ⟨k', (Option.some.inj this).symm⟩

/-- **A dart of an edge of the common tail at a vertex of the boundary walk is the forward dart of the first
edge of the tail.** -/
theorem sliceWalk_tail_dart {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ}
    {B : List ℕ} {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc) {d : ℕ} (hd : d ∈ sliceWalk p q θ B) {E a : ℕ}
    (hE : E < 2 * (stageN ζ K).E.length) (hEa : E / 2 = p (θ.1 + a))
    (hv : (stageN ζ K).vt E = (stageN ζ K).en d) : E = 2 * p θ.1 := by
  have hlt : p (θ.1 + a) < (stageN ζ K).E.length := by omega
  have hpq : ∀ b, p (θ.1 + b) = q (θ.2 + b) := fun b => by
    have := hθ b; rwa [Nat.add_comm b, Nat.add_comm b] at this
  -- the vertex of `E` in `M_{0,∞}`
  have hvE : ∃ i, θ.1 + a ≤ i ∧ edgeEnd ζ (p i) false = some ((stageN ζ K).vt E) ∧
      (i = θ.1 + a → E = 2 * p (θ.1 + a)) := by
    rcases Nat.even_or_odd' E with ⟨c, rfl | rfl⟩
    · have hc' : c = p (θ.1 + a) := by omega
      refine ⟨θ.1 + a, le_rfl, ?_, fun _ => by rw [hc']⟩
      rw [vt_fwd, hc']; exact edgeEnd_tail_eq ζ hlt
    · have hc' : c = p (θ.1 + a) := by omega
      refine ⟨θ.1 + a + 1, by omega, ?_, fun h => by omega⟩
      rw [vt_bwd, hc', ← (hp.2.1 (θ.1 + a)).2]; exact edgeEnd_head_eq ζ hlt
  obtain ⟨i, hi, hvi, hEi⟩ := hvE
  rw [hv] at hvi
  rcases sliceWalk_end hp hq hpK hqK F hd with ⟨t, ht, -, he⟩ | ⟨t, ht, -, he⟩ | ⟨-, he | he⟩
  · have := isInfGeodesic_tail_injective hp (hvi.trans he.symm)
    have ha : a = 0 := by omega
    subst ha
    exact hEi (by omega)
  · exfalso
    have e1 := hpq (i - θ.1)
    rw [show θ.1 + (i - θ.1) = i by omega] at e1
    rw [e1] at hvi
    have := isInfGeodesic_tail_injective hq (hvi.trans he.symm)
    omega
  · exfalso
    rw [he, ← hp.1] at hvi
    have := isInfGeodesic_tail_injective hp hvi
    omega
  · exact absurd (hasOut_of_tail (hp.2.1 i).1 hvi) he

theorem sliceWalk_zero_eq {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ} (hpos : 1 ≤ θ.1)
    (h0 : 0 < (sliceWalk p q θ B).length) : (sliceWalk p q θ B)[0] = 2 * p 0 := by
  obtain ⟨n, hn⟩ : ∃ n, θ.1 = n + 1 := ⟨θ.1 - 1, by omega⟩
  have : (sliceWalk p q θ B)[0]? = some (2 * p 0) := by
    simp [sliceWalk, hn, List.range_succ_eq_map]
  rw [List.getElem?_eq_getElem h0] at this
  exact Option.some.inj this

open Classical in
/-- **The collar of the slice is in the region.**  In a late stage with a frame, if the boundary walk is not
degenerate, the face on the right of every dart of the boundary walk is a face of the region
`Right(p) ∩ Left(q)`: the right faces of consecutive darts are joined around their common vertex by faces of
colour `1` across edges off the two geodesics, the right face of `p 0` is a seed on the right of `p`, and the
left face of `q 0` is a seed on the left of `q` (for `θ = 0` the link to the left of `q` is the hypothesis
`hLq0`). -/
theorem slice_collar {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 → edgeEnd ζ (p s) false ≠ edgeEnd ζ (q t) false)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc)
    (hLq0 : θ.2 = 0 → ∀ f, faceIdOfDart (stageN ζ K) (2 * p (θ.1 - 1) + 1) = some f →
      f ∈ LeftFacesHalf ζ (Set.range q))
    (hnd : ∀ d ∈ sliceWalk p q θ B, d ^^^ 1 ∉ sliceWalk p q θ B) :
    ∀ d ∈ sliceWalk p q θ B, ∃ f, faceIdOfDart (stageN ζ K) (d ^^^ 1) = some f ∧
      f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q) := by
  have hs := good_stageN ζ K
  have W := slice_walkCol hp hq hθ hpos hd1 hV1 hpK hqK F
  have hz := sliceWalk_zero hp hq hθ hpos hd1 hV1 hpK hqK F
  set l := sliceWalk p q θ B with hl
  have hpq : ∀ b, p (θ.1 + b) = q (θ.2 + b) := fun b => by
    have := hθ b; rwa [Nat.add_comm b, Nat.add_comm b] at this
  have hone : ∀ d ∈ l, hc (d ^^^ 1) = 1 := by
    intro d hd
    rw [W.flipRule d (W.lt d hd), hz d hd, W.cW_eq d (W.lt d hd), ite_eq_left hd, ite_eq_right (hnd d hd)]
    simp
  have hnout : ∀ E, hc E = 1 → E ∉ (stageN ζ K).outerCycle := by
    intro E hE ho
    rw [F.outer0 E ho] at hE
    exact absurd hE (by decide)
  have hlen : 0 < l.length := by
    have : 2 * p 0 ∈ l := mem_sliceWalk.mpr (Or.inl ⟨0, by omega, rfl⟩)
    exact List.length_pos_of_mem this
  -- edges of the inner sectors are off the two geodesics
  have hedge : ∀ i (hi : i < l.length) (E : Fin (2 * (stageN ζ K).E.length)),
      (stageN ζ K).vt E.1 = (stageN ζ K).en l[i] → E.1 ∉ l → E.1 ^^^ 1 ∉ l → hc E.1 = 1 →
      E.1 / 2 ∉ Set.range p ∪ Set.range q := by
    intro i hi E hv h1 h2 h3
    have tailcase : ∀ a, E.1 / 2 = p (θ.1 + a) → False := by
      intro a ha
      have := sliceWalk_tail_dart hp hq hθ hpos hpK hqK F (List.getElem_mem hi) E.2 ha hv
      rw [this, F.tail0] at h3
      exact absurd h3 (by decide)
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · by_cases hat : a < θ.1
      · have hm : 2 * p a ∈ l := mem_sliceWalk.mpr (Or.inl ⟨a, hat, rfl⟩)
        rcases Nat.even_or_odd' E.1 with ⟨c, hc' | hc'⟩
        · exact h1 (by rw [hc', show c = p a by omega]; exact hm)
        · exact h2 (by rw [hc', xor1_odd, show c = p a by omega]; exact hm)
      · exact tailcase (a - θ.1) (by rw [show θ.1 + (a - θ.1) = a by omega]; exact ha.symm)
    · by_cases hat : a < θ.2
      · have hm : 2 * q a + 1 ∈ l := mem_sliceWalk.mpr (Or.inr (Or.inl ⟨a, hat, rfl⟩))
        rcases Nat.even_or_odd' E.1 with ⟨c, hc' | hc'⟩
        · exact h2 (by rw [hc', xor1_even, show c = q a by omega]; exact hm)
        · exact h1 (by rw [hc', show c = q a by omega]; exact hm)
      · refine tailcase (a - θ.2) ?_
        rw [hpq, show θ.2 + (a - θ.2) = a by omega]; exact ha.symm
  -- the link around one vertex
  have hlink : ∀ i (hi : i < l.length), ∃ f f', faceIdOfDart (stageN ζ K) (l[i] ^^^ 1) = some f ∧
      faceIdOfDart (stageN ζ K) ((l[(i + 1) % l.length]'(Nat.mod_lt _ hlen)) ^^^ 1) = some f' ∧
      ReflTransGen (fun a b => FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
        FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) f f' := by
    intro i hi
    obtain ⟨m, hmpos, hm, hsec⟩ := W.junction_inner hi
    have hTlt : l[i] ^^^ 1 < 2 * (stageN ζ K).E.length := xor1_lt (W.lt _ (List.getElem_mem hi))
    obtain ⟨f0, hf0⟩ := faceId_of_not_outer hTlt (hnout _ (hone _ (List.getElem_mem hi)))
    have claim : ∀ j < m, ∃ fj, faceIdOfDart (stageN ζ K)
        (((kmapCM (stageN ζ K) hs).rot ^ j) ⟨l[i] ^^^ 1, hTlt⟩).1 = some fj ∧
        ReflTransGen (fun a b => FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
          FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) f0 fj := by
      intro j
      induction j with
      | zero => intro _; exact ⟨f0, by simpa using hf0, ReflTransGen.refl⟩
      | succ j ih =>
        intro hj
        obtain ⟨fj, hfj, hr⟩ := ih (by omega)
        set E := ((kmapCM (stageN ζ K) hs).rot ^ j) ⟨l[i] ^^^ 1, hTlt⟩ with hE
        have hE' : ((kmapCM (stageN ζ K) hs).rot ^ (j + 1)) ⟨l[i] ^^^ 1, hTlt⟩ =
            (kmapCM (stageN ζ K) hs).rot E := by rw [pow_succ', Equiv.Perm.mul_apply]
        obtain ⟨s1, s2, s3, s4⟩ := hsec (j + 1) (by omega) hj _ rfl
        rw [hE'] at s1 s2 s3 s4 ⊢
        have hone' := hone _ (List.getElem_mem hi)
        rw [hone'] at s3 s4
        have hx := faceId_rot_xor E (faceId_dart hs hfj).2
        rw [hfj] at hx
        obtain ⟨f', hf'⟩ := faceId_of_not_outer ((kmapCM (stageN ζ K) hs).rot E).2 (hnout _ s3)
        refine ⟨f', hf', hr.tail ?_⟩
        have hv : (stageN ζ K).vt ((kmapCM (stageN ζ K) hs).rot E).1 = (stageN ζ K).en l[i] := by
          rw [← hE', vt_rot_pow]; exact vt_xor1 _ _
        have hoff := hedge i hi _ hv s1 s2 s3
        have ha := sliceFaceSide_of_stage_dart hf'
        have hb := sliceFaceSide_of_stage_dart hx
        rw [xor1_div] at hb
        rcases Nat.even_or_odd' ((kmapCM (stageN ζ K) hs).rot E).1 with ⟨c, hc' | hc'⟩
        · have e1 : decide (((kmapCM (stageN ζ K) hs).rot E).1 % 2 = 1) = false := by
            rw [hc']; simp
          have e2 : decide ((((kmapCM (stageN ζ K) hs).rot E).1 ^^^ 1) % 2 = 1) = true := by
            rw [hc', xor1_even]; simp
          rw [e1] at ha
          rw [e2] at hb
          exact Or.inr ⟨_, hoff, ha, hb⟩
        · have e1 : decide (((kmapCM (stageN ζ K) hs).rot E).1 % 2 = 1) = true := by
            rw [hc']; simp
          have e2 : decide ((((kmapCM (stageN ζ K) hs).rot E).1 ^^^ 1) % 2 = 1) = false := by
            rw [hc', xor1_odd]; simp
          rw [e1] at ha
          rw [e2] at hb
          exact Or.inl ⟨_, hoff, hb, ha⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨fm, hfm, hr⟩ := claim m' (by omega)
    have hx := faceId_rot_xor _ (faceId_dart hs hfm).2
    rw [hfm] at hx
    have e : ((kmapCM (stageN ζ K) hs).rot (((kmapCM (stageN ζ K) hs).rot ^ m') ⟨l[i] ^^^ 1, hTlt⟩)).1 =
        l[(i + 1) % l.length]'(Nat.mod_lt _ hlen) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hm
    rw [e] at hx
    exact ⟨f0, fm, hf0, hx, hr⟩
  -- all the right faces are linked to the right face of `p 0`
  have hl0 : l[0] = 2 * p 0 := sliceWalk_zero_eq hpos hlen
  have hall : ∀ n, ∃ f0 fn, faceIdOfDart (stageN ζ K) (l[0] ^^^ 1) = some f0 ∧
      faceIdOfDart (stageN ζ K) ((l[n % l.length]'(Nat.mod_lt _ hlen)) ^^^ 1) = some fn ∧
      ReflTransGen (fun a b => FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
        FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) f0 fn := by
    intro n
    induction n with
    | zero =>
      obtain ⟨f0, hf0⟩ := faceId_of_not_outer (xor1_lt (W.lt _ (List.getElem_mem hlen)))
        (hnout _ (hone _ (List.getElem_mem hlen)))
      refine ⟨f0, f0, hf0, ?_, ReflTransGen.refl⟩
      rw [WalkCol.getElem_idx_congr (show 0 % l.length = 0 by simp) (Nat.mod_lt _ hlen)]
      exact hf0
    | succ n ih =>
      obtain ⟨f0, fn, h0, hn, hr⟩ := ih
      obtain ⟨f, f', h1, h2, hr'⟩ := hlink (n % l.length) (Nat.mod_lt _ hlen)
      have hff : f = fn := Option.some.inj (h1.symm.trans hn)
      subst hff
      refine ⟨f0, f', h0, ?_, hr.trans hr'⟩
      rw [WalkCol.getElem_idx_congr (show (n + 1) % l.length = (n % l.length + 1) % l.length from
        (Nat.mod_add_mod n l.length 1).symm) (Nat.mod_lt _ hlen)]
      exact h2
  have hallD : ∀ d ∈ l, ∃ f0 f, faceIdOfDart (stageN ζ K) (2 * p 0 + 1) = some f0 ∧
      faceIdOfDart (stageN ζ K) (d ^^^ 1) = some f ∧
      ReflTransGen (fun a b => FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
        FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) f0 f := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨f0, f, h0, h1, hr⟩ := hall i
    rw [hl0, xor1_even] at h0
    rw [WalkCol.getElem_idx_congr (Nat.mod_eq_of_lt hi) (Nat.mod_lt _ hlen)] at h1
    exact ⟨f0, f, h0, h1, hr⟩
  have monoP : ∀ a b, (FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
      FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) →
      (FaceAdjHalf ζ (Set.range p) a b ∨ FaceAdjHalf ζ (Set.range p) b a) := by
    rintro a b (⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · exact Or.inl ⟨e, fun h => he (Or.inl h), h1, h2⟩
    · exact Or.inr ⟨e, fun h => he (Or.inl h), h1, h2⟩
  have monoQ : ∀ a b, (FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
      FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) →
      (FaceAdjHalf ζ (Set.range q) a b ∨ FaceAdjHalf ζ (Set.range q) b a) := by
    rintro a b (⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · exact Or.inl ⟨e, fun h => he (Or.inr h), h1, h2⟩
    · exact Or.inr ⟨e, fun h => he (Or.inr h), h1, h2⟩
  have symmU : ∀ a b, (FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b ∨
      FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a) →
      (FaceAdjHalf ζ (Set.range p ∪ Set.range q) b a ∨
      FaceAdjHalf ζ (Set.range p ∪ Set.range q) a b) := fun a b h => h.symm
  -- a dart of the walk whose right face is on the left of `q`
  have hstar : ∃ d ∈ l, ∃ f, faceIdOfDart (stageN ζ K) (d ^^^ 1) = some f ∧
      f ∈ LeftFacesHalf ζ (Set.range q) := by
    rcases Nat.eq_zero_or_pos θ.2 with h0 | h0
    · have hm : 2 * p (θ.1 - 1) ∈ l := mem_sliceWalk.mpr (Or.inl ⟨θ.1 - 1, by omega, rfl⟩)
      obtain ⟨-, f, -, hf, -⟩ := hallD _ hm
      refine ⟨_, hm, f, hf, hLq0 h0 f ?_⟩
      rw [xor1_even] at hf; exact hf
    · have hm : 2 * q 0 + 1 ∈ l := mem_sliceWalk.mpr (Or.inr (Or.inl ⟨0, h0, rfl⟩))
      obtain ⟨-, f, -, hf, -⟩ := hallD _ hm
      refine ⟨_, hm, f, hf, ⟨q 0, ⟨0, rfl⟩, f, ?_, ReflTransGen.refl⟩⟩
      rw [xor1_odd] at hf
      exact sliceFaceSide_of_stage (σ := false) (by simpa using hf)
  obtain ⟨ds, hds, fs, hfs, ⟨e₂, he₂, f₂, hf₂, hr₂⟩⟩ := hstar
  obtain ⟨f0s, fs', h0s, hfs', hrs⟩ := hallD ds hds
  have hfs_eq : fs' = fs := Option.some.inj (hfs'.symm.trans hfs)
  subst hfs_eq
  intro d hd
  obtain ⟨f0, f, h0, hf, hr⟩ := hallD d hd
  have hf0_eq : f0s = f0 := Option.some.inj (h0s.symm.trans h0)
  subst hf0_eq
  refine ⟨f, hf, ⟨p 0, ⟨0, rfl⟩, f0s, sliceFaceSide_of_stage (σ := true) (by simpa using h0),
    rtg_mono_of monoP hr⟩, ⟨e₂, he₂, f₂, hf₂, ?_⟩⟩
  exact hr₂.trans (rtg_mono_of monoQ ((rtg_symm_of_symm symmU hrs).trans hr))

end BipolarBusemann.Internal.Section4

end
