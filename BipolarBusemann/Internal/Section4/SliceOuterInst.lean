module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterWalk

/-!
# Slice structure (packet SS), round 3: the boundary walk of the slice in a late stage

`sliceWalk p q θ B`: the closed walk `p[0, θ^-)` forwards, `q[0, θ)` backwards, then the lower boundary arc `B`
from `x_k` to `x_{k-1}`.  `slice_walkCol`: with the colouring of a frame (`SliceFrame`) it is a `WalkCol`
(closed walk, injective ends, flip weight carried by the walk), so the junction lemmas of `SliceOuterWalk` apply.
`sliceWalk_zero`: the colouring vanishes on the walk (the outer face of the slice is on its left).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- The boundary walk of the slice. -/
def sliceWalk (p q : ℕ → ℕ) (θ : ℕ × ℕ) (B : List ℕ) : List ℕ :=
  (List.range θ.1).map (fun t => 2 * p t) ++ ((List.range θ.2).map q).reverse.map (fun e => 2 * e + 1) ++ B

open Classical in
/-- The flip weight of the closed curve `p[0, θ^-) ∪ q[0, θ) ∪ B`. -/
def sliceCW (p q : ℕ → ℕ) (θ : ℕ × ℕ) (B : List ℕ) (E : ℕ) : ZMod 2 :=
  (if (∃ t < θ.1, p t = E / 2) ∨ (∃ t < θ.2, q t = E / 2) then 1 else 0) +
    (if E ∈ B then 1 else 0) + (if E ^^^ 1 ∈ B then 1 else 0)

theorem mem_sliceWalk {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ} {d : ℕ} :
    d ∈ sliceWalk p q θ B ↔ (∃ t < θ.1, d = 2 * p t) ∨ (∃ t < θ.2, d = 2 * q t + 1) ∨ d ∈ B := by
  simp only [sliceWalk, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse]
  constructor
  · rintro ((⟨t, ht, rfl⟩ | ⟨e, ⟨t, ht, rfl⟩, rfl⟩) | h)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨q t, ⟨t, ht, rfl⟩, rfl⟩)
    · exact Or.inr h

theorem ind_append_zmod2 {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup) (E : ℕ) :
    ((if E ∈ l₁ ++ l₂ then 1 else 0 : ZMod 2)) = (if E ∈ l₁ then 1 else 0) + (if E ∈ l₂ then 1 else 0) := by
  have hdis := (List.nodup_append.mp h).2.2
  by_cases h1 : E ∈ l₁
  · have h2 : E ∉ l₂ := fun hh => hdis E h1 E hh rfl
    rw [ite_eq_left (List.mem_append_left _ h1), ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : E ∈ l₂
    · rw [ite_eq_left (List.mem_append_right _ h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (fun hh => (List.mem_append.mp hh).elim h1 h2), ite_eq_right h1, ite_eq_right h2,
        add_zero]

theorem sliceCW_xor (p q : ℕ → ℕ) (θ : ℕ × ℕ) (B : List ℕ) (E : ℕ) :
    sliceCW p q θ B (E ^^^ 1) = sliceCW p q θ B E := by
  unfold sliceCW
  rw [xor1_div, xor1_xor1]
  ring

theorem odd_mem_iff_xor (g : ℕ → ℕ) (n E : ℕ) :
    E ∈ ((List.range n).map g).reverse.map (fun e => 2 * e + 1) ↔
      E ^^^ 1 ∈ (List.range n).map (fun t => 2 * g t) := by
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨e, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by rw [xor1_odd]⟩
  · rintro ⟨t, ht, he⟩
    refine ⟨g t, ⟨t, ht, rfl⟩, ?_⟩
    have := congrArg (· ^^^ 1) he
    simp only [xor1_xor1, xor1_even] at this
    exact this

open Classical in
/-- **The boundary walk of the slice with the colouring of a frame is a `WalkCol`.** -/
theorem slice_walkCol {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 → edgeEnd ζ (p s) false ≠ edgeEnd ζ (q t) false)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc) :
    WalkCol (stageN ζ K) (good_stageN ζ K) hc (sliceCW p q θ B) (sliceWalk p q θ B) := by
  have hs := good_stageN ζ K
  have h2' : (2 : ZMod 2) = 0 := by decide
  -- the vertices
  have hvpex : ∀ i, ∃ u, edgeEnd ζ (p i) false = some u := fun i => by
    obtain ⟨u, -, hu, -, -⟩ := hp.2.2 i i le_rfl; exact ⟨u, hu⟩
  have hvqex : ∀ i, ∃ u, edgeEnd ζ (q i) false = some u := fun i => by
    obtain ⟨u, -, hu, -, -⟩ := hq.2.2 i i le_rfl; exact ⟨u, hu⟩
  choose vp hvp using hvpex
  choose vq hvq using hvqex
  have injp : ∀ i j, vp i = vp j → i = j := fun i j h =>
    isInfGeodesic_tail_injective hp (by rw [hvp i, hvp j, h])
  have injq : ∀ i j, vq i = vq j → i = j := fun i j h =>
    isInfGeodesic_tail_injective hq (by rw [hvq i, hvq j, h])
  have vp0 : vp 0 = x := Option.some.inj ((hvp 0).symm.trans hp.1)
  have vq0 : vq 0 = x' := Option.some.inj ((hvq 0).symm.trans hq.1)
  have hvv : vp θ.1 = vq θ.2 := by
    have e := hθ 0
    simp only [Nat.zero_add] at e
    have := hvp θ.1
    rw [e, hvq] at this
    exact (Option.some.inj this).symm
  have tailp : ∀ i ≤ θ.1, ((stageN ζ K).edge (p i)).tail = vp i := fun i hi =>
    Option.some.inj ((edgeEnd_tail_eq ζ (hpK i hi)).symm.trans (hvp i))
  have headp : ∀ i ≤ θ.1, ((stageN ζ K).edge (p i)).head = vp (i + 1) := fun i hi =>
    Option.some.inj ((edgeEnd_head_eq ζ (hpK i hi)).symm.trans (((hp.2.1 i).2).trans (hvp (i + 1))))
  have tailq : ∀ i ≤ θ.2, ((stageN ζ K).edge (q i)).tail = vq i := fun i hi =>
    Option.some.inj ((edgeEnd_tail_eq ζ (hqK i hi)).symm.trans (hvq i))
  have headq : ∀ i ≤ θ.2, ((stageN ζ K).edge (q i)).head = vq (i + 1) := fun i hi =>
    Option.some.inj ((edgeEnd_head_eq ζ (hqK i hi)).symm.trans (((hq.2.1 i).2).trans (hvq (i + 1))))
  have cross : ∀ a ≤ θ.1, ∀ b ≤ θ.2, vp a = vq b → a = θ.1 ∧ b = θ.2 := by
    intro a ha b hb hab
    by_cases ha' : a < θ.1
    · exfalso
      by_cases hb' : b < θ.2
      · exact hV1 a b ha' hb' (by rw [hvp, hvq, hab])
      · have : b = θ.2 := by omega
        rw [this, ← hvv] at hab
        have := injp _ _ hab; omega
    · have hae : a = θ.1 := by omega
      rw [hae, hvv] at hab
      exact ⟨hae, (injq _ _ hab).symm⟩
  have hasOutp : ∀ i, HasOut ζ (vp i) := fun i => by
    obtain ⟨k', hk'⟩ := (hp.2.1 i).1
    have := edgeEnd_lamId ζ k' false
    rw [hk', hvp i] at this
    exact ⟨k', (Option.some.inj this).symm⟩
  have hasOutq : ∀ i, HasOut ζ (vq i) := fun i => by
    obtain ⟨k', hk'⟩ := (hq.2.1 i).1
    have := edgeEnd_lamId ζ k' false
    rw [hk', hvq i] at this
    exact ⟨k', (Option.some.inj this).symm⟩
  have enBc : ∀ b ∈ B, (stageN ζ K).en b = x ∨ ¬ HasOut ζ ((stageN ζ K).en b) := by
    intro b hb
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
  -- the three pieces of the walk
  have hPlt : ∀ t < θ.1, 2 * p t < 2 * (stageN ζ K).E.length := fun t ht => by
    have := hpK t (by omega); omega
  have hQlt : ∀ t < θ.2, 2 * q t + 1 < 2 * (stageN ζ K).E.length := fun t ht => by
    have := hqK t (by omega); omega
  have hBlt : ∀ d ∈ B, d < 2 * (stageN ζ K).E.length := fun d hd =>
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (F.sub d hd)
  have hBP : ∀ t < θ.1, 2 * p t ∉ B := by
    intro t ht hmem
    rcases F.vtB _ hmem with h | h
    · rw [vt_fwd, tailp t (by omega), ← vq0] at h
      have := (cross t (by omega) 0 (Nat.zero_le _) h).1; omega
    · rw [vt_fwd, tailp t (by omega)] at h
      exact h (hasOutp t)
  have hBQ : ∀ t < θ.2, 2 * q t + 1 ∉ B := by
    intro t ht hmem
    rcases F.vtB _ hmem with h | h
    · rw [vt_bwd, headq t (by omega), ← vq0] at h
      have := injq _ _ h; omega
    · rw [vt_bwd, headq t (by omega)] at h
      exact h (hasOutq _)
  have hBnd : B.Nodup := F.nodupB
  have hPnd : ((List.range θ.1).map (fun t => 2 * p t)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    have := isInfGeodesic_injective hp (show p i = p j by omega); exact this
  have hQnd : (((List.range θ.2).map q).reverse.map (fun e => 2 * e + 1)).Nodup := by
    refine List.Nodup.map (fun a b hab => by simpa using hab) ?_
    rw [List.nodup_reverse]
    exact List.Nodup.map_on (fun i _ j _ hij => isInfGeodesic_injective hq hij) List.nodup_range
  have hnd : (sliceWalk p q θ B).Nodup := by
    unfold sliceWalk
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hPnd, hQnd, ?_⟩, hBnd, ?_⟩
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_range, List.mem_reverse] at ha hb
      obtain ⟨t, -, rfl⟩ := ha
      obtain ⟨e, -, rfl⟩ := hb
      omega
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp ha with h | h
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact hBP t ht hb
      · simp only [List.mem_map, List.mem_range, List.mem_reverse] at h
        obtain ⟨e, ⟨t, ht, rfl⟩, rfl⟩ := h
        exact hBQ t ht hb
  -- the ends of the darts of the walk
  have ends : ∀ d ∈ sliceWalk p q θ B,
      (∃ t < θ.1, d = 2 * p t ∧ (stageN ζ K).en d = vp (t + 1)) ∨
      (∃ t < θ.2, d = 2 * q t + 1 ∧ (stageN ζ K).en d = vq t) ∨ d ∈ B := by
    intro d hd
    rcases mem_sliceWalk.mp hd with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h
    · exact Or.inl ⟨t, ht, rfl, by rw [en_fwd, headp t (by omega)]⟩
    · exact Or.inr (Or.inl ⟨t, ht, rfl, by rw [en_bwd, tailq t (by omega)]⟩)
    · exact Or.inr (Or.inr h)
  refine ⟨fun D => ?_, fun d hd => ?_, fun E hE => ?_, fun d hd => ?_, hnd, ⟨x, ?_⟩, ?_⟩
  · have hrot : ((kmapCM (stageN ζ K) hs).rot D).1 = ((phiOf hs)⁻¹ D).1 ^^^ 1 := rfl
    have h1 := F.flip ((phiOf hs)⁻¹ D).1 ((phiOf hs)⁻¹ D).2
    have h2 := F.face ((phiOf hs)⁻¹ D) D ⟨1, by simp⟩
    rw [hrot, sliceCW_xor]
    unfold sliceCW
    linear_combination h1 - h2 - (hc D.1) * h2'
  · have h1 := F.flip d hd
    unfold sliceCW
    linear_combination h1 - (hc d) * h2'
  · have e1 : ∀ E : ℕ, ((if E ∈ sliceWalk p q θ B then 1 else 0 : ZMod 2)) =
        (if E ∈ (List.range θ.1).map (fun t => 2 * p t) then 1 else 0) +
          (if E ^^^ 1 ∈ (List.range θ.2).map (fun t => 2 * q t) then 1 else 0) +
          (if E ∈ B then 1 else 0) := by
      intro E
      unfold sliceWalk at hnd ⊢
      rw [ind_append_zmod2 hnd, ind_append_zmod2 (List.nodup_append.mp hnd).1,
        if_congr (odd_mem_iff_xor q θ.2 E) rfl rfl]
    have e5 := pathCst_eq p θ.1 E
    have e6 := pathCst_eq q θ.2 E
    have e7 : ((if (∃ t < θ.1, p t = E / 2) ∨ (∃ t < θ.2, q t = E / 2) then 1 else 0 : ZMod 2)) =
        (if E / 2 ∈ (Finset.range θ.1).image p then 1 else 0) +
          (if E / 2 ∈ (Finset.range θ.2).image q then 1 else 0) := by
      have hA : E / 2 ∈ (Finset.range θ.1).image p ↔ ∃ t < θ.1, p t = E / 2 := by simp
      have hB : E / 2 ∈ (Finset.range θ.2).image q ↔ ∃ t < θ.2, q t = E / 2 := by simp
      rw [if_congr hA rfl rfl, if_congr hB rfl rfl]
      by_cases h1 : ∃ t < θ.1, p t = E / 2
      · have h2 : ¬ ∃ t < θ.2, q t = E / 2 := by
          rintro ⟨t', -, ht'⟩
          obtain ⟨t, ht, hpt⟩ := h1
          exact hd1 t t' ht (hpt.trans ht'.symm)
        rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
      · by_cases h2 : ∃ t < θ.2, q t = E / 2
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right (fun hh => hh.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]
    unfold sliceCW
    rw [e1 E, e1 (E ^^^ 1), xor1_xor1, e7, e5, e6]
    ring
  · rcases mem_sliceWalk.mp hd with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h
    · exact hPlt t ht
    · exact hQlt t ht
    · exact hBlt d h
  · -- the closed walk
    have hwP := fw_path_walk (s := stageN ζ K) p vp θ.1 (fun i hi => ⟨tailp i (by omega), headp i (by omega)⟩)
    have hwQ0 := fw_path_walk (s := stageN ζ K) q vq θ.2 (fun i hi => ⟨tailq i (by omega), headq i (by omega)⟩)
    have hwQ : Walk (stageN ζ K) (vq θ.2) (((List.range θ.2).map q).reverse.map (fun e => 2 * e + 1)) (vq 0) := by
      apply Walk.fwd_to_bwd
      show Walk (stageN ζ K) (vq 0) (((List.range θ.2).map q).map (2 * ·)) (vq θ.2)
      rw [List.map_map]; exact hwQ0
    rw [vp0, hvv] at hwP
    rw [vq0] at hwQ
    unfold sliceWalk
    exact (hwP.append hwQ).append F.walk
  · intro d hd d' hd' hen
    have key : ∀ d d', d ∈ sliceWalk p q θ B → d' ∈ sliceWalk p q θ B →
        ((∃ t < θ.1, d = 2 * p t ∧ (stageN ζ K).en d = vp (t + 1)) ∨
          (∃ t < θ.2, d = 2 * q t + 1 ∧ (stageN ζ K).en d = vq t)) → d' ∈ B →
        (stageN ζ K).en d = (stageN ζ K).en d' → False := by
      rintro d d' - - (⟨t, ht, rfl, he⟩ | ⟨t, ht, rfl, he⟩) hB hen
      · rcases enBc d' hB with h | h
        · rw [← hen, he, ← vp0] at h
          have := injp _ _ h; omega
        · rw [← hen, he] at h; exact h (hasOutp _)
      · rcases enBc d' hB with h | h
        · rw [← hen, he, ← vp0] at h
          have := (cross 0 (Nat.zero_le _) t (by omega) h.symm).1; omega
        · rw [← hen, he] at h; exact h (hasOutq _)
    rcases ends d hd with ⟨t, ht, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | hB
    · rcases ends d' hd' with ⟨t', ht', rfl, he'⟩ | ⟨t', ht', rfl, he'⟩ | hB'
      · rw [he, he'] at hen
        have := injp _ _ hen
        rw [show t = t' by omega]
      · rw [he, he'] at hen
        have := (cross (t + 1) (by omega) t' (by omega) hen).2; omega
      · exact (key _ _ hd hd' (Or.inl ⟨t, ht, rfl, he⟩) hB' hen).elim
    · rcases ends d' hd' with ⟨t', ht', rfl, he'⟩ | ⟨t', ht', rfl, he'⟩ | hB'
      · rw [he, he'] at hen
        have := (cross (t' + 1) (by omega) t (by omega) hen.symm).2; omega
      · rw [he, he'] at hen
        have := injq _ _ hen
        rw [this]
      · exact (key _ _ hd hd' (Or.inr ⟨t, ht, rfl, he⟩) hB' hen).elim
    · rcases ends d' hd' with h | h | hB'
      · exact (key _ _ hd' hd (Or.inl h) hB hen.symm).elim
      · exact (key _ _ hd' hd (Or.inr h) hB hen.symm).elim
      · exact F.enB d hB d' hB' hen

open Classical in
/-- **The colouring of a frame vanishes on the boundary walk.** -/
theorem sliceWalk_zero {X : XDPKind} {ζ : ℕ → Step} {x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q)
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 → edgeEnd ζ (p s) false ≠ edgeEnd ζ (q t) false)
    (hpK : ∀ i ≤ θ.1, p i < (stageN ζ K).E.length) (hqK : ∀ i ≤ θ.2, q i < (stageN ζ K).E.length)
    (F : SliceFrame ζ p q θ x x' K B hc) : ∀ d ∈ sliceWalk p q θ B, hc d = 0 := by
  have W := slice_walkCol hp hq hθ hpos hd1 hV1 hpK hqK F
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B F.ne
  have hbW : b ∈ sliceWalk p q θ B := mem_sliceWalk.mpr (Or.inr (Or.inr hb))
  obtain ⟨i₀, hi₀, hib⟩ := List.mem_iff_getElem.mp hbW
  intro d hd
  rw [W.const hi₀ d hd, hib]
  exact F.outer0 b (F.sub b hb)

end BipolarBusemann.Internal.Section4

end
