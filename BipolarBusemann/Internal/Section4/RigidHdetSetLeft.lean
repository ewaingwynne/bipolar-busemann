module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetLeftAux

/-!
# `BallDet` set identifications, part 10: the left side at `τ_k`, `k ≤ 0` (packet BD-S, clause 2)

Setting of `CompareBase`: `ζ' = shiftSeq ξ n`, `ẑ = Zhat ζ'`, `ζ₀ = shiftSeq ξ 0`, `ι = hatEdgeId ξ n`, `n = τ_k`, `k ≤ 0`.

* `prime_mem_leftFaces`: every face of `M̂'_{n,∞}` (shifted) is a left face of `ι ∘ q`.
* `leftFaces_prime_or_hat`: every left face of `ι ∘ q` is a face of `M̂'` or the image of a left face of `q`
  in `M(ẑ)` (it uses `hW` and the Jordan fact `hJ` of `ι ∘ q`, to exclude the old block).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}
variable (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) {X : XDPKind} {q : ℕ → ℕ}
  (hq : IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) 0 q)

include hc hg hq in
/-- **The faces of `M̂'_{n,∞}` are left faces of `ι ∘ q`.** -/
theorem prime_mem_leftFaces {f : ℕ} (hf : PrimeFace ξ n f) :
    f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
  obtain ⟨J, hJ1, rfl, hJL⟩ := prime_face_id hf
  obtain ⟨e0, he0, f0, hf0, hr⟩ := hJL
  obtain ⟨k0, rfl, hk0⟩ := betaEdgesHalf_lam hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ he0
  obtain ⟨t0, x0, y0, hz0, hF0, -⟩ := faceSide_origin _ hf0
  have hf0' := hf0
  rw [hF0] at hf0'
  have hshift := faceSide_prime_to_half0 hf0'
  have key : ∀ b, ReflTransGen (fun x y => FaceAdjHalf (shiftSeq ξ (n : ℤ))
      (betaEdgesHalf (shiftSeq ξ (n : ℤ))) x y ∨ FaceAdjHalf (shiftSeq ξ (n : ℤ))
      (betaEdgesHalf (shiftSeq ξ (n : ℤ))) y x) f0 b →
      ∃ Jb, b = lamId (shiftSeq ξ (n : ℤ)) Jb ∧
        lamId (shiftSeq ξ 0) (n + Jb) ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) := by
    intro b hb
    induction hb with
    | refl =>
      refine ⟨t0 + 1, hF0, ?_⟩
      by_cases hP : lamId (shiftSeq ξ 0) (n + k0) ∈ hatEdgeId ξ n '' Set.range q
      · exact ⟨_, hP, _, hshift, ReflTransGen.refl⟩
      · obtain ⟨i', hi', hnone⟩ := beta_edge_hat hc he0
        have hι : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') = lamId (shiftSeq ξ 0) (n + k0) := by
          rw [hatEdgeId_lam, hi']
        have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i' ∉ Set.range q := fun h => hP ⟨_, h, hι⟩
        obtain ⟨hh, hhs, hhL⟩ := quad_ext_left_rightFace hg X hq ⟨i', rfl⟩ hên hnone
        have h1 := faceSide_hat_to_half0 hc hhs
        rw [hι] at h1
        exact leftFaces_cross hP true h1 (by simpa using hshift) (leftFaces_image hc hg hq hhL)
    | @tail b c hab hstep ih =>
      obtain ⟨Jb, rfl, hbL⟩ := ih
      have hbL' : lamId (shiftSeq ξ (n : ℤ)) Jb ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ))
          (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := ⟨_, he0, f0, hf0, hab⟩
      have hcL' : c ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) :=
        ⟨_, he0, f0, hf0, hab.tail hstep⟩
      -- the crossing edge
      have gen : ∀ (e x y : ℕ), e ∉ betaEdgesHalf (shiftSeq ξ (n : ℤ)) →
          faceSideHalf (shiftSeq ξ (n : ℤ)) e false = some x →
          faceSideHalf (shiftSeq ξ (n : ℤ)) e true = some y →
          (x ∈ LeftFacesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ)))) →
          ∃ k Jx Jy, e = lamId (shiftSeq ξ (n : ℤ)) k ∧ x = lamId (shiftSeq ξ (n : ℤ)) Jx ∧
            y = lamId (shiftSeq ξ (n : ℤ)) Jy ∧
            lamId (shiftSeq ξ 0) (n + k) ∉ hatEdgeId ξ n '' Set.range q ∧
            faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + k)) false =
              some (lamId (shiftSeq ξ 0) (n + Jx)) ∧
            faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + k)) true =
              some (lamId (shiftSeq ξ 0) (n + Jy)) := by
        intro e x y hn hx hy hxL
        obtain ⟨k, rfl⟩ := active_of_faceSides _ hx hy
        obtain ⟨tx, x1, y1, hzx, hFx, -⟩ := faceSide_origin _ hx
        obtain ⟨ty, x2, y2, hzy, hFy, -⟩ := faceSide_origin _ hy
        refine ⟨k, tx + 1, ty + 1, rfl, hFx, hFy, ?_, ?_, ?_⟩
        · rintro ⟨p, hp, hpe⟩
          obtain ⟨i'', rfl⟩ := hat_range_active hq p hp
          rw [hatEdgeId_lam] at hpe
          have hji : jdict (shiftSeq ξ (n : ℤ)) i'' = k := by
            have := KState.lamId_inj _ hpe
            omega
          rcases S1c_edge_cases hc hji hx with h | h
          · exact hn h
          · exact beta_lr_disjoint hc hxL h
        · rw [hFx] at hx; exact faceSide_prime_to_half0 hx
        · rw [hFy] at hy; exact faceSide_prime_to_half0 hy
      rcases hstep with ⟨e, hn, hx, hy⟩ | ⟨e, hn, hx, hy⟩
      · obtain ⟨k, Jx, Jy, rfl, hJx, hJy, hnP, h1, h2⟩ := gen e _ _ hn hx hy hbL'
        have hJx' : Jx = Jb := KState.lamId_inj _ hJx.symm
        subst hJx'
        exact ⟨Jy, hJy, leftFaces_cross hnP false h1 (by simpa using h2) hbL⟩
      · obtain ⟨k, Jx, Jy, rfl, hJx, hJy, hnP, h1, h2⟩ := gen e _ _ hn hx hy hcL'
        have hJy' : Jy = Jb := KState.lamId_inj _ hJy.symm
        subst hJy'
        exact ⟨Jx, hJx, leftFaces_cross hnP true h2 (by simpa using h1) hbL⟩
  obtain ⟨Jb, hb, hbL⟩ := key _ hr
  have := KState.lamId_inj _ hb
  rw [this]
  exact hbL

include hc in
/-- **The left face of an edge of `M̂_{n,∞}`, created at time `≥ n`.**  It is the image of the left face of the
corresponding edge of `M(ẑ)` (an `S_1` face), or the edge is on `β_n` and the face is a face of `M̂'`. -/
theorem left_face_hat_edge_dich {i F : ℕ}
    (h : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i)) false = some F)
    (hF : ¬ OldFace (shiftSeq ξ 0) n F) :
    (∃ g, faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) false = some g ∧
        F = hatEdgeId ξ n g) ∨
      (PrimeFace ξ n F ∧ lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i) ∈
        betaEdgesHalf (shiftSeq ξ (n : ℤ))) := by
  obtain ⟨J, hFJ, hs⟩ := faceSide_half0_to_prime_of_new h hF
  by_cases hF1 : F1 (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) J)
  · left
    obtain ⟨t, x, y, hT, hz, hFt⟩ := hF1
    obtain ⟨t', x', y', hz', hFt', hmem⟩ := faceSide_origin _ hs
    have htt : t = t' := by
      have := KState.lamId_inj _ (hFt.symm.trans hFt')
      omega
    subst htt
    rw [hz] at hz'
    obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
    obtain ⟨g, hg⟩ := faceSide_left_prime_to_hat hc.hL hc.hR hT hz (by simpa using hmem)
    refine ⟨g, hg, ?_⟩
    have h2 := faceSide_hat_to_half0 hc hg
    rw [hatEdgeId_lam] at h2
    rw [h] at h2
    exact Option.some.inj h2
  · right
    have hx := S1c_edge_cases hc (i := jdict (shiftSeq ξ (n : ℤ)) i) (i' := i) rfl hs
    rcases hx with hb | hR
    · exact ⟨⟨J, ⟨_, hb, _, hs, ReflTransGen.refl⟩, hFJ⟩, hb⟩
    · exact absurd (rightFaces_sub hc.hL hc.hR hR) hF1

/-- A non-old face on the right of an edge `e = λ_{m'}` forces `n ≤ m'`. -/
theorem new_right_face_edge {ζ : ℕ → Step} {n m' F : ℕ}
    (h : faceSideHalf ζ (lamId ζ m') true = some F) (hF : ¬ OldFace ζ n F) : n ≤ m' := by
  obtain ⟨t, x, y, hz, hFt, hmem⟩ := faceSide_origin ζ h
  simp only [ite_true] at hmem
  have ht : n ≤ t := by
    by_contra hlt
    exact hF ⟨t, not_le.mp hlt, x, y, hz, hFt⟩
  by_contra hlt
  have h1 := (newFace_cr hz hmem).2
  have h2 := KState.lamId_lt ζ m'
  have h3 := stageN_E_mono ζ (show m' ≤ t by omega)
  have h4 := stageN_E_mono ζ (show m' ≤ n by omega)
  omega

include hc hg hq in
/-- **Every left face of `ι ∘ q` at a west time is a face of `M̂'` or the image of a left face of `q`.** -/
theorem leftFaces_prime_or_hat
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False)
    {f : ℕ} (hf : f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)) :
    PrimeFace ξ n f ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      f = hatEdgeId ξ n fh := by
  have hold : ∀ g, g ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      ¬ OldFace (shiftSeq ξ 0) n g := fun g hgL ho => hJ g (oldFace_mem_rightFaces hc hg hq hW ho) hgL
  -- the crossing step
  have cross : ∀ (e : ℕ) (s : Bool) (b' c' : ℕ), e ∉ hatEdgeId ξ n '' Set.range q →
      faceSideHalf (shiftSeq ξ 0) e s = some b' → faceSideHalf (shiftSeq ξ 0) e (!s) = some c' →
      b' ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      c' ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      (PrimeFace ξ n b' ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
        b' = hatEdgeId ξ n fh) →
      (PrimeFace ξ n c' ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
        c' = hatEdgeId ξ n fh) := by
    intro e s b' c' hn hb hc' hbL hcL hC
    rcases hC with hPrime | ⟨bh, hbh, rfl⟩
    · -- `b'` is a face of `M̂'`
      obtain ⟨Jb, -, hbeq, hJbL⟩ := prime_face_id hPrime
      have hco := hold c' hcL
      have hbo := hold b' hbL
      -- the edge `e` is an active edge `λ_{n+j}`
      have hact : ∃ m', e = lamId (shiftSeq ξ 0) m' := by
        cases s
        · exact active_of_faceSides _ hb (by simpa using hc')
        · exact active_of_faceSides _ (by simpa using hc') hb
      obtain ⟨m', rfl⟩ := hact
      have hnm : n ≤ m' := by
        cases s
        · exact new_right_face_edge (by simpa using hc') hco
        · exact new_right_face_edge hb hbo
      obtain ⟨j, rfl⟩ : ∃ j, m' = n + j := ⟨m' - n, by omega⟩
      obtain ⟨J1, hJ1, hs1⟩ := faceSide_half0_to_prime_of_new hb hbo
      obtain ⟨J2, hJ2, hs2⟩ := faceSide_half0_to_prime_of_new hc' hco
      have hJJ : J1 = Jb := by
        have := KState.lamId_inj _ (hJ1.symm.trans hbeq)
        omega
      subst hJJ
      by_cases hβ : lamId (shiftSeq ξ (n : ℤ)) j ∈ betaEdgesHalf (shiftSeq ξ (n : ℤ))
      · cases s
        · -- `b'` on the left of a `β_n` edge, `c'` on its right
          obtain ⟨i', hi', hnone⟩ := beta_edge_hat hc hβ
          have hι : hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i') =
              lamId (shiftSeq ξ 0) (n + j) := by rw [hatEdgeId_lam, hi']
          have hên : lamId (Zhat (shiftSeq ξ (n : ℤ))) i' ∉ Set.range q := fun h => hn ⟨_, h, hι⟩
          obtain ⟨hh, hhs, hhL⟩ := quad_ext_left_rightFace hg X hq ⟨i', rfl⟩ hên hnone
          have h1 := faceSide_hat_to_half0 hc hhs
          rw [hι] at h1
          right
          refine ⟨hh, hhL, ?_⟩
          have hc1 : faceSideHalf (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) (n + j)) true = some c' := by
            simpa using hc'
          exact Option.some.inj (hc1.symm.trans h1)
        · exfalso
          have hR : lamId (shiftSeq ξ (n : ℤ)) J1 ∈ RightFacesHalf (shiftSeq ξ (n : ℤ))
              (betaEdgesHalf (shiftSeq ξ (n : ℤ))) := ⟨_, hβ, _, hs1, ReflTransGen.refl⟩
          exact beta_lr_disjoint hc hJbL hR
      · left
        refine ⟨J2, ?_, hJ2⟩
        cases s
        · exact leftFaces_cross hβ false hs1 (by simpa using hs2) hJbL
        · exact leftFaces_cross hβ true hs1 (by simpa using hs2) hJbL
    · -- `b' = ι bh`
      obtain ⟨e0', s0, hs0⟩ := leftFaces_side hbh
      obtain ⟨eh, heha, rfl, hehs⟩ := bdLeak_face_image hc hg hs0 hb
      have hên : eh ∉ Set.range q := fun h => hn ⟨eh, h, rfl⟩
      obtain ⟨i, rfl⟩ := heha
      cases hs' : faceSideHalf (Zhat (shiftSeq ξ (n : ℤ))) (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) (!s) with
      | some gh =>
        have h1 := faceSide_hat_to_half0 hc hs'
        right
        refine ⟨gh, leftFaces_cross hên s hehs hs' hbh, ?_⟩
        exact Option.some.inj (hc'.symm.trans h1)
      | none =>
        cases s with
        | false =>
          exfalso
          obtain ⟨g, hg'⟩ := quad_leftFace_not_right_boundary hg X hq hên hbh hehs
          simp only [Bool.not_false] at hs'
          rw [hs'] at hg'
          exact absurd hg' (by simp)
        | true =>
          rw [hatEdgeId_lam] at hc'
          have hc'' : faceSideHalf (shiftSeq ξ 0)
              (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) i)) false = some c' := by simpa using hc'
          rcases left_face_hat_edge_dich hc hc'' (hold c' hcL) with ⟨g, hg', -⟩ | ⟨hP, -⟩
          · simp only [Bool.not_true] at hs'
            rw [hs'] at hg'
            exact absurd hg' (by simp)
          · exact Or.inl hP
  obtain ⟨e0, ⟨p, hp, rfl⟩, f0, hf0, hr⟩ := hf
  obtain ⟨i, rfl⟩ := hat_range_active hq p hp
  have hf0L : f0 ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
    ⟨_, ⟨_, hp, rfl⟩, f0, hf0, ReflTransGen.refl⟩
  have hseed : PrimeFace ξ n f0 ∨ ∃ fh ∈ LeftFacesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q),
      f0 = hatEdgeId ξ n fh := by
    have hf0' := hf0
    rw [hatEdgeId_lam] at hf0'
    rcases left_face_hat_edge_dich hc hf0' (hold f0 hf0L) with ⟨g, hg', rfl⟩ | ⟨hP, -⟩
    · exact Or.inr ⟨g, ⟨_, hp, g, hg', ReflTransGen.refl⟩, rfl⟩
    · exact Or.inl hP
  induction hr with
  | refl => exact hseed
  | @tail b c hab hstep ih =>
    have hbL : b ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
      ⟨_, ⟨_, hp, rfl⟩, f0, hf0, hab⟩
    have hcL : c ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) :=
      ⟨_, ⟨_, hp, rfl⟩, f0, hf0, hab.tail hstep⟩
    rcases hstep with ⟨e, hn, h1, h2⟩ | ⟨e, hn, h1, h2⟩
    · exact cross e false b c hn h1 (by simpa using h2) hbL hcL ih
    · exact cross e true b c hn h2 (by simpa using h1) hbL hcL ih

/-- The edge ids of `M_{0,∞}` bordering a face of `M̂'_{n,∞}` (an edge of `M̂'` other than the lower-left stubs
of `M_{n,∞}` which are ids of `M_{0,n}`). -/
def PrimeEdges (ξ : ℤ → Step) (n : ℕ) : Set ℕ :=
  {e | ∃ f, PrimeFace ξ n f ∧ ∃ s, faceSideHalf (shiftSeq ξ 0) e s = some f}

include hc hg hq in
/-- **(S2), conditional on the west-time structure `hW` and the Jordan fact `hJ`.**  The closed left side of `ι ∘ q`
in `M_{0,∞}` at a west time `n = τ_k`, `k ≤ 0`, is the set of edges bordering a face of `M̂'_{n,∞}` together with
the image of the closed left side of `q` in `M(ẑ)`. -/
theorem sideEdges_left_prime_hat_of
    (hW : (stageN (shiftSeq ξ 0) n).UL = [lamId (shiftSeq ξ 0) n])
    (hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) → False) :
    SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
      PrimeEdges ξ n ∪ hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true := by
  ext e
  rw [mem_sideEdgesHalf_true]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨f, hf, hs⟩)
    · exact Or.inr ⟨p, mem_sideEdgesHalf_true.2 (Or.inl hp), rfl⟩
    · rcases leftFaces_prime_or_hat hc hg hq hW hJ hf with hP | ⟨fh, hfh, rfl⟩
      · left
        rcases hs with hs | hs
        · exact ⟨f, hP, false, hs⟩
        · exact ⟨f, hP, true, hs⟩
      · right
        obtain ⟨e0, s0, hs0⟩ := leftFaces_side hfh
        rcases hs with hs | hs
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, Or.inl hes⟩), rfl⟩
        · obtain ⟨eh, -, rfl, hes⟩ := bdLeak_face_image hc hg hs0 hs
          exact ⟨eh, mem_sideEdgesHalf_true.2 (Or.inr ⟨fh, hfh, Or.inr hes⟩), rfl⟩
  · rintro (⟨f, hP, s, hs⟩ | ⟨eh, heh, rfl⟩)
    · right
      refine ⟨f, prime_mem_leftFaces hc hg hq hP, ?_⟩
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rcases mem_sideEdgesHalf_true.1 heh with hp | ⟨f, hf, hs⟩
      · exact Or.inl ⟨eh, hp, rfl⟩
      · refine Or.inr ⟨hatEdgeId ξ n f, leftFaces_image hc hg hq hf, ?_⟩
        rcases hs with hs | hs
        · exact Or.inl (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)
        · exact Or.inr (faceSide_hat_half0_of_active hc (bdLeak_quad_active hg hs) hs)

end BipolarBusemann.Internal.Section4

end
