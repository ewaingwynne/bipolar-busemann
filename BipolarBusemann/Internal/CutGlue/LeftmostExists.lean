module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.LeftmostLocal
public import BipolarBusemann.Internal.CutGlue.LeftmostGeodesic

/-!
# Existence and uniqueness of the leftmost XDP geodesic (packet CG6, part 5)

The leftmost geodesic is the lexicographic minimum of the geodesics for the key
`keyAux`, which records at every dart its scan position (`scanIdx`) at the vertex, with respect to
the reference dart given by the previous dart (`nextRef`).  The local colour lemma `local_colour`
turns "the key is minimal" into "every geodesic stays weakly to the right".
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The scan positions of the darts of a path, each with respect to the reverse of the previous dart
(the first one with respect to `ref`). -/
def keyAux (M : DirectedMapWithMissing (Fin N)) : Fin N → List (Fin N) → List ℕ
  | _, [] => []
  | ref, q :: Q => scanIdx M.toCombinatorialMap.rot⁻¹ ref q :: keyAux M (M.edgeInv q) Q

/-- The reference dart after the path `A`. -/
def nextRef (M : DirectedMapWithMissing (Fin N)) : Fin N → List (Fin N) → Fin N
  | r, [] => r
  | r, a :: A => nextRef M (M.edgeInv a) A

theorem keyAux_append (ref : Fin N) (A B : List (Fin N)) :
    keyAux M ref (A ++ B) = keyAux M ref A ++ keyAux M (nextRef M ref A) B := by
  induction A generalizing ref with
  | nil => rfl
  | cons a A ih => simp [keyAux, nextRef, ih]

theorem nextRef_concat (r : Fin N) (A : List (Fin N)) (l : Fin N) :
    nextRef M r (A ++ [l]) = M.edgeInv l := by
  induction A generalizing r with
  | nil => rfl
  | cons a A ih => simp [nextRef, ih]

namespace CutSetup

variable {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
  (h : CutSetup M P side s t)

include h

theorem isRef_nextRef {a₀ : Fin N} {A B : List (Fin N)} {p : Fin N} (hP : P = A ++ p :: B) :
    IsRef M P s a₀ (nextRef M a₀ A) p := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A'', l, rfl⟩
  · left
    refine ⟨?_, rfl⟩
    exact h.path.2.1 p (by rw [hP]; simp)
  · simp only [List.concat_eq_append] at hP
    right
    refine ⟨l, by rw [hP]; simp, ?_, by rw [List.concat_eq_append, nextRef_concat]⟩
    have hc := h.path.1.2
    rw [hP, List.append_assoc] at hc
    have hc' := (List.isChain_append.mp hc).2.1
    simp only [List.singleton_append] at hc'
    rw [List.isChain_cons_cons] at hc'
    exact (head_eq_tail_iff M l p).mp hc'.1

theorem isRef_tail {a₀ : Fin N} (ha₀ : SrcRef M s a₀) {p ref : Fin N}
    (hr : IsRef M P s a₀ ref p) : dartTailVertex M ref = dartTailVertex M p := by
  rcases hr with ⟨h1, rfl⟩ | ⟨p', -, h1, rfl⟩
  · exact ha₀.1.trans h1.symm
  · exact h1

theorem ref_sameCycle {a₀ : Fin N} (ha₀ : SrcRef M s a₀) {p ref : Fin N}
    (hr : IsRef M P s a₀ ref p) {y : Fin N} (hy : dartTailVertex M y = dartTailVertex M p) :
    M.toCombinatorialMap.rot⁻¹.SameCycle ref y := by
  rw [Equiv.Perm.sameCycle_inv]
  exact (FaceShape.vtx_eq_iff M _ _).mp ((h.isRef_tail ha₀ hr).trans hy.symm)

/-- A vertex of the path other than the sink is the tail of a dart of the path. -/
theorem onPath_tail {v : MapVertex M} (hv : CutSetup.OnPath M P v) (hvt : v ≠ t) :
    ∃ A p B, P = A ++ p :: B ∧ dartTailVertex M p = v := by
  obtain ⟨p, hp, hpv⟩ := hv
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  rcases hpv with e | e
  · exact ⟨A, p, B, hAB, e⟩
  · rcases B with _ | ⟨b, B'⟩
    · exfalso
      apply hvt
      rw [← e]
      exact h.path.2.2.1 p (by rw [hAB]; simp)
    · refine ⟨A ++ [p], b, B', by simp [hAB], ?_⟩
      have hc := h.path.1.2
      rw [hAB] at hc
      have hc' := (List.isChain_append.mp hc).2.1
      rw [List.isChain_cons_cons] at hc'
      rw [← e]
      exact ((head_eq_tail_iff M p b).mp hc'.1).symm

end CutSetup

theorem exists_divergence {α : Type*} {l l' : List α} (hlen : l.length = l'.length) (hne : l ≠ l') :
    ∃ A a a' B B', l = A ++ a :: B ∧ l' = A ++ a' :: B' ∧ a ≠ a' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x l ih =>
    cases l' with
    | nil => simp at hlen
    | cons y l' =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨A, a, a', B, B', h1, h2, h3⟩ :=
          ih (by simpa using hlen) (fun e => hne (by rw [e]))
        exact ⟨x :: A, a, a', B, B', by simp [h1], by simp [h2], h3⟩
      · exact ⟨[], x, y, l, l', rfl, rfl, hxy⟩

/-- The key of a geodesic is minimal among the geodesics. -/
theorem leftmost_of_minimal (hB : IsBipolar M) {X : XDPKind} {s t : MapVertex M}
    (hs : IsSourceV M s) (ht : IsSinkV M t) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    {P : List (Fin N)} (hP : IsXDPGeodesic M X P)
    (hmin : ∀ Q, IsXDPGeodesic M X Q → keyAux M a₀ P ≤ keyAux M a₀ Q) :
    IsLeftmostGeodesic M X P := by
  refine ⟨hP, fun Q hQ => ?_⟩
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB (geod_isSSPath hB hs ht hP)
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  have hss : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
  have htt : t' = t := (ht₀ t' hC.snk).trans (ht₀ t ht).symm
  subst hss htt
  have hQd := (isXDPGeodesic_iff_dart hB hC.src hC.snk).mp hQ
  have hm := hC.noMissing
  have case1 : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B →
      (∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q) →
      q ∈ P ∨ side q = false := by
    intro A q B hQe ⟨A_P, p, B_P, hPe, hpq⟩
    by_cases hqp : q = p
    · left; rw [hqp, hPe]; simp
    right
    by_contra hne
    have htrue : side q = true := by simpa using hne
    have hgP : IsXDPGeodesic M X (A_P ++ p :: B_P) := hPe ▸ hP
    have hgQ : IsXDPGeodesic M X (A ++ q :: B) := hQe ▸ hQ
    have hsp := geod_splice hB hC.src hC.snk hgP hgQ hpq
    have hr := hC.isRef_nextRef (a₀ := a₀) hPe
    have hqt : M.tail q := (hQd.1.1.1 q (by rw [hQe]; simp)).2
    have lc := (hC.local_colour ha₀ (by rw [hPe]; simp) hr hqt hpq.symm hqp).mp htrue
    have hle := hmin _ hsp
    rw [hPe, keyAux_append, keyAux_append] at hle
    have hlt : keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (q :: B) <
        keyAux M a₀ A_P ++ keyAux M (nextRef M a₀ A_P) (p :: B_P) := by
      have h1 : keyAux M (nextRef M a₀ A_P) (q :: B) < keyAux M (nextRef M a₀ A_P) (p :: B_P) :=
        List.Lex.rel lc
      exact List.Lex.append_left (· < ·) h1 _
    exact absurd hlt (not_lt.mpr hle)
  have claim : ∀ (A : List (Fin N)) (q : Fin N) (B : List (Fin N)), Q = A ++ q :: B →
      q ∈ P ∨ side q = false := by
    intro A
    induction A using List.reverseRecOn with
    | nil =>
      intro q B hQe
      apply case1 [] q B hQe
      obtain ⟨p0, ps, hPe⟩ := List.exists_cons_of_ne_nil hC.ne_nil
      refine ⟨[], p0, ps, by simpa using hPe, ?_⟩
      have h1 : dartTailVertex M p0 = s' := hC.path.2.1 p0 (by rw [hPe]; simp)
      have h2 : dartTailVertex M q = s' := hQd.1.2.1 q (by rw [hQe]; simp)
      rw [h1, h2]
    | append_singleton A a ih =>
      intro q B hQe
      by_cases hc : ∃ A_P p B_P, P = A_P ++ p :: B_P ∧ dartTailVertex M p = dartTailVertex M q
      · exact case1 _ q B hQe hc
      have hqt : M.tail q := (hQd.1.1.1 q (by rw [hQe]; simp)).2
      have hqnt : dartTailVertex M q ≠ t' := fun e =>
        hC.snk ⟨dartHeadVertex M q, by rw [← e]; exact FaceShape.step_of_tail hm hqt⟩
      have hnop : ¬ CutSetup.OnPath M P (dartTailVertex M q) := fun hop =>
        hc (hC.onPath_tail hop hqnt)
      have hchain : M.rot.SameCycle (M.edgeInv a) q := by
        have hch := hQd.1.1.2
        rw [hQe, List.append_assoc] at hch
        have hch' := (List.isChain_append.mp hch).2.1
        simp only [List.singleton_append] at hch'
        rw [List.isChain_cons_cons] at hch'
        exact hch'.1
      have hhead : dartHeadVertex M a = dartTailVertex M q := (head_eq_tail_iff M a q).mp hchain
      have haP : a ∉ P := fun haP => hnop ⟨a, haP, Or.inr hhead⟩
      have hside : side a = false := by
        rcases ih a (q :: B) (by rw [hQe]; simp) with h1 | h1
        · exact absurd h1 haP
        · exact h1
      have hat : M.tail a := (hQd.1.1.1 a (by rw [hQe]; simp)).2
      have haP' : M.edgeInv a ∉ P := fun h' => by
        have := hC.tail_of_mem h'
        exact (FaceShape.tail_edgeInv hm a).mp this hat
      have e1 : side (M.edgeInv a) = side a := hC.col.2.2.2 a (by tauto)
      have hv : ¬ CutSetup.OnPath M P (dartTailVertex M (M.edgeInv a)) := by
        have : dartTailVertex M (M.edgeInv a) = dartTailVertex M q := hhead
        rw [this]; exact hnop
      have := hC.side_eq_of_not_onPath hv hchain
      right
      rw [this, e1, hside]
  intro d hd
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hd
  rcases claim A d B hAB with h1 | h1
  · exact Or.inl h1
  · exact (hC.mem_sideDarts_iff false d).mpr (Or.inl h1)

theorem exists_leftmostGeodesic (hB : IsBipolar M) (X : XDPKind) :
    ∃ P, IsLeftmostGeodesic M X P := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨P0, hP0⟩ := exists_isXDPGeodesic hB X
  have hfin : {Q : List (Fin N) | IsXDPGeodesic M X Q}.Finite :=
    (List.finite_length_eq (Fin N) P0.length).subset (fun Q hQ => isXDPGeodesic_length_eq hB hQ hP0)
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image _ (keyAux M a₀) hfin ⟨P0, hP0⟩
  exact ⟨P, leftmost_of_minimal hB hs ht ha₀ hP hmin⟩

theorem leftmost_unique (hB : IsBipolar M) {X : XDPKind} {P P' : List (Fin N)}
    (hP : IsLeftmostGeodesic M X P) (hP' : IsLeftmostGeodesic M X P') : P = P' := by
  by_contra hne
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨a₀, ha₀⟩ := exists_srcRef hB hs ht
  obtain ⟨A, p, p', B, B', hPe, hPe', hpp⟩ :=
    exists_divergence (isXDPGeodesic_length_eq hB hP.1 hP'.1) hne
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  have cmp : ∀ {R R' : List (Fin N)} {q q' : Fin N} {B₁ B₂ : List (Fin N)},
      IsLeftmostGeodesic M X R → IsLeftmostGeodesic M X R' → R = A ++ q :: B₁ →
      R' = A ++ q' :: B₂ → q ≠ q' →
      scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q' := by
    intro R R' q q' B₁ B₂ hR hR' hRe hRe' hqq
    obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB (geod_isSSPath hB hs ht hR.1)
    obtain ⟨side', s'', t'', hC'⟩ := exists_cutSetup hB (geod_isSSPath hB hs ht hR'.1)
    have hss : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
    have hss' : s'' = s := (hs₀ s'' hC'.src).trans (hs₀ s hs).symm
    subst hss hss'
    have hm := hC.noMissing
    have hr := hC.isRef_nextRef (a₀ := a₀) hRe
    have hr' := hC'.isRef_nextRef (a₀ := a₀) hRe'
    have hq't : M.tail q' := (hC'.tail_of_mem (by rw [hRe']; simp))
    have hqR : q ∈ R := by rw [hRe]; simp
    have hq'R' : q' ∈ R' := by rw [hRe']; simp
    have htail : dartTailVertex M q = dartTailVertex M q' :=
      (hC.isRef_tail ha₀ hr).symm.trans (hC'.isRef_tail ha₀ hr')
    have hmem := hR.2 R' hR'.1 q' hq'R'
    have hq'R : q' ∉ R := fun h' => hqq (hC.tail_inj hqR h' htail)
    have hq'R2 : M.edgeInv q' ∉ R := fun h' => by
      have := hC.tail_of_mem h'
      exact (FaceShape.tail_edgeInv hm q').mp this hq't
    have e1 : side (M.edgeInv q') = side q' := hC.col.2.2.2 q' (by tauto)
    have hside : side q' = false := by
      rcases (hC.mem_sideDarts_iff false q').mp hmem with h1 | h1
      · exact h1
      · rw [e1] at h1; exact h1
    have lc := hC.local_colour ha₀ hqR hr hq't htail.symm (Ne.symm hqq)
    have hnlt : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q' <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q := by
      intro hlt
      have := lc.mpr hlt
      rw [hside] at this
      exact absurd this (by decide)
    have hne : scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q ≠
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ A) q' := by
      intro he
      have h1 := (scanIdx_spec (hC.ref_sameCycle ha₀ hr (y := q) rfl)).2
      have h2 := (scanIdx_spec (hC.ref_sameCycle ha₀ hr (y := q') htail.symm)).2
      rw [he] at h1
      exact hqq (h1.symm.trans h2)
    exact lt_of_le_of_ne (not_lt.mp hnlt) hne
  have h1 := cmp hP hP' hPe hPe' hpp
  have h2 := cmp hP' hP hPe' hPe (Ne.symm hpp)
  exact absurd (h1.trans h2) (lt_irrefl _)

theorem existsUnique_leftmostGeodesic (hB : IsBipolar M) (X : XDPKind) :
    ∃! P, IsLeftmostGeodesic M X P := by
  obtain ⟨P, hP⟩ := exists_leftmostGeodesic hB X
  exact ⟨P, hP, fun Q hQ => leftmost_unique hB hQ hP⟩

end CutGlue

end BipolarBusemann

end
