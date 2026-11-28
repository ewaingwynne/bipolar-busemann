module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma42Ring
public import BipolarBusemann.Internal.Section4.BetaMain

/-!
# Lemma 4.2, second claim (packet B2), conditional on the Jordan-type disjointness `hJ`

For `P = β_n^L ∪ β_n` (a simple path, `BetaSimple`), `lemma42_second_of_jordan` shows: if the left and
right faces of `P` are disjoint (`hJ`), no directed path of `M_{-∞,∞}` from `λ_n^-` reaches a vertex of
`M̂'_{n,∞}` that is not on `β_n`.  The proof follows the paper: along a path from `λ_n^-`, the vertices are
on `β_n` or off `P`; leaving `β_n` by an edge other than the leftmost outgoing one lands on the right of
`P` (`ring_out`), and around a vertex off `P` all faces are on the same side (`ring_const`).  The fact
`hJ` is the one piece of planar topology (Jordan) which is not proved here; it is a hypothesis of this
conditional helper only.
-/

@[expose] public section

namespace BipolarBusemann
open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- Vertices of `β_n`. -/
def inVB (ξ : ℤ → Step) (n : ℤ) (x : Vtx ξ) : Prop := ∃ i, bVtx ξ n i = some x
/-- Vertices of `β_n^L`. -/
def inVL (ξ : ℤ → Step) (n : ℤ) (x : Vtx ξ) : Prop := ∃ i, lVtx ξ n i = some x

theorem lVtx_head {ξ : ℤ → Step} {n : ℤ} {k : ℕ} {t : ℤ}
    (h : betaL ξ n (Nat.succPNat k) = some t) :
    lVtx ξ n k = some (Quot.mk (Glue ξ) (t, true)) := by
  cases k with
  | zero =>
    rw [betaL_zero] at h
    have := leftInPlane_vtx h
    change some _ = some _
    rw [this]
  | succ k =>
    rw [betaL_succ'] at h
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
    have := leftInPlane_vtx ht1
    rw [this]; exact lVtx_of ht0

theorem bVtx_out {ξ : ℤ → Step} (hV : VertexExh ξ) {n : ℤ} {i : ℕ} {w : Vtx ξ}
    (hw : bVtx ξ n i = some w) :
    ∃ c j σ, betaV ξ n (Nat.succPNat i) = some c ∧ leftOutPlane ξ j σ = some c ∧
      Quot.mk (Glue ξ) (j, σ) = w := by
  obtain ⟨c, hc⟩ := betaV_exists hV n (Nat.succPNat i)
  refine ⟨c, ?_⟩
  cases i with
  | zero =>
    change some _ = some w at hw
    obtain rfl := Option.some.inj hw
    rw [betaV_zero] at hc
    exact ⟨n, false, by rw [betaV_zero]; exact hc, hc, rfl⟩
  | succ i =>
    rw [betaV_succ] at hc
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp hc
    have e : bVtx ξ n (i + 1) = some (Quot.mk (Glue ξ) (t0, true)) := bVtx_of ht0
    rw [e] at hw
    obtain rfl := Option.some.inj hw
    exact ⟨t0, true, by rw [betaV_succ, ht0]; exact ht1, ht1, rfl⟩

/-- The vertices of `M̂'_{n,∞}`: endpoints of its edges. -/
def hatVtx' (ξ : ℤ → Step) (n : ℤ) (x : Vtx ξ) : Prop :=
  ∃ t ∈ hatEdges' ξ n, Quot.mk (Glue ξ) (t, false) = x ∨ Quot.mk (Glue ξ) (t, true) = x

theorem endpoint_in_path {ξ : ℤ → Step} {n : ℤ} {t : ℤ} (ht : t ∈ betaLSet ξ n ∪ betaVSet ξ n)
    (σ : Bool) : inVB ξ n (Quot.mk (Glue ξ) (t, σ)) ∨ inVL ξ n (Quot.mk (Glue ξ) (t, σ)) := by
  rcases ht with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    right
    cases σ
    · exact ⟨m + 1, lVtx_of hk⟩
    · exact ⟨m, lVtx_head hk⟩
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    left
    cases σ
    · exact ⟨m, bVtx_tail ξ n hk⟩
    · exact ⟨m + 1, bVtx_of hk⟩

theorem not_inVL_of_reach {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {w : Vtx ξ}
    (hr : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w) (hw : inVL ξ n w) :
    inVB ξ n w := by
  obtain ⟨k, hk⟩ := hw
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨0, hk⟩
  · exfalso
    have l0 : lVtx ξ n 0 = some (Quot.mk (Glue ξ) (n, false)) := rfl
    have h1 := lVtx_trans hk0 l0 hk
    rcases ReflTransGen.cases_head hr with h | ⟨b, hb, hbw⟩
    · rw [← h] at h1; exact hA _ h1
    · exact hA _ (((TransGen.single hb).trans_left hbw).trans h1)

theorem path_out_uniq {ξ : ℤ → Step} (hA : PAcyclic ξ) {n : ℤ} {i : ℕ} {c : ℤ}
    (hc : betaV ξ n (Nat.succPNat i) = some c) {w : Vtx ξ} (hw : bVtx ξ n i = some w) {t : ℤ}
    (ht : t ∈ betaLSet ξ n ∪ betaVSet ξ n) (htw : Quot.mk (Glue ξ) (t, false) = w) : t = c := by
  rcases ht with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    have e1 := lVtx_of hk
    rw [htw] at e1
    have := (bVtx_lVtx_eq hA hw e1).2
    omega
  · obtain ⟨m, rfl⟩ := exists_succPNat k
    have e1 := bVtx_tail ξ n hk
    rw [htw] at e1
    have := bVtx_inj hA hw e1
    subst this
    rw [hc] at hk
    exact (Option.some.inj hk).symm

/-- **Lemma 4.2, second claim, conditional on the disjointness of the two sides of `β_n^L ∪ β_n`**
(the Jordan-type fact `hJ`, not proved here): no directed path of `M_{-∞,∞}` from `λ_n^-` reaches a vertex
of `M̂'_{n,∞}` that is not on `β_n`. -/
theorem lemma42_second_of_jordan {ξ : ℤ → Step} (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (hJ : Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)))
    {x : Vtx ξ} (hx : hatVtx' ξ n x) (hxB : ¬ inVB ξ n x) :
    ¬ ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) x := by
  intro hr
  set P := betaLSet ξ n ∪ betaVSet ξ n with hP
  have hFR : FClosed ξ P (RightFacesPlane ξ P) := rightFaces_closed ξ P
  have hnoP : ∀ w : Vtx ξ, ¬ inVL ξ n w → ¬ inVB ξ n w →
      ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = w → d.1 ∉ P := by
    intro w hL hB d hd hdP
    rcases endpoint_in_path hdP d.2 with h | h
    · exact hB (by rw [← hd]; exact h)
    · exact hL (by rw [← hd]; exact h)
  have inv : ∀ w, ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w →
      inVB ξ n w ∨ ((¬ inVL ξ n w ∧ ¬ inVB ξ n w) ∧ ∃ z : ℤ × Bool,
        Quot.mk (Glue ξ) z = w ∧ ∃ f, dartRightFace ξ z = some f ∧ f ∈ RightFacesPlane ξ P) := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨0, rfl⟩
    | tail hrs hstep ih =>
      rename_i w w'
      obtain ⟨t, htw, htw'⟩ := hstep
      have key : inVB ξ n w' ∨ (∃ f, faceLeftOf ξ t = some f ∧ f ∈ RightFacesPlane ξ P) := by
        rcases ih with ⟨i, hi⟩ | ⟨⟨hL, hB⟩, z, hz, hzF⟩
        · obtain ⟨c, j, σ, hc, hco, hjw⟩ := bVtx_out hV hi
          by_cases htc : t = c
          · subst htc
            left
            rw [← htw']
            exact ⟨i + 1, bVtx_of hc⟩
          · right
            have he : Quot.mk (Glue ξ) (t, false) = Quot.mk (Glue ξ) (j, σ) := by
              rw [htw, hjw]
            have hcP : c ∈ P := Or.inr ⟨_, hc⟩
            obtain ⟨fc, hfc⟩ := faceRightOf_exists hV c
            have hcF : ∃ f, faceRightOf ξ c = some f ∧ f ∈ RightFacesPlane ξ P :=
              ⟨fc, hfc, c, hcP, fc, hfc, ReflTransGen.refl⟩
            exact (ring_out hV hFR hco (fun t' ht' h' => path_out_uniq hA hc hi ht' (h'.trans hjw))
              hcF htc he).2
        · right
          have hno := hnoP w hL hB
          have := (ring_const hV hFR (j := t) (σ := false) (P := P)
            (fun d hd => hno d (hd.trans htw)) (z := z) (hz.trans htw.symm) hzF
            (t, false) rfl).2
          exact this
      rcases key with hB' | ⟨f, hf, hfR⟩
      · exact Or.inl hB'
      · by_cases hB'' : inVB ξ n w'
        · exact Or.inl hB''
        · have hL' : ¬ inVL ξ n w' := fun h =>
            hB'' (not_inVL_of_reach hA (hrs.tail ⟨t, htw, htw'⟩) h)
          exact Or.inr ⟨⟨hL', hB''⟩, (t, true), htw', f, hf, hfR⟩
  rcases inv x hr with hxb | ⟨⟨hL, hB⟩, z, hz, hzF⟩
  · exact hxB hxb
  · obtain ⟨t, ht, hxt⟩ := hx
    have hno := hnoP x hL hB
    obtain ⟨σ', hσ'⟩ : ∃ σ' : Bool, Quot.mk (Glue ξ) (t, σ') = x := by
      rcases hxt with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have htP : t ∉ P := hno (t, σ') hσ'.symm.symm
    have hall := ring_const hV hFR (j := t) (σ := σ') (P := P)
      (fun d hd => hno d (hd.trans hσ')) (z := z) (hz.trans hσ'.symm) hzF (t, σ') rfl
    have hboth : (∃ f, faceLeftOf ξ t = some f ∧ f ∈ RightFacesPlane ξ P) ∧
        (∃ f, faceRightOf ξ t = some f ∧ f ∈ RightFacesPlane ξ P) := by
      cases σ'
      · exact ⟨hall.2, hall.1⟩
      · exact ⟨hall.1, hall.2⟩
    rcases ht with ht | ht | ⟨-, j, hjL, hj⟩
    · exact htP (Or.inl ht)
    · exact htP (Or.inr ht)
    · have hjR : j ∈ RightFacesPlane ξ P := by
        rcases hj with hj | hj
        · obtain ⟨f, hf, hfR⟩ := hboth.1
          rw [hf] at hj; obtain rfl := Option.some.inj hj; exact hfR
        · obtain ⟨f, hf, hfR⟩ := hboth.2
          rw [hf] at hj; obtain rfl := Option.some.inj hj; exact hfR
      exact Set.disjoint_left.mp hJ hjL hjR

end BipolarBusemann

end
