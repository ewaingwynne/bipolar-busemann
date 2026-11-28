module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma42First
public import BipolarBusemann.Internal.Section4.Lemma42Second

/-!
# Lemma 4.2, edge level (packet B2b)

`lemma42_edges`: `t ∈ hatEdges ξ n ↔ n ≤ t ∧ λ_t^-` is reachable from `λ_n^-` in `M_{-∞,∞}`, i.e.
`E(M̂_{n,∞}) = {λ_j : j ≥ n, λ_j^- reachable from λ_n^-}`.

`→` is the first claim (`lemma42_first`).  `←` uses the invariant of `lemma42_second_of_jordan`
(re-proved here as `reach_inv`, without the Jordan hypothesis): a vertex reachable from `λ_n^-` is on `β_n`
or off `β_n^L ∪ β_n` with a face on its right; the outgoing edges at such a vertex are on `β_n` or have a
face on the right (`ring_out`, `ring_const`).
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

section
variable {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ)

include hV hA in
/-- The invariant carried along a directed path from `λ_n^-`. -/
theorem reach_inv : ∀ w, ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) w →
    inVB ξ n w ∨ ((¬ inVL ξ n w ∧ ¬ inVB ξ n w) ∧ ∃ z : ℤ × Bool,
      Quot.mk (Glue ξ) z = w ∧ ∃ f, dartRightFace ξ z = some f ∧
        f ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)) := by
  set P := betaLSet ξ n ∪ betaVSet ξ n with hP
  have hFR : FClosed ξ P (RightFacesPlane ξ P) := rightFaces_closed ξ P
  have hnoP : ∀ w : Vtx ξ, ¬ inVL ξ n w → ¬ inVB ξ n w →
      ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = w → d.1 ∉ P := by
    intro w hL hB d hd hdP
    rcases endpoint_in_path hdP d.2 with h | h
    · exact hB (by rw [← hd]; exact h)
    · exact hL (by rw [← hd]; exact h)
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
        exact (ring_const hV hFR (j := t) (σ := false) (P := P)
          (fun d hd => hno d (hd.trans htw)) (z := z) (hz.trans htw.symm) hzF
          (t, false) rfl).2
    rcases key with hB' | ⟨f, hf, hfR⟩
    · exact Or.inl hB'
    · by_cases hB'' : inVB ξ n w'
      · exact Or.inl hB''
      · have hL' : ¬ inVL ξ n w' := fun h =>
          hB'' (not_inVL_of_reach hA (hrs.tail ⟨t, htw, htw'⟩) h)
        exact Or.inr ⟨⟨hL', hB''⟩, (t, true), htw', f, hf, hfR⟩

include hV hA in
/-- An edge `λ_t`, `t ≥ n`, whose tail is reachable from `λ_n^-`, is an edge of `M̂_{n,∞}`. -/
theorem hatEdges_of_reach {t : ℤ} (hnt : n ≤ t)
    (hr : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (t, false))) :
    t ∈ hatEdges ξ n := by
  set P := betaLSet ξ n ∪ betaVSet ξ n with hP
  have hFR : FClosed ξ P (RightFacesPlane ξ P) := rightFaces_closed ξ P
  refine ⟨hnt, ?_⟩
  rcases reach_inv hV hA n _ hr with ⟨i, hi⟩ | ⟨⟨hL, hB⟩, z, hz, hzF⟩
  · obtain ⟨c, j, σ, hc, hco, hjw⟩ := bVtx_out hV hi
    by_cases htc : t = c
    · subst htc
      exact Or.inl ⟨_, hc⟩
    · right
      have he : Quot.mk (Glue ξ) (t, false) = Quot.mk (Glue ξ) (j, σ) := hjw.symm
      have hcP : c ∈ P := Or.inr ⟨_, hc⟩
      obtain ⟨fc, hfc⟩ := faceRightOf_exists hV c
      have hcF : ∃ f, faceRightOf ξ c = some f ∧ f ∈ RightFacesPlane ξ P :=
        ⟨fc, hfc, c, hcP, fc, hfc, ReflTransGen.refl⟩
      obtain ⟨f, hf, hfR⟩ := (ring_out hV hFR hco
        (fun t' ht' h' => path_out_uniq hA hc hi ht' (h'.trans hjw)) hcF htc he).2
      exact ⟨f, hfR, Or.inl hf⟩
  · right
    have hno : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (t, false) → d.1 ∉ P := by
      intro d hd hdP
      rcases endpoint_in_path hdP d.2 with h | h
      · exact hB (by rw [← hd]; exact h)
      · exact hL (by rw [← hd]; exact h)
    obtain ⟨f, hf, hfR⟩ := (ring_const hV hFR (j := t) (σ := false) (P := P) hno (z := z)
      (hz.trans rfl) hzF (t, false) rfl).2
    exact ⟨f, hfR, Or.inl hf⟩

include hO hV hA in
/-- **Lemma 4.2, edge level**: `E(M̂_{n,∞}) = {λ_t : t ≥ n, λ_t^- reachable from λ_n^-}`. -/
theorem lemma42_edges (h213 : Sub213 ξ n) {t : ℤ} :
    t ∈ hatEdges ξ n ↔ n ≤ t ∧
      ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (t, false)) := by
  constructor
  · intro ht
    refine ⟨ht.1, ?_⟩
    have := lemma42_first hO hV hA n h213 (x := Quot.mk (Glue ξ) (t, false)) ⟨t, ht, Or.inl rfl⟩
    have key : ∀ a b, ReflTransGen (HatStep ξ n) a b → ReflTransGen (PStep ξ) a b := by
      intro a b h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hs ih =>
        obtain ⟨e, _, h1, h2⟩ := hs
        exact ih.tail ⟨e, h1, h2⟩
    exact key _ _ this
  · rintro ⟨hnt, hr⟩
    exact hatEdges_of_reach hV hA n hnt hr

end

open MeasureTheory in
/-- **Lemma 4.2 (plane level), almost surely for all `n`**: (1) every vertex of `M̂_{n,∞}` is reachable from
`λ_n^-` inside `M̂_{n,∞}`; (2) no directed path of `M_{-∞,∞}` from `λ_n^-` reaches a vertex of
`M̂'_{n,∞}` that is not on `β_n`; (3) the edge-level form `E(M̂_{n,∞}) = {λ_t : t ≥ n, λ_t^- reachable}`. -/
theorem lemma42_ae (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (∀ x : Vtx ξ, hatVtx ξ n x →
        ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) x) ∧
      (∀ x : Vtx ξ, hatVtx' ξ n x → ¬ inVB ξ n x →
        ¬ ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) x) ∧
      (∀ t : ℤ, t ∈ hatEdges ξ n ↔ n ≤ t ∧
        ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (n, false)) (Quot.mk (Glue ξ) (t, false))) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W,
    lemma_2_13_submap W, jordan_ae W] with ξ hO hV hP h213 hJ n
  have hA := pAcyclic_of_paths ξ hP.2.2
  exact ⟨fun x hx => lemma42_first hO hV hA n (h213 n) hx,
    fun x hx hxB => lemma42_second_of_jordan hV hA (hJ n) hx hxB,
    fun t => lemma42_edges hO hV hA n (h213 n)⟩

end BipolarBusemann

end
