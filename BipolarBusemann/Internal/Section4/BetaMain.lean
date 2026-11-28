module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaIn
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarBusemann.Frozen.Anchors.prop_2_11_limit_properties

/-!
# S41.2: `β_n ⊂ M_{n,∞}`, `β_n^L ∪ β_n` simple, no missing edges in `M̂`, flags of `M̂'` (packet B2)

Plane-level (`ξ : ℤ → Step`, edges of `M_{-∞,∞}` as times) statements, almost surely for all `n`:

* `betaV_ge`: every edge of `β_n` is an edge of `M_{n,∞}` (time `≥ n`), and `β_n(k)` exists;
* `betaV_leftmost`: `β_n(k+1)` is the leftmost outgoing edge at the head of `β_n(k)`, so `β_n` is the
  leftmost directed path of `M_{n,∞}` from `λ_n^-` (it is leftmost in `M_{-∞,∞}` and lies in `M_{n,∞}`);
* simplicity of `β_n^L ∪ β_n` (`bVtx_inj`, `lVtx_inj`, `bVtx_lVtx_eq`, `betaV_betaL_disjoint`);
* `hatEdges`, `hatEdges'` (the edge sets of `M̂_{n,∞}`, `M̂'_{n,∞}`): `M̂` has no missing edge
  (`hatEdges_no_missing`) and the flags of `M̂'` are `β_n^L ∪ β_n` (AUTO-13, `hatEdges'_flags`).
-/

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Exhaust Internal.LocalLimit.Ball MeasureTheory

theorem betaV_ge {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h : Sub213 ξ n) : ∀ (k : ℕ) (t : ℤ), betaV ξ n (Nat.succPNat k) = some t → n ≤ t := by
  have hnot : ∀ (k : ℕ) (t : ℤ), betaV ξ n (Nat.succPNat k) = some t →
      ¬ ∃ k' : ℕ+, betaL ξ n k' = some t := by
    rintro k t hk ⟨k', hk'⟩
    obtain ⟨m, rfl⟩ := exists_succPNat k'
    exact betaV_betaL_disjoint hA hk hk'
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [betaV_zero] at ht
    rcases leftOut_ge hO hV h ht (Or.inr rfl) with h1 | h1
    · exact h1
    · exact absurd h1 (hnot 0 t (by rw [betaV_zero]; exact ht))
  | succ k ih =>
    intro s hs
    rw [betaV_succ] at hs
    obtain ⟨t, ht, hs'⟩ := Option.bind_eq_some_iff.mp hs
    have hnt := ih t ht
    rcases leftOut_ge hO hV h hs' (Or.inl ⟨t, hnt, rfl⟩) with h1 | h1
    · exact h1
    · exact absurd h1 (hnot (k + 1) s (by rw [betaV_succ, ht]; exact hs'))

theorem betaV_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (n : ℤ) (k : ℕ+) :
    ∃ t, betaV ξ n k = some t := by
  have := leftPathPlane_isSome hV ((k : ℕ) - 1) (n, false)
  exact Option.isSome_iff_exists.mp this

/-- The edges `β_n^L(k)` as a set of times. -/
def betaLSet (ξ : ℤ → Step) (n : ℤ) : Set ℤ := {t | ∃ k : ℕ+, betaL ξ n k = some t}

/-- The edges `β_n(k)` as a set of times. -/
def betaVSet (ξ : ℤ → Step) (n : ℤ) : Set ℤ := {t | ∃ k : ℕ+, betaV ξ n k = some t}

/-- The edges of `M̂_{n,∞}` (times): the edges of `M_{n,∞}` on `β_n` or bordering a face on the right of
the simple path `β_n^L ∪ β_n`. -/
def hatEdges (ξ : ℤ → Step) (n : ℤ) : Set ℤ :=
  {t | n ≤ t ∧ (t ∈ betaVSet ξ n ∨ ∃ j ∈ RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n),
    faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)}

/-- The edges of `M̂'_{n,∞}` (times): the edges of `β_n^L ∪ β_n` and the edges of `M_{n,∞}` bordering a face
on the left of `β_n^L ∪ β_n`. -/
def hatEdges' (ξ : ℤ → Step) (n : ℤ) : Set ℤ :=
  {t | t ∈ betaLSet ξ n ∨ t ∈ betaVSet ξ n ∨ (n ≤ t ∧ ∃ j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n),
    faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)}

/-- The edges of `M̂'_{n,∞}` flagged missing (AUTO-13): those of `β_n^L` and of `β_n`. -/
def hatMissing' (ξ : ℤ → Step) (n : ℤ) : Set ℤ := betaLSet ξ n ∪ betaVSet ξ n

/-- `M̂_{n,∞}` has no missing edges: its edges are edges `λ_t`, `t ≥ n`, none of which is on `β_n^L`. -/
theorem hatEdges_no_missing {ξ : ℤ → Step} {n : ℤ} (h : Sub213 ξ n) {t : ℤ}
    (ht : t ∈ hatEdges ξ n) : n ≤ t ∧ t ∉ betaLSet ξ n := by
  refine ⟨ht.1, fun ⟨k, hk⟩ => ?_⟩
  have := h.2.2.2.2.1 k t hk
  have := ht.1
  omega

/-- AUTO-13: the missing edges of `M̂'_{n,∞}` are those of `β_n^L ∪ β_n`, which are edges of `M̂'_{n,∞}`;
the edges of `β_n` are present in `M̂_{n,∞}` and are the only edges of `M̂` flagged missing in `M̂'`. -/
theorem hatEdges'_flags {ξ : ℤ → Step} {n : ℤ} (h : Sub213 ξ n)
    (hge : ∀ (k : ℕ) (t : ℤ), betaV ξ n (Nat.succPNat k) = some t → n ≤ t) :
    hatMissing' ξ n ⊆ hatEdges' ξ n ∧ betaVSet ξ n ⊆ hatEdges ξ n ∧
      hatEdges ξ n ∩ hatMissing' ξ n = betaVSet ξ n ∧
      (∀ t ∈ hatEdges' ξ n, t ∉ hatMissing' ξ n → n ≤ t) := by
  have hL2 : ∀ t ∈ betaLSet ξ n, t < n := fun t ⟨k, hk⟩ => h.2.2.2.2.1 k t hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t (ht | ht)
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
  · rintro t ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := exists_succPNat k
    exact ⟨hge m t hk, Or.inl ⟨_, hk⟩⟩
  · ext t
    constructor
    · rintro ⟨hh, ht | ht⟩
      · exact absurd (hL2 t ht) (by have := hh.1; omega)
      · exact ht
    · intro ht
      obtain ⟨k, hk⟩ := ht
      obtain ⟨m, rfl⟩ := exists_succPNat k
      exact ⟨⟨hge m t hk, Or.inl ⟨_, hk⟩⟩, Or.inr ⟨_, hk⟩⟩
  · rintro t (ht | ht | ⟨hn, -⟩) hnm
    · exact absurd (Or.inl ht) hnm
    · exact absurd (Or.inr ht) hnm
    · exact hn

/-- **S41.2** (plane level, almost surely for all `n`).  `β_n` exists, lies in `M_{n,∞}`, is the iteration of
the leftmost outgoing edge; `β_n^L ∪ β_n` is simple; `M̂_{n,∞}` has no missing edges; the flags of `M̂'`
follow AUTO-13. -/
theorem section412 (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (∀ k : ℕ+, ∃ t, betaV ξ n k = some t ∧ n ≤ t) ∧
      (betaV ξ n 1 = leftOutPlane ξ n false ∧ ∀ k : ℕ+, betaV ξ n (k + 1) =
        (betaV ξ n k).bind fun t => leftOutPlane ξ t true) ∧
      (∀ (i j : ℕ) (x : Vtx ξ), bVtx ξ n i = some x → bVtx ξ n j = some x → i = j) ∧
      (∀ (i j : ℕ) (x : Vtx ξ), lVtx ξ n i = some x → lVtx ξ n j = some x → i = j) ∧
      (∀ (i j : ℕ) (x : Vtx ξ), bVtx ξ n i = some x → lVtx ξ n j = some x → i = 0 ∧ j = 0) ∧
      (∀ t ∈ hatEdges ξ n, n ≤ t ∧ t ∉ betaLSet ξ n) ∧
      (hatMissing' ξ n ⊆ hatEdges' ξ n ∧ betaVSet ξ n ⊆ hatEdges ξ n ∧
        hatEdges ξ n ∩ hatMissing' ξ n = betaVSet ξ n ∧
        ∀ t ∈ hatEdges' ξ n, t ∉ hatMissing' ξ n → n ≤ t) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W,
    lemma_2_13_submap W] with ξ hO hV hP h213 n
  have hA : PAcyclic ξ := pAcyclic_of_paths ξ hP.2.2
  have h := h213 n
  have hge := betaV_ge hO hV hA (n := n) h
  refine ⟨fun k => ?_, ⟨?_, ?_⟩, fun i j x => bVtx_inj hA, fun i j x => lVtx_inj hA,
    fun i j x => bVtx_lVtx_eq hA, fun t ht => hatEdges_no_missing h ht,
    hatEdges'_flags h hge⟩
  · obtain ⟨t, ht⟩ := betaV_exists hV n k
    obtain ⟨m, rfl⟩ := exists_succPNat k
    exact ⟨t, ht, hge m t ht⟩
  · exact betaV_zero ξ n
  · intro k
    obtain ⟨m, rfl⟩ := exists_succPNat k
    have e : Nat.succPNat m + 1 = Nat.succPNat (m + 1) := PNat.eq (by simp)
    rw [e, betaV_succ]

end BipolarBusemann

end
