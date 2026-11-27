/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicBasic
public import BipolarBusemann.Internal.CutGlue.Relabel

/-!
# Non-vacuity for packets CG0 and CG1: a two-edge path map and a relabelled copy

`CutGlue.TwoEdge.chain` is the directed map on `Fin 4` with edges `{0,1}`, `{2,3}`, tail darts `0`
and `2`, `rot = (1 2)`: a directed path `s → m → t` with a single face.  We show that `[0, 2]` is an
XDP geodesic (both kinds), leftmost and rightmost, and, using `CutGlue.relabel`, that the transport
lemmas of `CutGlue.isXDPGeodesic_iff` etc. produce the geodesic of an isomorphic copy.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

namespace TwoEdge

/-- The two-edge directed path. -/
def chain : DirectedMapWithMissing (Fin 4) where
  toCombinatorialMap :=
    { edgeInv := Equiv.swap 0 1 * Equiv.swap 2 3
      edgeInv_invol := by decide
      edgeInv_ne := by decide
      rot := Equiv.swap 1 2 }
  missing := fun _ => False
  missing_edgeInv := by decide
  tail := fun d => d = 0 ∨ d = 2
  tail_iff := by decide
  tail_missing := by decide
  outer := 0
  missing_outer := fun _ h => h.elim

theorem sameCycle_imp_eq {α β : Type*} [Finite α] (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) {a b : α} (h : f.SameCycle a b) : g a = g b := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]

/-- Position along the path: `0` for the source, `1` for the middle vertex, `2` for the sink. -/
def pos : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- The position function on the vertices of `chain`. -/
def rank : MapVertex chain → ℕ :=
  Quotient.lift pos (fun a b (h : chain.rot.SameCycle a b) =>
    sameCycle_imp_eq chain.rot pos (by
      intro x; fin_cases x <;> simp [chain, pos, Equiv.swap_apply_def]) h)

theorem rank_tail (d : Fin 4) : rank (dartTailVertex chain d) = pos d := rfl

theorem rank_head (d : Fin 4) : rank (dartHeadVertex chain d) = pos (chain.edgeInv d) := rfl

theorem rank_le (v : MapVertex chain) : rank v ≤ 2 := by
  induction v using Quotient.inductionOn with
  | _ a => fin_cases a <;> simp [rank, pos]

theorem rank_arrow {u w : MapVertex chain} (a : u ⟶ w) : rank w = rank u + 1 := by
  obtain ⟨⟨d, hm, ht⟩, h1, h2⟩ := a
  rw [← h1, ← h2, rank_head, rank_tail]
  have : d = 0 ∨ d = 2 := ht
  rcases this with rfl | rfl <;> simp [pos, chain, Equiv.swap_apply_def]

theorem rank_path {u w : MapVertex chain} (q : Quiver.Path u w) : rank w = rank u + q.length := by
  induction q with
  | nil => rfl
  | cons q a ih => rw [rank_arrow a, ih]; rfl

/-- The source `s`. -/
abbrev srcV : MapVertex chain := dartTailVertex chain 0

/-- The sink `t`. -/
abbrev snkV : MapVertex chain := dartHeadVertex chain 2

theorem rank_src : rank srcV = 0 := rfl

theorem rank_snk : rank snkV = 2 := by
  rw [rank_head]; simp [pos, chain, Equiv.swap_apply_def]

theorem rank_step {u w : MapVertex chain} (h : chain.directedStep u w) : rank w = rank u + 1 :=
  rank_arrow (⟨⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2⟩ : u ⟶ w)

theorem isSource_src : IsSourceV chain srcV := by
  rintro ⟨u, hu⟩
  have := rank_step hu
  rw [rank_src] at this
  omega

theorem isSink_snk : IsSinkV chain snkV := by
  rintro ⟨w, hw⟩
  have := rank_step hw
  have := rank_le w
  rw [rank_snk] at *
  omega

theorem path_length (q : Quiver.Path srcV snkV) : q.length = 2 := by
  have := rank_path q
  rw [rank_src, rank_snk] at this
  omega

theorem isDartPathFromTo_chain : IsDartPathFromTo chain srcV snkV [0, 2] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp [chain]
  · refine List.IsChain.cons_cons ?_ (List.IsChain.singleton _)
    exact ⟨1, by simp [chain, Equiv.swap_apply_def]⟩
  · simp
  · simp
  · simp

theorem isXDPGeodesic_chain (X : XDPKind) : IsXDPGeodesic chain X [0, 2] := by
  refine ⟨srcV, snkV, isSource_src, isSink_snk, isDartPathFromTo_chain, ?_⟩
  obtain ⟨p, hp⟩ := exists_path_of_dartPath _ _ _ isDartPathFromTo_chain
  have hext : ExtremalPath X p := by
    cases X
    · intro q; rw [path_length q, path_length p]
    · intro q; rw [path_length q, path_length p]
  have := (dist_eq_iff_extremal X p).mpr hext
  rwa [hp] at this

theorem tail_of_geodesic {X : XDPKind} {Q : List (Fin 4)} (hQ : IsXDPGeodesic chain X Q) :
    ∀ d ∈ Q, d ∈ [(0 : Fin 4), 2] := by
  obtain ⟨s, t, -, -, ⟨⟨hpres, -⟩, -⟩, -⟩ := hQ
  intro d hd
  have : d = 0 ∨ d = 2 := (hpres d hd).2
  simpa using this

theorem isLeftmostGeodesic_chain (X : XDPKind) : IsLeftmostGeodesic chain X [0, 2] :=
  ⟨isXDPGeodesic_chain X, fun _ hQ d hd => Or.inl (tail_of_geodesic hQ d hd)⟩

theorem isRightmostGeodesic_chain (X : XDPKind) : IsRightmostGeodesic chain X [0, 2] :=
  ⟨isXDPGeodesic_chain X, fun _ hQ d hd => Or.inl (tail_of_geodesic hQ d hd)⟩

/-- A relabelled copy of the two-edge map. -/
def chain' : DirectedMapWithMissing (Fin 4) := relabel (finRotate 4) chain

/-- The `DIso`-transported geodesic: the images of the darts of `[0, 2]` form a geodesic of the
relabelled map. -/
theorem isXDPGeodesic_chain' (X : XDPKind) : IsXDPGeodesic chain' X [finRotate 4 0, finRotate 4 2] :=
  (isXDPGeodesic_iff (relabelIso (finRotate 4) chain) X [0, 2]).mpr (isXDPGeodesic_chain X)

theorem isLeftmostGeodesic_chain' (X : XDPKind) :
    IsLeftmostGeodesic chain' X [finRotate 4 0, finRotate 4 2] :=
  (isLeftmostGeodesic_iff (relabelIso (finRotate 4) chain) X [0, 2]).mpr (isLeftmostGeodesic_chain X)

theorem isRightmostGeodesic_chain' (X : XDPKind) :
    IsRightmostGeodesic chain' X [finRotate 4 0, finRotate 4 2] :=
  (isRightmostGeodesic_iff (relabelIso (finRotate 4) chain) X [0, 2]).mpr
    (isRightmostGeodesic_chain X)

end TwoEdge

end CutGlue

end BipolarBusemann
