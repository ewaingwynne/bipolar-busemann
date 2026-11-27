module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicBasic
public import BipolarBusemann.Internal.CutGlue.LeftmostVertices

/-!
# Splitting and splicing XDP geodesics (packet CG6, part 4)

For a bipolar map with source `s` and sink `t`:

* `isXDPGeodesic_iff_dart`: `IsXDPGeodesic M X P` is `IsDartGeodesic M X s t P`;
* `geod_split`: a geodesic `A ++ C` is a geodesic `A` followed by a geodesic `C`;
* `geod_pos`: for `A ++ p :: B` geodesic, `X.dist s (tail p) = |A|` and `X.dist s (head p) = |A|+1`;
* `geod_splice`: two geodesics through the same vertex can be exchanged after it;
* `geod_isSSPath`: a geodesic is a simple source-sink path.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem dnat_inj {m n : ℕ} (h : (((m : ℕ) : ℕ∞) : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    m = n := by
  have := WithBot.coe_injective h
  exact_mod_cast this

theorem isDartPathFromTo_endpoint {s v v' : MapVertex M} {L : List (Fin N)}
    (h : IsDartPathFromTo M s v L) (h' : IsDartPathFromTo M s v' L) : v = v' := by
  cases hl : L.getLast? with
  | none =>
    have e : L = [] := List.getLast?_eq_none_iff.mp hl
    rw [← h.2.2.2 e, ← h'.2.2.2 e]
  | some d =>
    rw [← h.2.2.1 d hl, ← h'.2.2.1 d hl]

theorem isXDPGeodesic_iff_dart (hB : IsBipolar M) {X : XDPKind} {s t : MapVertex M}
    (hs : IsSourceV M s) (ht : IsSinkV M t) {P : List (Fin N)} :
    IsXDPGeodesic M X P ↔ IsDartGeodesic M X s t P := by
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  constructor
  · rintro ⟨s', t', hs', ht', hp, hd⟩
    rw [hs₀ s' hs', ← hs₀ s hs] at hp hd
    rw [ht₀ t' ht', ← ht₀ t ht] at hp hd
    exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨s, t, hs, ht, hp, hd⟩

variable {X : XDPKind} {s t : MapVertex M}

theorem geod_split (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    {A C : List (Fin N)} (hg : IsXDPGeodesic M X (A ++ C)) :
    ∃ v, IsDartGeodesic M X s v A ∧ IsDartGeodesic M X v t C := by
  obtain ⟨s', t', v, hs', ht', h1, h2⟩ := geodesic_prefix_suffix hg A.length
  rw [List.take_left'] at h1 <;> try rfl
  rw [List.drop_left'] at h2 <;> try rfl
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  rw [hs₀ s' hs', ← hs₀ s hs] at h1
  rw [ht₀ t' ht', ← ht₀ t ht] at h2
  exact ⟨v, h1, h2⟩

/-- Distances along a geodesic. -/
theorem geod_pos (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    {A B : List (Fin N)} {p : Fin N} (hg : IsXDPGeodesic M X (A ++ p :: B)) :
    IsDartPathFromTo M s (dartTailVertex M p) A ∧
      IsDartPathFromTo M (dartTailVertex M p) t (p :: B) ∧
      X.dist s (dartTailVertex M p) = (((A.length : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
      X.dist s (dartHeadVertex M p) = ((((A.length + 1 : ℕ) : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨v, h1, h2⟩ := geod_split hB hs ht hg
  have hv : v = dartTailVertex M p := (h2.1.2.1 p (by simp)).symm
  subst hv
  refine ⟨h1.1, h2.1, h1.2, ?_⟩
  have hg' : IsXDPGeodesic M X ((A ++ [p]) ++ B) := by simpa using hg
  obtain ⟨w, h3, -⟩ := geod_split hB hs ht hg'
  have hw : w = dartHeadVertex M p := by
    have := h3.1.2.2.1 p (by simp)
    exact this.symm
  subst hw
  simpa using h3.2

theorem geod_pos_unique (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    {A A' B B' : List (Fin N)} {p q : Fin N} (hg : IsXDPGeodesic M X (A ++ p :: B))
    (hg' : IsXDPGeodesic M X (A' ++ q :: B')) (h : dartTailVertex M p = dartTailVertex M q) :
    A.length = A'.length := by
  have h1 := (geod_pos hB hs ht hg).2.2.1
  have h2 := (geod_pos hB hs ht hg').2.2.1
  rw [h] at h1
  exact dnat_inj (h1.symm.trans h2)

/-- Splicing: two geodesics through the same vertex exchange their continuations. -/
theorem geod_splice (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    {A A' B B' : List (Fin N)} {p q : Fin N} (hg : IsXDPGeodesic M X (A ++ p :: B))
    (hg' : IsXDPGeodesic M X (A' ++ q :: B')) (h : dartTailVertex M p = dartTailVertex M q) :
    IsXDPGeodesic M X (A ++ q :: B') := by
  have hl := geod_pos_unique hB hs ht hg hg' h
  obtain ⟨hA, -, -, -⟩ := geod_pos hB hs ht hg
  obtain ⟨-, hQ, -, -⟩ := geod_pos hB hs ht hg'
  rw [h] at hA
  rw [isXDPGeodesic_iff_dart hB hs ht] at hg' ⊢
  refine ⟨(isDartPathFromTo_append_iff s t A (q :: B')).mpr ⟨_, hA, hQ⟩, ?_⟩
  rw [hg'.2]
  simp [hl]

theorem vsList_chain_lt {f : MapVertex M → WithBot ℕ∞} :
    ∀ {L : List (Fin N)}, L.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d') →
      (∀ a ∈ L, f (dartTailVertex M a) < f (dartHeadVertex M a)) →
      ((vsList M L).map f).IsChain (· < ·)
  | [], _, _ => by simp [vsList]
  | [a], _, h => by
    simpa [vsList] using h a (by simp)
  | a :: b :: L, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have e : dartHeadVertex M a = dartTailVertex M b := (head_eq_tail_iff M a b).mp hc.1
    have ih := vsList_chain_lt hc.2 (fun x hx => h x (by simp [hx]))
    have hv : vsList M (a :: b :: L) = dartTailVertex M a :: vsList M (b :: L) := by
      simp [vsList, List.getLast?_cons_cons]
    have hb : vsList M (b :: L) = dartTailVertex M b :: (vsList M (b :: L)).tail := by
      simp [vsList]
    rw [hv, List.map_cons, hb, List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, by rw [hb, List.map_cons] at ih; exact ih⟩
    rw [← e]; exact h a (by simp)

theorem geod_isSSPath (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    {P : List (Fin N)} (hg : IsXDPGeodesic M X P) : IsSSPath M P := by
  have hg' := (isXDPGeodesic_iff_dart hB hs ht).mp hg
  refine ⟨s, t, hs, ht, hg'.1, hg'.1.1, ?_⟩
  have hlt : ∀ a ∈ P, X.dist s (dartTailVertex M a) < X.dist s (dartHeadVertex M a) := by
    intro a ha
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
    obtain ⟨-, -, h1, h2⟩ := geod_pos hB hs ht hg
    rw [h1, h2]
    exact WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self _)
  have hch := vsList_chain_lt (f := X.dist s) hg'.1.1.2 hlt
  have hp : ((vsList M P).map (X.dist s)).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hch
  exact List.Nodup.of_map _ hp.nodup

end CutGlue

end BipolarBusemann

end
