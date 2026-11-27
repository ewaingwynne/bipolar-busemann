module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodMain

/-!
# The greedy characterisation of the barrier-extreme geodesics (packet G3, part 4)

The barrier-leftmost XDP geodesic from `x` is the greedy path: at every vertex it takes, among the
out-edges that start an XDP geodesic from `x` to the sink, the first one in the scan of the
rotation system that starts at the reverse of the previous dart (`IsGreedy`, `c = false`).  The
barrier-rightmost geodesic takes the last one (`c = true`).  The scan is the one used by
`CutGlue.keyAux`; the scan reference at `x` is the reverse of the last dart of the extension
`Lx` (at the source, the dart `a₀` of `SrcRef`).

* `isBarrierLeftmost_iff_greedy`, `isBarrierRightmost_iff_greedy`: the equivalence;
* `isGreedy_unique`: there is at most one greedy path.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The dart `q` starts an XDP geodesic from `x` to `t` (it is a "good" out-edge). -/
def IsGood (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (x t : MapVertex M) (q : Fin N) :
    Prop :=
  ∃ A B : List (Fin N), A ++ q :: B ∈ GeodTo M X x t

/-- The dart `p` is preferred to `q` in the scan from `ref`: earlier for `c = false` (leftmost),
later for `c = true` (rightmost). -/
def Pref (M : DirectedMapWithMissing (Fin N)) (c : Bool) (ref p q : Fin N) : Prop :=
  if c then scanIdx M.toCombinatorialMap.rot⁻¹ ref q < scanIdx M.toCombinatorialMap.rot⁻¹ ref p
  else scanIdx M.toCombinatorialMap.rot⁻¹ ref p < scanIdx M.toCombinatorialMap.rot⁻¹ ref q

/-- `g` is a greedy path: an XDP geodesic from `x` to `t` that at each of its darts `p` is
preferred (in the scan from the previous dart of `Lx ++ g`) to every other good dart `q` at the
same vertex. -/
def IsGreedy (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (x t : MapVertex M)
    (Lx : List (Fin N)) (a₀ : Fin N) (c : Bool) (g : List (Fin N)) : Prop :=
  IsDartGeodesic M X x t g ∧
    ∀ (A : List (Fin N)) (p : Fin N) (B : List (Fin N)), g = A ++ p :: B →
      ∀ q, IsGood M X x t q → dartTailVertex M q = dartTailVertex M p → q ≠ p →
        Pref M c (nextRef M a₀ (Lx ++ A)) p q

section Greedy

variable {s x t : MapVertex M} {Lx : List (Fin N)}

theorem pref_antisymm {c : Bool} {ref p q : Fin N}
    (h1 : Pref M c ref p q) (h2 : Pref M c ref q p) : False := by
  unfold Pref at h1 h2
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega

/-- The extreme member of the extended geodesic family is greedy. -/
theorem greedy_of_extreme (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    (c : Bool) {g : List (Fin N)} (hg : IsDartGeodesic M X x t g)
    (hext : ∀ k, IsDartGeodesic M X x t k → ∀ d ∈ Lx ++ k, d ∈ SideDarts M (Lx ++ g) c) :
    IsGreedy M X x t Lx a₀ c g := by
  refine ⟨hg, ?_⟩
  intro A p B hge q ⟨A', B', hq⟩ htail hqp
  have hPss : IsSSPath M (Lx ++ g) :=
    isSSPath_of_dartPathFromTo hB hs ht
      ((isDartPathFromTo_append_iff s t Lx g).mpr ⟨x, hLx, hg.1⟩)
  obtain ⟨side, s', t', hC⟩ := exists_cutSetup hB hPss
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
  have hss : s' = s := (hs₀ s' hC.src).trans (hs₀ s hs).symm
  subst hss
  have hPe : Lx ++ g = (Lx ++ A) ++ p :: B := by rw [hge]; simp
  have hr := hC.isRef_nextRef (a₀ := a₀) hPe
  have hpP : p ∈ Lx ++ g := by rw [hPe]; simp
  have hqt : M.tail q := (hq.1.1.1 q (by simp)).2
  have hqP : q ∉ Lx ++ g := fun h' => hqp (hC.tail_inj h' hpP htail)
  have hqmem : q ∈ SideDarts M (Lx ++ g) c :=
    hext _ hq q (by simp)
  have hside := side_eq_of_mem_sideDarts hC c hqP hqt hqmem
  have lc := hC.local_colour ha₀ hpP hr hqt htail hqp
  have hne := scan_ne hC ha₀ hr htail hqp
  unfold Pref
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : ¬ scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ (Lx ++ A)) q <
        scanIdx M.toCombinatorialMap.rot⁻¹ (nextRef M a₀ (Lx ++ A)) p := fun h => by
      have := lc.mpr h; rw [hside] at this; exact absurd this (by decide)
    omega
  · simp only [↓reduceIte]
    exact lc.mp hside

/-- A greedy path is determined by `(x, Lx, c)`. -/
theorem isGreedy_unique (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    (c : Bool) {g g' : List (Fin N)} (hg : IsGreedy M X x t Lx a₀ c g)
    (hg' : IsGreedy M X x t Lx a₀ c g') : g = g' := by
  by_contra hne
  have hlen : g.length = g'.length := dnat_inj (hg.1.2.symm.trans hg'.1.2)
  obtain ⟨A, p, p', B, B', hge, hge', hpp⟩ := exists_divergence hlen hne
  have mk : ∀ {k : List (Fin N)}, IsDartGeodesic M X x t k →
      IsSSPath M (Lx ++ k) := fun hk =>
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx _).mpr ⟨x, hLx, hk.1⟩)
  obtain ⟨side, s1, t1, hC⟩ := exists_cutSetup hB (mk hg.1)
  obtain ⟨side', s2, t2, hC'⟩ := exists_cutSetup hB (mk hg'.1)
  obtain ⟨s₀, -, hs₀⟩ := hB.exists_source
  have hss : s1 = s := (hs₀ s1 hC.src).trans (hs₀ s hs).symm
  have hss' : s2 = s := (hs₀ s2 hC'.src).trans (hs₀ s hs).symm
  subst hss hss'
  have hPe : Lx ++ g = (Lx ++ A) ++ p :: B := by rw [hge]; simp
  have hPe' : Lx ++ g' = (Lx ++ A) ++ p' :: B' := by rw [hge']; simp
  have hr := hC.isRef_nextRef (a₀ := a₀) hPe
  have hr' := hC'.isRef_nextRef (a₀ := a₀) hPe'
  have htail : dartTailVertex M p = dartTailVertex M p' :=
    (hC.isRef_tail ha₀ hr).symm.trans (hC'.isRef_tail ha₀ hr')
  have hgood : IsGood M X x t p := ⟨A, B, by rw [← hge]; exact hg.1⟩
  have hgood' : IsGood M X x t p' := ⟨A, B', by rw [← hge']; exact hg'.1⟩
  have h1 := hg.2 A p B hge p' hgood' htail.symm (Ne.symm hpp)
  have h2 := hg'.2 A p' B' hge' p hgood htail hpp
  exact pref_antisymm h1 h2

/-- **S36.6, greedy characterisation (leftmost).**  The barrier-leftmost XDP geodesic from `x` is
exactly the greedy path that takes the scan-first good out-edge at every vertex. -/
theorem isBarrierLeftmost_iff_greedy (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    {R : List (Fin N)} (hR : IsRightmostDirected M x t Lx R) {g : List (Fin N)} :
    IsBarrierLeftmost M X x t Lx R g ↔ IsGreedy M X x t Lx a₀ false g := by
  constructor
  · rintro ⟨hg, hext⟩
    exact greedy_of_extreme hB X hs ht hLx ha₀ false hg fun k hk d hd => (hext k hk d hd).1
  · intro hg
    obtain ⟨g', hg', hext'⟩ := exists_leftmost_geod hB X hs ht hLx
    have e := isGreedy_unique hB X hs ht hLx ha₀ false hg
      (greedy_of_extreme hB X hs ht hLx ha₀ false hg' hext')
    subst e
    exact ⟨hg', fun k hk d hd => ⟨hext' k hk d hd, hR.2 k hk.1 d hd⟩⟩

/-- **S36.6, greedy characterisation (rightmost).** -/
theorem isBarrierRightmost_iff_greedy (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀)
    {R : List (Fin N)} (hR : IsLeftmostDirected M x t Lx R) {g : List (Fin N)} :
    IsBarrierRightmost M X x t Lx R g ↔ IsGreedy M X x t Lx a₀ true g := by
  constructor
  · rintro ⟨hg, hext⟩
    exact greedy_of_extreme hB X hs ht hLx ha₀ true hg fun k hk d hd => (hext k hk d hd).1
  · intro hg
    obtain ⟨g', hg', hext'⟩ := exists_rightmost_geod hB X hs ht hLx
    have e := isGreedy_unique hB X hs ht hLx ha₀ true hg
      (greedy_of_extreme hB X hs ht hLx ha₀ true hg' hext')
    subst e
    exact ⟨hg', fun k hk d hd => ⟨hext' k hk d hd, hR.2 k hk.1 d hd⟩⟩

/-- Existence and uniqueness of the greedy path (leftmost). -/
theorem exists_unique_greedyLeft (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀) :
    ∃! g, IsGreedy M X x t Lx a₀ false g := by
  obtain ⟨g, hg, hext⟩ := exists_leftmost_geod hB X hs ht hLx
  exact ⟨g, greedy_of_extreme hB X hs ht hLx ha₀ false hg hext,
    fun g' hg' => isGreedy_unique hB X hs ht hLx ha₀ false hg' (greedy_of_extreme hB X hs ht hLx ha₀ false hg hext)⟩

theorem exists_unique_greedyRight (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hLx : IsDartPathFromTo M s x Lx) {a₀ : Fin N} (ha₀ : SrcRef M s a₀) :
    ∃! g, IsGreedy M X x t Lx a₀ true g := by
  obtain ⟨g, hg, hext⟩ := exists_rightmost_geod hB X hs ht hLx
  exact ⟨g, greedy_of_extreme hB X hs ht hLx ha₀ true hg hext,
    fun g' hg' => isGreedy_unique hB X hs ht hLx ha₀ true hg' (greedy_of_extreme hB X hs ht hLx ha₀ true hg hext)⟩

end Greedy

end FinGeod

end BipolarBusemann

end
