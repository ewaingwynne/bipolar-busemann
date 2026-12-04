module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceTransportCut

/-!
# Slice transport (packet TR2), part 2: `hSegU` from the transport of the geodesic prefixes and of the arc

`SegTransportU left X` is the hypothesis `hSegU` of `slices_determined_of_segTransportU`.

`SegPrefixCore left X` is the same statement with clauses (a) (segments) and (b) (root) replaced by the
residual core of the geodesic transport: the coalescence indices agree and the partial isomorphism maps the
first darts `2 p t`, `2 q t` of the two geodesics before their coalescence onto the corresponding darts.
`segTransportU_of_prefixCore` derives (a) and (b) from it (bookkeeping: injectivity of the isomorphism on
the keep set, reversal of darts); the arc clause (c) is carried along unchanged.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The hypothesis `hSegU` of `slices_determined_of_segTransportU`. -/
def SegTransportU (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        (∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
          (segSet p q θ (d / 2) ↔ segSet p' q' θ' (f d / 2))) ∧
        f (2 * p 0) = 2 * p' 0 ∧
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))

/-- `SegTransportU` with clauses (a), (b) replaced by the transport of the geodesic prefixes. -/
def SegPrefixCore (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, SliceGood3 left X ζ → SliceGood3 left X ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' → coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R, r + 1 ≤ R ∧ ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f → f (2 * pm 0) = 2 * pm' 0 →
        (θ' = θ ∧ (∀ t < θ.1, f (2 * p t) = 2 * p' t) ∧ (∀ t < θ.2, f (2 * q t) = 2 * q' t)) ∧
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))

/-- From a dart `d` with `d / 2 = e` in the reach `r`, the dart `2 e` is in the reach `R ≥ r + 1`. -/
theorem sideReachId_even_of_half {s : KState} {D X : Set ℕ} {ρ r R d e : ℕ}
    (h : SideReachId s D X ρ r d) (he : d / 2 = e) (hR : r + 1 ≤ R) :
    SideReachId s D X ρ R (2 * e) := by
  rcases dart_div_eq (a := d) (b := 2 * e) (by omega) with h' | h'
  · rw [← h']; exact sideReachId_mono h (by omega)
  · have := sideReachId_inv h
    rw [h', xor1_xor1] at this
    exact sideReachId_mono this hR

/-- One chain of edges: the transport of the first darts gives the transport of the edge set. -/
theorem chain_iff_of_prefix {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) {g g' : ℕ → ℕ} {n : ℕ}
    (hr : ∀ t < n, SideReachId s D X ρ R (2 * g t)) (hfg : ∀ t < n, f (2 * g t) = 2 * g' t)
    {d : ℕ} (hd : SideReachId s D X ρ R d) :
    ((∃ t < n, g t = d / 2) ↔ ∃ t < n, g' t = f d / 2) := by
  constructor
  · rintro ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    rcases dart_div_eq (a := d) (b := 2 * g t) (by omega) with h | h
    · rw [h, hfg t ht]; omega
    · have h1 : f d = f (2 * g t) ^^^ 1 := by
        rw [← restrPartIso_map_xor hf (hr t ht), ← h]
      rw [h1, hfg t ht, xor1_even]; omega
  · rintro ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    rcases dart_div_eq (a := f d) (b := 2 * g' t) (by omega) with h | h
    · have := restrPartIso_inj_keep hf (keepId_of_reach hd) (keepId_of_reach (hr t ht)) (by rw [h, hfg t ht])
      rw [this]; omega
    · have h2 : f d = f (2 * g t ^^^ 1) := by
        rw [restrPartIso_map_xor hf (hr t ht), hfg t ht, h]
      have := restrPartIso_inj_keep hf (keepId_of_reach hd) (keepId_xor (keepId_of_reach (hr t ht))) h2
      rw [this, xor1_even]; omega

/-- **`hSegU` from the transport of the geodesic prefixes and of the outer arc.** -/
theorem segTransportU_of_prefixCore {left : Bool} {X : XDPKind} (hCore : SegPrefixCore left X) :
    SegTransportU left X := by
  intro ζ ζ' hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨hmk, hmk'⟩ := side_index_le hkk
  obtain ⟨r₁, hr₁⟩ := (hg.1.2 m k pm p q θ side hpm hp hq hθ hmk).2
  obtain ⟨R, hR, hev⟩ := hCore hg hg' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq'
    hθ' hs (max r r₁)
  have hR1 : r₁ + 1 ≤ R := le_trans (by omega) hR
  refine ⟨R, le_trans (by omega) hR, ?_⟩
  obtain ⟨x1, x1', hfr⟩ := hg.2 k p q θ hp hq hθ
  filter_upwards [hev, hr₁, hfr] with K hK hrK hfK
  obtain ⟨B0, hc0, L0, -⟩ := hfK
  have hpos : 1 ≤ θ.1 := L0.hpos
  filter_upwards [hK] with K' hK' f hf hf0
  obtain ⟨⟨hθθ, hpf, hqf⟩, harc⟩ := hK' f hf hf0
  subst hθθ
  have hrp : ∀ t < θ'.1, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R
      (2 * p t) := by
    intro t ht
    obtain ⟨d, hd, hde⟩ := hrK (p t) (mem_sliceDSet_iff.2 (Or.inl (Or.inl ⟨t, ht, rfl⟩)))
    exact sideReachId_even_of_half hd hde hR1
  have hrq : ∀ t < θ'.2, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R
      (2 * q t) := by
    intro t ht
    obtain ⟨d, hd, hde⟩ := hrK (q t) (mem_sliceDSet_iff.2 (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
    exact sideReachId_even_of_half hd hde hR1
  refine ⟨fun d hd => ?_, hpf 0 hpos, harc⟩
  unfold segSet
  rw [chain_iff_of_prefix hf hrp hpf hd, chain_iff_of_prefix hf hrq hqf hd]

end BipolarBusemann.Internal.Section4

end
