module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreChain

/-!
# Rigidity core (packet RIGID-CORE), part 2: the outer arcs are transported (`SegArcCore`, two-walk part)

* `ArcFacts left X ζ`: the single-walk facts about the outer arcs `B` of the slices on a side of `P_m`, at late
  stages: the arcs of consecutive slices follow each other on the outer face of the side restriction, starting
  from the root dart (`ArcR`, `ArcL`).
* `SegArcCoreOn Good left X`: the statement `SegArcCore left X` with the good set `SliceGood3 left X` replaced
  by `Good` (`segArcCore_iff`: `SegArcCore left X` is `SegArcCoreOn (SliceGood3 left X) left X`).
* `segArcCoreOn_arcFacts`: **the arc core holds on the walks satisfying `SliceGood3` and `ArcFacts`**.  The
  proof is the induction along the slices of the side: the arc of the first slice is found from the root dart,
  the arc of the next slice from the arc of the previous one (`arcR_transport`, `arcL_transport`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The single-walk facts about the outer arcs of the slices on the two sides of every `P_m`. -/
def ArcFacts (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  ∀ (m : ℤ) (pm : ℕ → ℕ), qGeod left X ζ m = some pm →
    (∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ), m + 1 ≤ k → qGeod left X ζ (k - 1) = some p →
      qGeod left X ζ k = some q → coalescence? p q = some θ →
      ∀ᶠ K in atTop, ∀ (x x' : ℕ) (B : List ℕ) (hc : ℕ → ZMod 2), SliceLate X ζ p q θ x x' K B hc →
        (k = m + 1 → ArcR (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) false) (2 * pm 0) B) ∧
        (m + 1 < k → ∀ (p0 : ℕ → ℕ) (θ0 : ℕ × ℕ) (x0 x0' : ℕ) (B0 : List ℕ) (hc0 : ℕ → ZMod 2),
          qGeod left X ζ (k - 2) = some p0 → coalescence? p0 p = some θ0 →
          SliceLate X ζ p0 p θ0 x0 x0' K B0 hc0 → ∀ a, B0.head? = some a →
          ArcR (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) false) a B)) ∧
    (∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ), k ≤ m → qGeod left X ζ (k - 1) = some p →
      qGeod left X ζ k = some q → coalescence? p q = some θ →
      ∀ᶠ K in atTop, ∀ (x x' : ℕ) (B : List ℕ) (hc : ℕ → ZMod 2), SliceLate X ζ p q θ x x' K B hc →
        (k = m → ArcL (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) (2 * pm 0 + 1) B) ∧
        (k < m → ∀ (q1 : ℕ → ℕ) (θ1 : ℕ × ℕ) (x0 x0' : ℕ) (B1 : List ℕ) (hc1 : ℕ → ZMod 2),
          qGeod left X ζ (k + 1) = some q1 → coalescence? q q1 = some θ1 →
          SliceLate X ζ q q1 θ1 x0 x0' K B1 hc1 → ∀ a, B1.getLast? = some a →
          ArcL (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) a B))

/-- `SegArcCore` relative to a good set. -/
def SegArcCoreOn (Good : (ℕ → Step) → Prop) (left : Bool) (X : XDPKind) : Prop :=
  ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' →
      ∀ (side : Bool) (m m' k k' : ℤ) (pm pm' p q p' q' : ℕ → ℕ) (θ θ' : ℕ × ℕ),
      (if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d) →
      qGeod left X ζ m = some pm → qGeod left X ζ' m' = some pm' →
      qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
      qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' →
      coalescence? p' q' = some θ' →
      qSideMap left X side ζ m = qSideMap left X side ζ' m' →
      ∀ r : ℕ, ∃ R₀, r + 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
        RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
          (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
          f (2 * pm 0) = 2 * pm' 0 →
        ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
          SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
          ∀ d, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R d →
            ((d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B'))

theorem segArcCore_iff (left : Bool) (X : XDPKind) :
    SegArcCore left X ↔ SegArcCoreOn (SliceGood3 left X) left X := Iff.rfl

/-- The darts of the outer arc of a slice on a side of `P_m`, and their reverses, lie in a ball of the side. -/
theorem arc_reach {left : Bool} {X : XDPKind} {ζ : ℕ → Step} (hg : SliceGood3 left X ζ) {m k : ℤ}
    {pm p q : ℕ → ℕ} {θ : ℕ × ℕ} {side : Bool} (hpm : qGeod left X ζ m = some pm)
    (hp : qGeod left X ζ (k - 1) = some p) (hq : qGeod left X ζ k = some q)
    (hθ : coalescence? p q = some θ) (hmk : if side then k ≤ m else m ≤ k - 1) :
    ∃ r, ∀ᶠ K in atTop, ∀ (x x' : ℕ) (B : List ℕ) (hc : ℕ → ZMod 2), SliceLate X ζ p q θ x x' K B hc →
      ∀ b ∈ B, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) (r + 1) b ∧
        SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) (r + 1) (b ^^^ 1) := by
  obtain ⟨r, hr⟩ := (hg.1.2 m k pm p q θ side hpm hp hq hθ hmk).2
  refine ⟨r, ?_⟩
  filter_upwards [hr] with K hK x x' B hc L b hb
  have hbD := L.walk_mem_D b (mem_sliceWalk.mpr (Or.inr (Or.inr hb)))
  obtain ⟨d, hd, hde⟩ := hK _ hbD
  rcases dart_div_eq (a := b) (b := d) hde.symm with h | h
  · rw [h]; exact ⟨sideReachId_mono hd (by omega), sideReachId_inv hd⟩
  · rw [h, xor1_xor1]; exact ⟨sideReachId_inv hd, sideReachId_mono hd (by omega)⟩

theorem restrPartIso_root_reach {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) : SideReachId s D X ρ R ρ := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  exact sideReachId_mono (SideReachId.root K) (Nat.zero_le _)

/-- From `B' = B.map f` to the membership form of the arc core. -/
theorem arc_mem_iff_of_map {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) {B B' : List ℕ} (e : B' = B.map f)
    (hBR : ∀ b ∈ B, SideReachId s D X ρ R b) {d : ℕ} (hd : SideReachId s D X ρ R d) :
    (d ∈ B ↔ f d ∈ B') ∧ (d ^^^ 1 ∈ B ↔ f d ^^^ 1 ∈ B') := by
  subst e
  refine ⟨⟨fun h => List.mem_map_of_mem h, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, hb, hbd⟩ := List.mem_map.1 h
    rw [← restrPartIso_inj_keep hf (keepId_of_reach (hBR b hb)) (keepId_of_reach hd) hbd]
    exact hb
  · rw [← restrPartIso_map_xor hf hd]
    exact List.mem_map_of_mem h
  · obtain ⟨b, hb, hbd⟩ := List.mem_map.1 h
    rw [← restrPartIso_map_xor hf hd] at hbd
    rw [← restrPartIso_inj_keep hf (keepId_of_reach (hBR b hb)) (keepId_xor (keepId_of_reach hd)) hbd]
    exact hb

/-- **The arcs on the right side correspond**, by induction on the distance to `P_m`. -/
theorem arcR_claim {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (hg : SliceGood3 left X ζ)
    (hg' : SliceGood3 left X ζ') (ha : ArcFacts left X ζ) (ha' : ArcFacts left X ζ') {m m' : ℤ}
    {pm pm' : ℕ → ℕ} (hpm : qGeod left X ζ m = some pm) (hpm' : qGeod left X ζ' m' = some pm') :
    ∀ (d : ℕ) (k k' : ℤ), k = m + 1 + d → k' = m' + 1 + d →
    ∀ (p q : ℕ → ℕ) (θ : ℕ × ℕ) (p' q' : ℕ → ℕ) (θ' : ℕ × ℕ),
    qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
    qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' →
    coalescence? p' q' = some θ' →
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) false) ∅
        (SideEdgesHalf ζ' (Set.range pm') false) ∅ (2 * pm 0) (2 * pm' 0) f →
      ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
        SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
        B' = B.map f := by
  intro d
  induction d with
  | zero =>
    intro k k' hk hk' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
    simp only [Nat.cast_zero, add_zero] at hk hk'
    obtain ⟨r, hr⟩ := arc_reach hg (side := false) hpm hp hq hθ
      (by simp only [Bool.false_eq_true, ite_false]; omega)
    have hF := (ha m pm hpm).1 k p q θ (by omega) hp hq hθ
    have hF' := (ha' m' pm' hpm').1 k' p' q' θ' (by omega) hp' hq' hθ'
    refine ⟨r + 1, fun R hR => ?_⟩
    filter_upwards [hr, hF] with K hrK hFK
    filter_upwards [hF'] with K' hFK' f hf x1 x1' x2 x2' B B' hc hc' L L'
    have hs := restrSpec_of_restrPartIso hf
    have A := (hFK _ _ _ _ L).1 hk
    have A' := (hFK' _ _ _ _ L').1 hk'
    rw [← hs.root] at A'
    exact arcR_transport hs A A' (restrPartIso_root_reach hf)
      (fun b hb => sideReachId_mono (hrK _ _ _ _ L b hb).1 hR)
  | succ d ih =>
    intro k k' hk hk' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
    push_cast at hk hk'
    obtain ⟨p0, q0, θ0, hp0, hq0, hθ0, -⟩ := sliceG_unfold hg.1.1 (k - 1)
    obtain ⟨p0', q0', θ0', hp0', hq0', hθ0', -⟩ := sliceG_unfold hg'.1.1 (k' - 1)
    obtain rfl : q0 = p := Option.some.inj (hq0.symm.trans hp)
    obtain rfl : q0' = p' := Option.some.inj (hq0'.symm.trans hp')
    obtain ⟨R1, hR1⟩ := ih (k - 1) (k' - 1) (by omega) (by omega) p0 q0 θ0 p0' q0' θ0' hp0 hq0 hθ0
      hp0' hq0' hθ0'
    obtain ⟨r, hr⟩ := arc_reach hg (side := false) hpm hp hq hθ
      (by simp only [Bool.false_eq_true, ite_false]; omega)
    obtain ⟨r0, hr0⟩ := arc_reach hg (side := false) hpm hp0 hq0 hθ0
      (by simp only [Bool.false_eq_true, ite_false]; omega)
    obtain ⟨y, y', hfr⟩ := hg.2 (k - 1) p0 q0 θ0 hp0 hq0 hθ0
    obtain ⟨z, z', hfr'⟩ := hg'.2 (k' - 1) p0' q0' θ0' hp0' hq0' hθ0'
    have hF := (ha m pm hpm).1 k q0 q θ (by omega) hp hq hθ
    have hF' := (ha' m' pm' hpm').1 k' q0' q' θ' (by omega) hp' hq' hθ'
    refine ⟨max R1 (max (r + 1) (r0 + 1)), fun R hR => ?_⟩
    filter_upwards [hR1 R (by omega), hr, hr0, hfr, hF] with K h1 hrK hr0K hfrK hFK
    filter_upwards [h1, hfr', hF'] with K' h1' hfrK' hFK' f hf x1 x1' x2 x2' B B' hc hc' L L'
    have hs := restrSpec_of_restrPartIso hf
    obtain ⟨B0, hc0, L0, -⟩ := hfrK
    obtain ⟨B0', hc0', L0', -⟩ := hfrK'
    have e0 : B0' = B0.map f := h1' f hf _ _ _ _ B0 B0' hc0 hc0' L0 L0'
    obtain ⟨a, T, rfl⟩ := List.exists_cons_of_ne_nil L0.F.ne
    subst e0
    have hk2 : qGeod left X ζ (k - 2) = some p0 := by
      rw [show k - 2 = k - 1 - 1 by ring]; exact hp0
    have hk2' : qGeod left X ζ' (k' - 2) = some p0' := by
      rw [show k' - 2 = k' - 1 - 1 by ring]; exact hp0'
    have A := (hFK _ _ _ _ L).2 (by omega) p0 θ0 y y' _ hc0 hk2 hθ0 L0 a rfl
    have A' := (hFK' _ _ _ _ L').2 (by omega) p0' θ0' z z' _ hc0' hk2' hθ0' L0' (f a) rfl
    exact arcR_transport hs A A'
      (sideReachId_mono (hr0K _ _ _ _ L0 a (List.mem_cons_self)).1 (by omega))
      (fun b hb => sideReachId_mono (hrK _ _ _ _ L b hb).1 (by omega))

/-- **The arcs on the left side correspond**, by induction on the distance to `P_m`. -/
theorem arcL_claim {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (hg : SliceGood3 left X ζ)
    (hg' : SliceGood3 left X ζ') (ha : ArcFacts left X ζ) (ha' : ArcFacts left X ζ') {m m' : ℤ}
    {pm pm' : ℕ → ℕ} (hpm : qGeod left X ζ m = some pm) (hpm' : qGeod left X ζ' m' = some pm') :
    ∀ (d : ℕ) (k k' : ℤ), k = m - d → k' = m' - d →
    ∀ (p q : ℕ → ℕ) (θ : ℕ × ℕ) (p' q' : ℕ → ℕ) (θ' : ℕ × ℕ),
    qGeod left X ζ (k - 1) = some p → qGeod left X ζ k = some q → coalescence? p q = some θ →
    qGeod left X ζ' (k' - 1) = some p' → qGeod left X ζ' k' = some q' →
    coalescence? p' q' = some θ' →
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) true) ∅
        (SideEdgesHalf ζ' (Set.range pm') true) ∅ (2 * pm 0) (2 * pm' 0) f →
      ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
        SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
        B' = B.map f := by
  intro d
  induction d with
  | zero =>
    intro k k' hk hk' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
    simp only [Nat.cast_zero, sub_zero] at hk hk'
    obtain ⟨r, hr⟩ := arc_reach hg (side := true) hpm hp hq hθ (by simp only [ite_true]; omega)
    have hF := (ha m pm hpm).2 k p q θ (by omega) hp hq hθ
    have hF' := (ha' m' pm' hpm').2 k' p' q' θ' (by omega) hp' hq' hθ'
    refine ⟨r + 1, fun R hR => ?_⟩
    filter_upwards [hr, hF] with K hrK hFK
    filter_upwards [hF'] with K' hFK' f hf x1 x1' x2 x2' B B' hc hc' L L'
    have hs := restrSpec_of_restrPartIso hf
    have A := (hFK _ _ _ _ L).1 hk
    have A' := (hFK' _ _ _ _ L').1 hk'
    have hroot : SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) ∅ (2 * pm 0) R
        (2 * pm 0 + 1) := by
      have h1 := sideReachId_inv (restrPartIso_root_reach (restrPartIso_mono (R₀ := 0) (Nat.zero_le _) hf))
      rw [xor1_even] at h1
      exact sideReachId_mono h1 (by omega)
    have e1 : f (2 * pm 0 + 1) = 2 * pm' 0 + 1 := by
      have := hs.inv _ (restrPartIso_root_reach hf)
      rw [xor1_even, hs.root, xor1_even] at this
      exact this
    rw [← e1] at A'
    obtain ⟨N, N', A0, A0', K0, K0', ι, hι, hfι⟩ := hf
    exact arcL_transport K0' hs A A' hroot
      (fun b hb => ⟨sideReachId_mono (hrK _ _ _ _ L b hb).1 hR,
        sideReachId_mono (hrK _ _ _ _ L b hb).2 hR⟩)
  | succ d ih =>
    intro k k' hk hk' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
    push_cast at hk hk'
    obtain ⟨p1, q1, θ1, hp1, hq1, hθ1, -⟩ := sliceG_unfold hg.1.1 (k + 1)
    obtain ⟨p1', q1', θ1', hp1', hq1', hθ1', -⟩ := sliceG_unfold hg'.1.1 (k' + 1)
    rw [show k + 1 - 1 = k by ring] at hp1
    rw [show k' + 1 - 1 = k' by ring] at hp1'
    obtain rfl : p1 = q := Option.some.inj (hp1.symm.trans hq)
    obtain rfl : p1' = q' := Option.some.inj (hp1'.symm.trans hq')
    have hp1b : qGeod left X ζ (k + 1 - 1) = some p1 := by
      rw [show k + 1 - 1 = k by ring]; exact hq
    have hp1b' : qGeod left X ζ' (k' + 1 - 1) = some p1' := by
      rw [show k' + 1 - 1 = k' by ring]; exact hq'
    obtain ⟨R1, hR1⟩ := ih (k + 1) (k' + 1) (by omega) (by omega) p1 q1 θ1 p1' q1' θ1' hp1b hq1 hθ1
      hp1b' hq1' hθ1'
    obtain ⟨r, hr⟩ := arc_reach hg (side := true) hpm hp hq hθ (by simp only [ite_true]; omega)
    obtain ⟨r0, hr0⟩ := arc_reach hg (side := true) hpm hp1b hq1 hθ1 (by simp only [ite_true]; omega)
    obtain ⟨y, y', hfr⟩ := hg.2 (k + 1) p1 q1 θ1 hp1b hq1 hθ1
    obtain ⟨z, z', hfr'⟩ := hg'.2 (k' + 1) p1' q1' θ1' hp1b' hq1' hθ1'
    have hF := (ha m pm hpm).2 k p p1 θ (by omega) hp hq hθ
    have hF' := (ha' m' pm' hpm').2 k' p' p1' θ' (by omega) hp' hq' hθ'
    refine ⟨max R1 (max (r + 1) (r0 + 1)), fun R hR => ?_⟩
    filter_upwards [hR1 R (by omega), hr, hr0, hfr, hF] with K h1 hrK hr0K hfrK hFK
    filter_upwards [h1, hfr', hF'] with K' h1' hfrK' hFK' f hf x1 x1' x2 x2' B B' hc hc' L L'
    have hs := restrSpec_of_restrPartIso hf
    obtain ⟨B1, hc1, L1, -⟩ := hfrK
    obtain ⟨B1', hc1', L1', -⟩ := hfrK'
    have e0 : B1' = B1.map f := h1' f hf _ _ _ _ B1 B1' hc1 hc1' L1 L1'
    subst e0
    have hl : B1.getLast? = some (B1.getLast L1.F.ne) := List.getLast?_eq_some_getLast L1.F.ne
    have hl' : (B1.map f).getLast? = some (f (B1.getLast L1.F.ne)) := by
      rw [List.getLast?_map, hl]; rfl
    have A := (hFK _ _ _ _ L).2 (by omega) q1 θ1 y y' _ hc1 hq1 hθ1 L1 _ hl
    have A' := (hFK' _ _ _ _ L').2 (by omega) q1' θ1' z z' _ hc1' hq1' hθ1' L1' _ hl'
    obtain ⟨N, N', A0, A0', K0, K0', ι, hι, hfι⟩ := hf
    exact arcL_transport K0' hs A A'
      (sideReachId_mono (hr0K _ _ _ _ L1 _ (List.getLast_mem _)).1 (by omega))
      (fun b hb => ⟨sideReachId_mono (hrK _ _ _ _ L b hb).1 (by omega),
        sideReachId_mono (hrK _ _ _ _ L b hb).2 (by omega)⟩)

/-- **The arc core on the walks satisfying `SliceGood3` and `ArcFacts`.** -/
theorem segArcCoreOn_arcFacts (left : Bool) (X : XDPKind) :
    SegArcCoreOn (fun ζ => SliceGood3 left X ζ ∧ ArcFacts left X ζ) left X := by
  intro ζ ζ' hG hG' side m m' k k' pm pm' p q p' q' θ θ' hkk hpm hpm' hp hq hθ hp' hq' hθ' hs r
  obtain ⟨hg, ha⟩ := hG
  obtain ⟨hg', ha'⟩ := hG'
  obtain ⟨hmk, -⟩ := side_index_le hkk
  obtain ⟨r1, hr1⟩ := arc_reach hg hpm hp hq hθ hmk
  have claim : ∃ R₀, ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
        (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
      ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
        SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
        B' = B.map f := by
    cases side
    · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
      exact arcR_claim hg hg' ha ha' hpm hpm' d k k' hd hd' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
    · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m - d ∧ k' = m' - d)
      exact arcL_claim hg hg' ha ha' hpm hpm' d k k' hd hd' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
  obtain ⟨R0, hR0⟩ := claim
  refine ⟨max R0 (max (r + 1) (r1 + 1)), by omega, fun R hR => ?_⟩
  filter_upwards [hR0 R (by omega), hr1] with K hK hrK
  filter_upwards [hK] with K' hK' f hf _ x1 x1' x2 x2' B B' hc hc' L L' d hd
  exact arc_mem_iff_of_map hf (hK' f hf x1 x1' x2 x2' B B' hc hc' L L')
    (fun b hb => sideReachId_mono (hrK _ _ _ _ L b hb).1 (by omega)) hd

end BipolarBusemann.Internal.Section4

end
