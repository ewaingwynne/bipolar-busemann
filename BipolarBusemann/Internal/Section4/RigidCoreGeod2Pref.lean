module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Comp

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 7: the q-most geodesic prefix is transported

`LocalRuleAt left X ζ x P K t`: the local rule of `GeodFacts` at the stage `K` and the index `t`.

`prefix_core`: **the geodesic transport at one pair of stages.**  Let `f` be a `RestrPartIso` between stage
restrictions of two walks, with inverse `g`; let `P ⊆ D`, `P' ⊆ D'` be geodesics from `x`, `x'` satisfying the
local rule at the indices below `i`, `i'`, with `f (2 * P i) = 2 * P' i'`, and let the outer darts at `x` be
mapped to the outer darts at `x'`.  Then `i = i'` and `f (2 * P s) = 2 * P' s` for `s < i`.

Proof.  The images of the first `i` edges of `P`, followed by `P'` from `i'`, form a directed sequence from `x'`
ending on `P'`; comparing lengths in both walks gives `i = i'` (`geod_index_bound`), and both transported
sequences are infinite geodesics (`isInfGeodesic_splice`).  At the first index `t` where `f (2 * P t)` differs
from `2 * P' t`, the local rule in each walk says that the competitor does not leave into the sector on the
q-side; transporting one statement by `g`, the two contradict the cyclic dichotomy (`secD_cyc1`, `secD_cyc2`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The local rule of `GeodFacts` at the stage `K` and the index `t`. -/
def LocalRuleAt (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (P : ℕ → ℕ) (K t : ℕ) : Prop :=
  ∀ π : ℕ → ℕ, IsInfGeodesic X ζ x π → (∀ s < t, π s = P s) → π t ≠ P t →
    π t < (stageN ζ K).E.length →
    (left = true → ∀ T,
      ((t = 0 ∧ ∃ c ∈ (stageN ζ K).outerCycle, (stageN ζ K).en c = x ∧ T = c ^^^ 1) ∨
        (0 < t ∧ T = 2 * P (t - 1) + 1)) → NoSec (stageN ζ K) (2 * P t) T (2 * π t)) ∧
    (left = false → ∀ A0,
      ((t = 0 ∧ A0 ∈ (stageN ζ K).outerCycle ∧ (stageN ζ K).vt A0 = x) ∨
        (0 < t ∧ A0 = 2 * P (t - 1) + 1)) → NoSec (stageN ζ K) A0 (2 * P t) (2 * π t))

/-- **The geodesic transport at one pair of stages.** -/
theorem prefix_core {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} {K K' R : ℕ} {D D' : Set ℕ}
    {ρ ρ' : ℕ} {f g : ℕ → ℕ}
    (hf : RestrPartIso R (stageN ζ K) (stageN ζ' K') D ∅ D' ∅ ρ ρ' f)
    (hg : RestrPartIso R (stageN ζ' K') (stageN ζ K) D' ∅ D ∅ ρ' ρ g)
    (hgf : ∀ d, SideReachId (stageN ζ K) D ∅ ρ R d → g (f d) = d)
    (hfg : ∀ d', SideReachId (stageN ζ' K') D' ∅ ρ' R d' → f (g d') = d')
    {x x' : ℕ} {P P' : ℕ → ℕ} (hP : IsInfGeodesic X ζ x P) (hP' : IsInfGeodesic X ζ' x' P')
    (hD : ∀ s, P s ∈ D) (hD' : ∀ s, P' s ∈ D') {i i' R0 : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i')
    (hR : R0 + i + 1 ≤ R) (hR' : R0 + i' + 1 ≤ R)
    (hst : ∀ s ≤ i, P s < (stageN ζ K).E.length)
    (hpr : ∀ s < i, ((stageN ζ K).edge (P s)).missing = false)
    (hst' : ∀ s ≤ i', P' s < (stageN ζ' K').E.length)
    (hpr' : ∀ s < i', ((stageN ζ' K').edge (P' s)).missing = false)
    (hv0 : SideReachId (stageN ζ K) D ∅ ρ R0 (2 * P i)) (hfv0 : f (2 * P i) = 2 * P' i')
    (hv0' : SideReachId (stageN ζ' K') D' ∅ ρ' R0 (2 * P' i'))
    (hLR : ∀ t < i, LocalRuleAt left X ζ x P K t)
    (hLR' : ∀ t < i', LocalRuleAt left X ζ' x' P' K' t)
    {c wd : ℕ} (hc : c ∈ (stageN ζ K).outerCycle) (hcen : (stageN ζ K).en c = x)
    (hcR : SideReachId (stageN ζ K) D ∅ ρ R c ∧ SideReachId (stageN ζ K) D ∅ ρ R (c ^^^ 1))
    (hc' : f c ∈ (stageN ζ' K').outerCycle) (hcen' : (stageN ζ' K').en (f c) = x')
    (hw : wd ∈ (stageN ζ K).outerCycle) (hwv : (stageN ζ K).vt wd = x)
    (hwR : SideReachId (stageN ζ K) D ∅ ρ R wd)
    (hw' : f wd ∈ (stageN ζ' K').outerCycle) (hwv' : (stageN ζ' K').vt (f wd) = x') :
    i = i' ∧ (∀ s < i, f (2 * P s) = 2 * P' s) ∧
      ∀ s < i, SideReachId (stageN ζ K) D ∅ ρ R (2 * P s) := by
  have hs := restrSpec_of_restrPartIso hf
  have hs' := restrSpec_of_restrPartIso hg
  have hsK := good_stageN ζ K
  have hsK' := good_stageN ζ' K'
  have hv0R : SideReachId (stageN ζ K) D ∅ ρ R (2 * P i) := sideReachId_mono hv0 (by omega)
  obtain ⟨C1, C2, C3, C4⟩ := competitor_dirSeq hs hP hP' hD hi hR hst hpr (hst' i' le_rfl) hwR hwv
    hwv' hv0 hfv0
  obtain ⟨C1', C2', C3', C4'⟩ := competitor_dirSeq hs' hP' hP hD' hi' hR' hst' hpr' (hst i le_rfl)
    (restrPartIso_maps_reach hf hwR) hwv' (by rw [hgf _ hwR]; exact hwv) hv0'
    (by rw [← hfv0, hgf _ hv0R])
  -- the two indices agree
  have B1 := geod_index_bound hP' C3 C4 (i := i) (i' := i') hi'
    (by rw [compSeq_ge le_rfl, show i - i + i' = i' by omega])
  have B2 := geod_index_bound hP C3' C4' (i := i') (i' := i) hi
    (by rw [compSeq_ge le_rfl, show i' - i' + i = i by omega])
  have hii : i = i' := by
    cases X with
    | sdp => exact le_antisymm (B2.1 rfl) (B1.1 rfl)
    | ldp => exact le_antisymm (B1.2 rfl) (B2.2 rfl)
  subst hii
  refine ⟨rfl, ?_, fun s hs0 => (C1 s hs0).1⟩
  have hπ' : IsInfGeodesic X ζ' x' (compSeq f P P' i i) :=
    isInfGeodesic_splice hP' C3 C4 (i := i) (fun n hn => by
      rw [compSeq_ge hn, show n - i + i = n by omega])
  have hπ : IsInfGeodesic X ζ x (compSeq g P' P i i) :=
    isInfGeodesic_splice hP C3' C4' (i := i) (fun n hn => by
      rw [compSeq_ge hn, show n - i + i = n by omega])
  obtain ⟨N, N', A0, A0', K0, K0', ι, hι, hfι⟩ := id hf
  have key : ∀ t, t ≤ i → ∀ s < t, f (2 * P s) = 2 * P' s := by
    intro t
    induction t with
    | zero => intro _ s hs0; omega
    | succ t ih =>
      intro ht s hst1
      have IH := ih (by omega)
      rcases Nat.lt_or_ge s t with hlt | hge
      · exact IH s hlt
      have hst2 : s = t := by omega
      subst hst2
      by_contra hne
      have hti : s < i := by omega
      obtain ⟨hr, hrx⟩ := C1 s hti
      obtain ⟨hr', hrx'⟩ := C1' s hti
      obtain ⟨hev, hlt'⟩ := C2 s hti
      obtain ⟨hev2, hlt2⟩ := C2' s hti
      -- the competitors
      have e1 : 2 * compSeq f P P' i i s = f (2 * P s) := by rw [compSeq_lt hti, ← hev]
      have e2 : 2 * compSeq g P' P i i s = g (2 * P' s) := by rw [compSeq_lt hti, ← hev2]
      have hag' : ∀ s0 < s, compSeq f P P' i i s0 = P' s0 := by
        intro s0 hs0
        rw [compSeq_lt (by omega), IH s0 hs0]; omega
      have hag : ∀ s0 < s, compSeq g P' P i i s0 = P s0 := by
        intro s0 hs0
        rw [compSeq_lt (by omega), ← IH s0 hs0, hgf _ (C1 s0 (by omega)).1]; omega
      have hne' : compSeq f P P' i i s ≠ P' s := by
        intro h; apply hne; rw [← e1, h]
      have hgne : g (2 * P' s) ≠ 2 * P s := by
        intro h; apply hne; rw [← h, hfg _ hr']
      have hne2 : compSeq g P' P i i s ≠ P s := by
        intro h; apply hgne; rw [← e2, h]
      have LR' := hLR' s hti _ hπ' hag' hne' (by rw [compSeq_lt hti]; exact hlt')
      have LR := hLR s hti _ hπ hag hne2 (by rw [compSeq_lt hti]; exact hlt2)
      rw [e1] at LR'
      rw [e2] at LR
      -- the vertex of the stage `K'`
      have hfr : SideReachId (stageN ζ' K') D' ∅ ρ' R (f (2 * P s)) := restrPartIso_maps_reach hf hr
      have hda : f (2 * P s) < 2 * (stageN ζ' K').E.length ∧ f (2 * P s) / 2 ∈ D' := hfr.lt
      have hdb : 2 * P' s < 2 * (stageN ζ' K').E.length ∧ 2 * P' s / 2 ∈ D' := hr'.lt
      have hvab : (stageN ζ' K').vt (f (2 * P s)) = (stageN ζ' K').vt (2 * P' s) := by
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · have hv : (stageN ζ K).vt (2 * P 0) = (stageN ζ K).vt wd := by
            have h1 := edgeEnd_tail_eq ζ (hst 0 (by omega))
            rw [hP.1] at h1
            rw [vt_fwd, hwv]; exact (Option.some.inj h1).symm
          rw [restrSpec_vt hsK hsK' hs hr hwR hv, hwv']
          have h1 := edgeEnd_tail_eq ζ' (hst' 0 (by omega))
          rw [hP'.1] at h1
          rw [vt_fwd]; exact Option.some.inj h1
        · have hrp := C1 (s - 1) (by omega)
          have hv : (stageN ζ K).vt (2 * P s) = (stageN ζ K).vt (2 * P (s - 1) ^^^ 1) := by
            have h1 := (hP.2.1 (s - 1)).2
            rw [show s - 1 + 1 = s by omega, edgeEnd_head_eq ζ (hst (s - 1) (by omega)),
              edgeEnd_tail_eq ζ (hst s (by omega))] at h1
            rw [vt_xor_one_eq_en, en_fwd, vt_fwd]; exact (Option.some.inj h1).symm
          rw [restrSpec_vt hsK hsK' hs hr hrp.2 hv, hs.inv _ hrp.1, IH (s - 1) (by omega),
            vt_xor_one_eq_en, en_fwd, vt_fwd]
          have h1 := (hP'.2.1 (s - 1)).2
          rw [show s - 1 + 1 = s by omega, edgeEnd_head_eq ζ' (hst' (s - 1) (by omega)),
            edgeEnd_tail_eq ζ' (hst' s (by omega))] at h1
          exact Option.some.inj h1
      cases left with
      | true =>
        -- the reference darts `T`, `T' = f T`
        obtain ⟨T, hT, hTR, hT'⟩ : ∃ T,
            ((s = 0 ∧ ∃ c ∈ (stageN ζ K).outerCycle, (stageN ζ K).en c = x ∧ T = c ^^^ 1) ∨
              (0 < s ∧ T = 2 * P (s - 1) + 1)) ∧
            SideReachId (stageN ζ K) D ∅ ρ R T ∧
            ((s = 0 ∧ ∃ c ∈ (stageN ζ' K').outerCycle, (stageN ζ' K').en c = x' ∧
                f T = c ^^^ 1) ∨ (0 < s ∧ f T = 2 * P' (s - 1) + 1)) := by
          rcases Nat.eq_zero_or_pos s with rfl | hs0
          · exact ⟨c ^^^ 1, Or.inl ⟨rfl, c, hc, hcen, rfl⟩, hcR.2,
              Or.inl ⟨rfl, f c, hc', hcen', hs.inv _ hcR.1⟩⟩
          · have hrp := C1 (s - 1) (by omega)
            refine ⟨2 * P (s - 1) + 1, Or.inr ⟨hs0, rfl⟩, ?_, Or.inr ⟨hs0, ?_⟩⟩
            · rw [← xor1_even]; exact hrp.2
            · rw [← xor1_even, hs.inv _ hrp.1, IH (s - 1) (by omega), xor1_even]
        have hT'R := restrPartIso_maps_reach hf hTR
        have h1 := noSec_not_secD hT'R.lt ((LR'.1 rfl) (f T) hT')
        have h2 := noSec_not_secD hTR.lt ((LR.1 rfl) T hT)
        rcases secD_cyc1 hsK' K0' (Z := f T) hda hdb hvab hne with h | h
        · have h3 := secD_transport hs' hfr hT'R h
          rw [hgf _ hr, hgf _ hTR] at h3
          exact h2 h3
        · exact h1 h
      | false =>
        obtain ⟨Aa, hA, hAR, hA', hvA'⟩ : ∃ Aa,
            ((s = 0 ∧ Aa ∈ (stageN ζ K).outerCycle ∧ (stageN ζ K).vt Aa = x) ∨
              (0 < s ∧ Aa = 2 * P (s - 1) + 1)) ∧
            SideReachId (stageN ζ K) D ∅ ρ R Aa ∧
            ((s = 0 ∧ f Aa ∈ (stageN ζ' K').outerCycle ∧ (stageN ζ' K').vt (f Aa) = x') ∨
              (0 < s ∧ f Aa = 2 * P' (s - 1) + 1)) ∧
            (stageN ζ' K').vt (f Aa) = (stageN ζ' K').vt (2 * P' s) := by
          rcases Nat.eq_zero_or_pos s with rfl | hs0
          · refine ⟨wd, Or.inl ⟨rfl, hw, hwv⟩, hwR, Or.inl ⟨rfl, hw', hwv'⟩, ?_⟩
            have h1 := edgeEnd_tail_eq ζ' (hst' 0 (by omega))
            rw [hP'.1] at h1
            rw [hwv', vt_fwd]; exact Option.some.inj h1
          · have hrp := C1 (s - 1) (by omega)
            have e : f (2 * P (s - 1) + 1) = 2 * P' (s - 1) + 1 := by
              rw [← xor1_even, hs.inv _ hrp.1, IH (s - 1) (by omega), xor1_even]
            refine ⟨2 * P (s - 1) + 1, Or.inr ⟨hs0, rfl⟩, ?_, Or.inr ⟨hs0, e⟩, ?_⟩
            · rw [← xor1_even]; exact hrp.2
            · rw [e, vt_bwd, vt_fwd]
              have h1 := (hP'.2.1 (s - 1)).2
              rw [show s - 1 + 1 = s by omega, edgeEnd_head_eq ζ' (hst' (s - 1) (by omega)),
                edgeEnd_tail_eq ζ' (hst' s (by omega))] at h1
              exact Option.some.inj h1
        have hA'R := restrPartIso_maps_reach hf hAR
        have h1 := noSec_not_secD hdb ((LR'.2 rfl) (f Aa) hA')
        have h2 := noSec_not_secD hr.lt ((LR.2 rfl) Aa hA)
        rcases secD_cyc2 hsK' K0' (Z := f Aa) hA'R.lt hda hdb (hvA'.trans hvab.symm) hvA' hne
          with h | h
        · exact h1 h
        · have h3 := secD_transport hs' hA'R hfr h
          rw [hgf _ hAR, hgf _ hr] at h3
          exact h2 h3
  exact key i le_rfl

end BipolarBusemann.Internal.Section4

end
