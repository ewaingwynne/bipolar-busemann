module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1CWalk

/-!
# `h1`: clause 1 (left side, `k ≥ 0`) of Lemma 4.5, pointwise (packet H1B-F)

* `H1Good left X ξ`: the almost sure regularity used for clause 1 (`h1good_ae`): `H2Good` for `ξ` and for all its
  two-sided shifts, and the identity `SideEdgesHalf = OldEdges ∪ PrimeEdges ∪ ι '' …` of clause 1.
* `H1Walk left X ξ m q`: the pointwise data of one walk at an east time `n = m + 1 = τ_k`, `k ≥ 1`
  (`h1walk_of_good`; non-vacuity: `h1walk_nonvacuous`).
* `h1_of_good`: **the hypothesis `h1` of `lemma45_of_glue_h1`**, for the event `H1Good left X`.

Decomposition (see `BallDetH1CWalk`): for `n = τ_k = m + 1`, `k ≥ 1`, the restriction of `M_{0,∞}` to
`OldEdges ∪ PrimeEdges ∪ ι '' (left side of q)` is the old map `T⁻ = stageN ζ₀ m` (which does not contain the
boundary edge `λ_n`) glued along `T⁻.UL` to the piece `PrimeEdges ∪ ι '' (left side of q)`; the piece is the
restriction of `M_{n,∞}` given by clause 2 for the shifted walk.  For `n = 0` (`k = 0`) clause 1 is clause 2.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- the almost sure regularity used for clause 1 -/
def H1Good (left : Bool) (X : XDPKind) (ξ : ℤ → Step) : Prop :=
  H2Good left X ξ ∧ (∀ n : ℤ, H2Good left X (shZ n ξ)) ∧
  (∀ (k : ℤ) (n : ℕ), 0 ≤ k → tauK (shiftSeq ξ 0) k = some n →
    ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q →
      SideEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q) true =
        OldEdges ξ n ∪ PrimeEdges ξ n ∪
          hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) true)

theorem h1good_ae (W : Weights) (X : XDPKind) (left : Bool) : ∀ᵐ ξ ∂W.lawZ, H1Good left X ξ := by
  filter_upwards [h2good_ae W X left, ae_all_shZ W (h2good_ae W X left),
    ae_sideEdges_left_old_prime_hat W X left] with ξ a b c
  exact ⟨a, b, c⟩

/-- **The pointwise data of one walk at an east time `n = m + 1`**: `T⁻ = stageN ζ₀ m`,
`D = PrimeEdges ξ n ∪ leftA ξ n q`. -/
structure H1Walk (left : Bool) (X : XDPKind) (ξ : ℤ → Step) (m : ℕ) (q : ℕ → ℕ) : Prop where
  hGz : ZlGoodSeq (shiftSeq ξ 0)
  hUR : (stageN (shiftSeq ξ 0) m).UR = []
  hset : OldEdges ξ (m + 1) ∪ PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q =
    {e | e < (stageN (shiftSeq ξ 0) m).E.length} ∪ (PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q)
  hSh : ∀ e, e < (stageN (shiftSeq ξ 0) m).E.length →
    (e ∈ PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q ↔ e ∈ (stageN (shiftSeq ξ 0) m).UL)
  hpred : ∃ j1, ∀ j, j1 ≤ j → StageNext (stageN (shiftSeq ξ 0) (m + j))
    (PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q) (2 * (stageN (shiftSeq ξ 0) m).active + 1)
    (2 * hatEdgeId ξ (m + 1) (q 0))
  hXold : ∀ e ∈ consumedUL ξ (m + 1), e < (stageN (shiftSeq ξ 0) m).E.length
  hpiece : ballOfSub (shiftSeq (shZ ((m + 1 : ℕ) : ℤ) ξ) 0) (PrimeEdges (shZ ((m + 1 : ℕ) : ℤ) ξ) 0 ∪
      hatEdgeId (shZ ((m + 1 : ℕ) : ℤ) ξ) 0 ''
        SideEdgesHalf (Zhat (shiftSeq ξ ((m + 1 : ℕ) : ℤ))) (Set.range q) true) ∅
      (hatEdgeId (shZ ((m + 1 : ℕ) : ℤ) ξ) 0 (q 0)) =
    ballOfSub (shiftSeq ξ 0) (PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q) (consumedUL ξ (m + 1))
      (hatEdgeId ξ (m + 1) (q 0))
  hrootD : hatEdgeId ξ (m + 1) (q 0) ∈ PrimeEdges ξ (m + 1) ∪ leftA ξ (m + 1) q
  hrootE : edgeEnd (shiftSeq ξ 0) (hatEdgeId ξ (m + 1) (q 0)) false =
    some (endId (shiftSeq ξ 0) (m + 1) false)

theorem h1walk_of_good {left : Bool} {X : XDPKind} {ξ : ℤ → Step} (hξ : H1Good left X ξ) {k m : ℕ}
    (hk : 0 < k) (hkm : eta (shiftSeq ξ 0) k = m + 1) {q : ℕ → ℕ}
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ ((m + 1 : ℕ) : ℤ))) 0 q) : H1Walk left X ξ m q := by
  classical
  obtain ⟨hH2, hsh, hside1⟩ := hξ
  obtain ⟨hG3, hULall, hGz, -⟩ := hH2
  have hG3' := hG3
  obtain ⟨hO, hcmp, hbg, hgeo, huniq, hball, hJ1, -⟩ := hG3
  have hR := hR_of_oscZ hO
  have htau : tauK (shiftSeq ξ 0) ((k : ℕ) : ℤ) = some (m + 1) := by rw [tauK_pos hR k, hkm]
  have hc := hcmp _ _ htau
  have hg := hbg _ _ htau
  have hUL := hULall ((m + 1 : ℕ) : ℤ)
  -- the geodesic in `M_{0,∞}`
  obtain ⟨q', hq'0, hq'Q, hqk⟩ := hgeo _ _ htau
  have hex0 : ∃! q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ ((m + 1 : ℕ) : ℤ))) 0 q := by
    have h := huniq _ _ htau (endId (Zhat (shiftSeq ξ ((m + 1 : ℕ) : ℤ))) 0 false)
    rwa [endId_zero_false] at h
  have hqq : q = q' := hex0.unique hq hq'Q
  subst hqq
  have hP : IsInfGeodesic X (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (m + 1) false) (fun i => hatEdgeId ξ (m + 1) (q i)) := by
    obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hqk
    obtain ⟨v, hv, hnv, -⟩ := tauK_spec htau
    rw [hx] at hv
    rw [hnv, ← Option.some.inj hv]
    exact hpq.1
  have hJ : ∀ f, f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m + 1) (q i)) →
      f ∈ LeftFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m + 1) (q i)) → False := by
    intro f hfR hfL
    have hJ := hJ1 _ _ hqk
    have : f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m + 1) (q i)) ∩
        LeftFacesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m + 1) (q i)) := ⟨hfR, hfL⟩
    rw [hJ] at this
    exact this
  have hside := hside1 _ _ (Int.natCast_nonneg k) htau q hq
  -- the east step
  obtain ⟨m', hm', hz, hURm⟩ := east_time_struct hR hk
  have hmm : m' = m := by omega
  subst hmm
  have hURn : (stageN (shiftSeq ξ 0) (m' + 1)).UR = [] := by rw [← hkm]; exact ur_empty_eta hR k
  have hstep : (stageN (shiftSeq ξ 0) m').step Step.east = (stageN (shiftSeq ξ 0) m').stepEast := rfl
  have hE : (stageN (shiftSeq ξ 0) (m' + 1)).E = (stageN (shiftSeq ξ 0) m').E ++
      [⟨((stageN (shiftSeq ξ 0) m').edge (stageN (shiftSeq ξ 0) m').active).head, (stageN (shiftSeq ξ 0) m').nv, false⟩] := by
    rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hURm).1]
  have hULn : (stageN (shiftSeq ξ 0) (m' + 1)).UL = (stageN (shiftSeq ξ 0) m').UL ++ [(stageN (shiftSeq ξ 0) m').E.length] := by
    rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hURm).2.1]
  have hlam : lamId (shiftSeq ξ 0) (m' + 1) = (stageN (shiftSeq ξ 0) m').E.length := by
    rw [lamId_succ, hz, hstep]; exact active_stepEast_nil hURm
  have hEl : (stageN (shiftSeq ξ 0) (m' + 1)).E.length = (stageN (shiftSeq ξ 0) m').E.length + 1 := by
    rw [hE]; simp
  have hx : ((stageN (shiftSeq ξ 0) m').edge (stageN (shiftSeq ξ 0) m').active).head = endId (shiftSeq ξ 0) (m' + 1) false := by
    rw [endId_false_eq']
    have hact : (stageN (shiftSeq ξ 0) (m' + 1)).active = (stageN (shiftSeq ξ 0) m').E.length := hlam
    have hrec : (stageN (shiftSeq ξ 0) (m' + 1)).edge (stageN (shiftSeq ξ 0) m').E.length =
        ⟨((stageN (shiftSeq ξ 0) m').edge (stageN (shiftSeq ξ 0) m').active).head,
          (stageN (shiftSeq ξ 0) m').nv, false⟩ := by
      rw [edge_def, hE]; simp
    rw [hact, hrec]
  have hT := good_stageN (shiftSeq ξ 0) m'
  -- the dictionary of the piece
  have hAnew : ∀ e, e ∈ leftA ξ (m' + 1) q → (stageN (shiftSeq ξ 0) m').E.length ≤ e := by
    intro e he
    obtain ⟨i, hi⟩ := leftA_hat hg hq.1 he
    rw [hi, hatEdgeId_lam]
    rcases Nat.eq_zero_or_pos (jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) i) with h0 | h0
    · rw [h0, Nat.add_zero, hlam]
    · have := lamId_new_east hURn _ h0
      omega
  have hSh : ∀ e, e < (stageN (shiftSeq ξ 0) m').E.length →
      (e ∈ PrimeEdges ξ (m' + 1) ∪ leftA ξ (m' + 1) q ↔ e ∈ (stageN (shiftSeq ξ 0) m').UL) := by
    intro e he
    constructor
    · rintro (h | h)
      · have := prime_old_mem_UL hURn h (by omega)
        rw [hULn] at this
        rcases List.mem_append.1 this with h1 | h1
        · exact h1
        · have : e = (stageN (shiftSeq ξ 0) m').E.length := by simpa using h1
          omega
      · have := hAnew e h; omega
    · intro h
      refine Or.inl (hall_UL hc hURn hUL hGz.1 ?_ ?_)
      · rw [hULn]; exact List.mem_append_left _ h
      · have hact : (stageN (shiftSeq ξ 0) (m' + 1)).active = (stageN (shiftSeq ξ 0) m').E.length := hlam
        rw [hact]; omega
  have hrootD : hatEdgeId ξ (m' + 1) (q 0) ∈ PrimeEdges ξ (m' + 1) ∪ leftA ξ (m' + 1) q :=
    Or.inr ⟨q 0, mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩), rfl⟩
  have hsetOld : ∀ e, e ∈ OldEdges ξ (m' + 1) → e < (stageN (shiftSeq ξ 0) m').E.length :=
    fun e he => oldEdges_lt_east hz he
  have hD1 : PrimeEdges ξ (m' + 1) ∪ leftA ξ (m' + 1) q ⊆
      SideEdgesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m' + 1) (q i)) true := by
    rw [range_hat_comp, hside]
    rintro e (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hD2 : ∀ e, e ∈ SideEdgesHalf (shiftSeq ξ 0) (Set.range fun i => hatEdgeId ξ (m' + 1) (q i)) true →
      (stageN (shiftSeq ξ 0) m').E.length ≤ e → e ∈ PrimeEdges ξ (m' + 1) ∪ leftA ξ (m' + 1) q := by
    intro e he hle
    rw [range_hat_comp, hside] at he
    rcases he with (h | h) | h
    · have := hsetOld e h; omega
    · exact Or.inl h
    · exact Or.inr h
  -- the shifted walk
  set η := shZ ((m' + 1 : ℕ) : ℤ) ξ with hηdef
  have hη : shiftSeq η 0 = shiftSeq ξ ((m' + 1 : ℕ) : ℤ) := shiftSeq_shZ_zero _ ξ
  have hηc : shiftSeq η ((0 : ℕ) : ℤ) = shiftSeq ξ ((m' + 1 : ℕ) : ℤ) := shiftSeq_shZ_cast_zero _ ξ
  have hH2η := hsh ((m' + 1 : ℕ) : ℤ)
  have hRη := hR_of_oscZ hH2η.1.1
  have htau0 : tauK (shiftSeq η 0) 0 = some 0 := tauK_zero hRη
  have hqη : IsQMostGeodesic left X (Zhat (shiftSeq η ((0 : ℕ) : ℤ))) 0 q := by rw [hηc]; exact hq
  have Wη := h2walk_of_good hH2η le_rfl htau0 hqη
  refine ⟨hGz, hURm, ?_, hSh, ?_, ?_, ?_, hrootD, hP.1⟩
  · -- the set identity
    ext e
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (hsetOld e h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · rcases edge_ul_or_face (shiftSeq ξ 0) m' e h with hU | ⟨t, ht, x, y, hzt, right, hmem⟩
        · exact Or.inl (Or.inr ((hSh e h).2 hU |>.elim id (fun hA => by
            have := hAnew e hA
            have h' : e < (stageN (shiftSeq ξ 0) m').E.length := h
            omega)))
        · exact Or.inl (Or.inl ⟨_, ⟨t, by omega, x, y, hzt, rfl⟩, right, faceSide_newFace (shiftSeq ξ 0) hzt hmem⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · -- the first return from the reverse dart of the active edge of `T⁻`
    obtain ⟨iq, hiq⟩ := (hq.1.2.1 0).1
    have hq0 : hatEdgeId ξ (m' + 1) (q 0) =
        lamId (shiftSeq ξ 0) (m' + 1 + jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) iq) := by
      rw [← hiq, hatEdgeId_lam]
    have hxv : endId (shiftSeq ξ 0) (m' + 1) false < (stageN (shiftSeq ξ 0) (m' + 1)).nv := endId_lt_nv _ _
    obtain ⟨kz, hkz⟩ := bvf_frozen hGz.1 hGz.2 (PrimeEdges ξ (m' + 1) ∪ leftA ξ (m' + 1) q) hxv 0
    have hfzx : p41Fz (stageN (shiftSeq ξ 0) kz) (endId (shiftSeq ξ 0) (m' + 1) false) := hkz _ (bvf_self _ _ 0)
    refine ⟨max kz (jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) iq + 1), fun j hj => ?_⟩
    have hK : kz ≤ m' + j := by
      have := le_max_left kz (jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) iq + 1); omega
    have hjq : jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) iq + 1 ≤ j := by
      have := le_max_right kz (jdict (shiftSeq ξ ((m' + 1 : ℕ) : ℤ)) iq + 1); omega
    have hP0S : hatEdgeId ξ (m' + 1) (q 0) < (stageN (shiftSeq ξ 0) (m' + j)).E.length := by
      rw [hq0]; exact lamId_lt_ext (shiftSeq ξ 0) (by omega)
    have hP0new : (stageN (shiftSeq ξ 0) m').E.length ≤ hatEdgeId ξ (m' + 1) (q 0) :=
      hAnew _ ⟨q 0, mem_sideEdgesHalf_true.2 (Or.inl ⟨0, rfl⟩), rfl⟩
    refine star_prev (ζ := (shiftSeq ξ 0)) (n := m') (j := j) hP hJ hx hURm hD1 hD2 hSh
      hP0new hP0S ?_
    intro u hu hv
    have hfz' : p41Fz (stageN (shiftSeq ξ 0) (m' + j)) (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) k) false) := by
      rw [hkm]; exact p41_fz_stageN (shiftSeq ξ 0) hK hfzx
    have hu' := outer_at_east_old hR hk hfz' hu (by rw [hkm]; exact hv)
    have hlt : eta (shiftSeq ξ 0) (k - 1) < eta (shiftSeq ξ 0) k := eta_lt_of_lt hR (by omega)
    have := lamId_lt_ext (shiftSeq ξ 0) (show eta (shiftSeq ξ 0) (k - 1) ≤ m' by omega)
    omega
  · -- the flags are old
    rintro e ⟨-, hold, hne⟩
    rw [hlam] at hne
    omega
  · -- the piece
    exact piece_shift_eq hη hc Wη.hc hURn hUL hGz hg hq.1 Wη.root_edge

end BipolarBusemann.Internal.Section4

end
