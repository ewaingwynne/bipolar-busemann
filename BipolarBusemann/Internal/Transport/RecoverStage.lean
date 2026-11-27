module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RecoverReach
public import BipolarBusemann.Internal.Transport.RuleStageThm
public import BipolarBusemann.Internal.LocalLimit.BallWindow
public import BipolarBusemann.Internal.LocalLimit.BallRF

/-!
# The rules read on the window map of a stage (packet LL-T3)

`planeA ξ K` is the rooted flagged rotation system `kRF` of the window stage `stage ξ (-K) (2K)`, rooted at
the tail dart of `λ_0`.  It is the representative whose radius-`ρ` ball is the class `BFun K ρ ξ`.  The rules
of LL-T1 (`rules_stage`) hold for the flag-free map `stageFF`; the two maps have the same `rot`, `edgeInv`
and `tail` on the darts of present edges.  If the radius-`ρ` ball is interior (`GS`), all darts of `Reach ρ`
are present, so the rules read on `planeA` are those of `stageFF`.

* `one_step`: at a good root `λ_{j}` the three rules of `planeA` return `ξ`, `λ_{j-1}`, `λ_{j+1}`;
* `goodRoots_of_goodIter`, `condStep_of_goodRoots`: the chain of `k` moves from `λ_0` is the chain of
  roots `λ_{±i}`, and the step at its end is `ξ (±k)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Transport

open KState Internal.LocalLimit.Ball

/-- The window stage. -/
abbrev winS (ξ : ℤ → Step) (K : ℕ) : KState := stage ξ (-(K : ℤ)) (2 * K)

/-- The tail dart of `λ_j` in the window stage (junk `λ_0` if `j > 2K`). -/
def rootK (ξ : ℤ → Step) (K j : ℕ) : Fin (2 * (winS ξ K).E.length) :=
  if h : j ≤ 2 * K then rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) j h
  else rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) 0 (Nat.zero_le _)

theorem rootK_eq (ξ : ℤ → Step) {K j : ℕ} (h : j ≤ 2 * K) :
    rootK ξ K j = rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) j h := by
  simp only [rootK, h, ↓reduceDIte]
  rfl

/-- The representative of the radius-`ρ` ball of the plane map at the window `K`. -/
def planeA (ξ : ℤ → Step) (K : ℕ) : RFMapOn (Fin (2 * (winS ξ K).E.length)) :=
  kRF (winS ξ K) (good_stage ξ _ _) (rootK ξ K K)

theorem planeA_root (ξ : ℤ → Step) (K : ℕ) : (planeA ξ K).root = rootK ξ K K := rfl

/-- The index of the root after `i` moves. -/
def jf (fw : Bool) (K i : ℕ) : ℕ := if fw then K + i else K - i

theorem planeA_ball (ξ : ℤ → Step) (K ρ : ℕ) : ballCls (planeA ξ K) ρ = BFun K ρ ξ := by
  have := BS_stage_eq ξ (-(K : ℤ)) K ρ
  unfold planeA
  rw [rootK_eq ξ (show K ≤ 2 * K by omega)]
  exact this

theorem planeA_GS_iff (ξ : ℤ → Step) (K ρ : ℕ) (h : ξ ∈ GEv K ρ) :
    ∀ d ∈ (planeA ξ K).Reach ρ, IntV (winS ξ K) ((winS ξ K).vt d.1) := by
  have := (GS_stage_iff ξ (-(K : ℤ)) K ρ).2 h
  unfold planeA
  rw [rootK_eq ξ (show K ≤ 2 * K by omega)]
  exact this

theorem agree_planeA {ξ : ℤ → Step} {K ρ ρ' j : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hρ : ρ' ≤ ρ) (hj : j ≤ 2 * K)
    (hg : Rule.ReadGood (planeA ξ K) ρ' (rootK ξ K j)) :
    Rule.Agree ((planeA ξ K).withRoot (rootK ξ K j)) (stageFF ξ (-(K : ℤ)) (2 * K) j hj) id := by
  have hpres : ∀ x ∈ Rule.rotSet ((planeA ξ K).withRoot (rootK ξ K j)) ∪
      Rule.phiSet ((planeA ξ K).withRoot (rootK ξ K j)),
      ((winS ξ K).edge (x.1 / 2)).missing = false := by
    intro x hx
    exact keep_present (good_stage ξ _ _) (rootK ξ K K) ρ hGS
      (Or.inl (Reach_mono (planeA ξ K) hρ (hg x hx).1))
  refine ⟨?_, fun x _ => rfl, fun x hx => ?_, fun x _ => rfl, fun x _ => rfl, Set.injOn_id _⟩
  · rw [rootK_eq ξ hj]; rfl
  · show decide (x.1 % 2 = 0) = decide (x.1 % 2 = 0 ∧ ((winS ξ K).edge (x.1 / 2)).missing = false)
    simp [hpres x hx]

theorem jf_succ (fw : Bool) (K i : ℕ) (_hi : i < K) :
    jf fw K (i + 1) = if fw then jf fw K i + 1 else jf fw K i - 1 := by
  cases fw <;> simp [jf] <;> omega

/-- **One step.**  At a good root `λ_j`, `0 < j < 2K`, inside an interior ball, the rules of the window map
give the step `ξ (j - K)` and the roots of `λ_{j±1}`. -/
theorem one_step {ξ : ℤ → Step} {K ρ ρ' j : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hρ : ρ' ≤ ρ) (hj0 : 0 < j) (hjK : j < 2 * K)
    (hg : Rule.ReadGood (planeA ξ K) ρ' (rootK ξ K j)) (fw : Bool) :
    Rule.step ((planeA ξ K).withRoot (rootK ξ K j)) = some (ξ (-(K : ℤ) + j)) ∧
    Rule.mvOf fw ((planeA ξ K).withRoot (rootK ξ K j)) =
      some (rootK ξ K (if fw then j + 1 else j - 1)) := by
  have hag := agree_planeA hGS hρ hjK.le hg
  obtain ⟨h1, h2, h3⟩ := rules_stage ξ (-(K : ℤ)) (2 * K) j hj0 hjK
  refine ⟨?_, ?_⟩
  · rw [← hag.step_eq]; exact h1
  · cases fw
    · have e : Rule.pred (stageFF ξ (-(K : ℤ)) (2 * K) j hjK.le) =
          Rule.pred ((planeA ξ K).withRoot (rootK ξ K j)) := by
        rw [hag.pred_eq]; cases Rule.pred ((planeA ξ K).withRoot (rootK ξ K j)) <;> rfl
      simp only [Rule.mvOf, Bool.false_eq_true, ↓reduceIte]
      rw [← e, h2, rootK_eq ξ (show j - 1 ≤ 2 * K by omega)]
      rfl
    · have e : Rule.succ (stageFF ξ (-(K : ℤ)) (2 * K) j hjK.le) =
          Rule.succ ((planeA ξ K).withRoot (rootK ξ K j)) := by
        rw [hag.succ_eq]; cases Rule.succ ((planeA ξ K).withRoot (rootK ξ K j)) <;> rfl
      simp only [Rule.mvOf, ↓reduceIte]
      rw [← e, h3, rootK_eq ξ (show j + 1 ≤ 2 * K by omega)]
      rfl

theorem mv_core {ξ : ℤ → Step} {K ρ k i : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hik : i < k) (hK : k + 2 ≤ K) (fw : Bool)
    (hg : Rule.ReadGood (planeA ξ K) ρ (rootK ξ K (jf fw K i))) :
    Rule.mvOf fw ((planeA ξ K).withRoot (rootK ξ K (jf fw K i))) =
      some (rootK ξ K (jf fw K (i + 1))) := by
  have h0 : 0 < jf fw K i := by cases fw <;> simp [jf] <;> omega
  have h1 : jf fw K i < 2 * K := by cases fw <;> simp [jf] <;> omega
  have := (one_step hGS le_rfl h0 h1 hg fw).2
  rw [jf_succ fw K i (by omega)]
  exact this

theorem step_core {ξ : ℤ → Step} {K ρ k i : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hik : i < k) (hK : k + 2 ≤ K) (fw : Bool)
    (hit : Rule.iter fw (planeA ξ K) i = some (rootK ξ K (jf fw K i)))
    (hg : Rule.ReadGood (planeA ξ K) ρ (rootK ξ K (jf fw K i))) :
    Rule.iter fw (planeA ξ K) (i + 1) = some (rootK ξ K (jf fw K (i + 1))) := by
  have := mv_core hGS hik hK fw hg
  show (Rule.iter fw (planeA ξ K) i).bind _ = _
  rw [hit]
  exact this

theorem goodRoots_of_goodIter {ξ : ℤ → Step} {K ρ k : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hK : k + 2 ≤ K) {fw : Bool}
    (hg : Rule.GoodIter fw (planeA ξ K) ρ k) :
    ∀ i ≤ k, Rule.iter fw (planeA ξ K) i = some (rootK ξ K (jf fw K i)) ∧
      Rule.ReadGood (planeA ξ K) ρ (rootK ξ K (jf fw K i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hj : jf fw K 0 = K := by cases fw <;> simp [jf]
    obtain ⟨d, hd, hgd⟩ := hg 0 (Nat.zero_le _)
    have hd0 : Rule.iter fw (planeA ξ K) 0 = some (rootK ξ K (jf fw K 0)) := by
      rw [hj]; rfl
    rw [hd0] at hd
    obtain rfl := Option.some.inj hd
    exact ⟨hd0, hgd⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := step_core hGS (show i < k by omega) hK fw h1 h2
    obtain ⟨d, hd, hgd⟩ := hg (i + 1) hi
    rw [h3] at hd
    obtain rfl := Option.some.inj hd
    exact ⟨h3, hgd⟩

theorem eq_of_condStep {ξ : ℤ → Step} {K ρ k : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hK : k + 2 ≤ K) {fw : Bool} {s : Step}
    (h : Rule.CondStep fw (planeA ξ K) ρ k s) : s = ξ (-(K : ℤ) + jf fw K k) := by
  obtain ⟨h1, h2⟩ := goodRoots_of_goodIter hGS hK h.1 k le_rfl
  have h0 : 0 < jf fw K k := by cases fw <;> simp [jf] <;> omega
  have h1' : jf fw K k < 2 * K := by cases fw <;> simp [jf] <;> omega
  have := (one_step hGS le_rfl h0 h1' h2 fw).1
  have e : Rule.stepOf fw (planeA ξ K) k = some (ξ (-(K : ℤ) + jf fw K k)) := by
    unfold Rule.stepOf
    rw [h1]
    exact this
  have h2' := h.2
  rw [e] at h2'
  exact (Option.some.inj h2').symm

theorem condStep_of_goodRoots {ξ : ℤ → Step} {K ρ k : ℕ} (hGS : ∀ d ∈ (planeA ξ K).Reach ρ,
    IntV (winS ξ K) ((winS ξ K).vt d.1)) (hK : k + 2 ≤ K) {fw : Bool}
    (R : ∀ i ≤ k, Rule.ReadGood (planeA ξ K) ρ (rootK ξ K (jf fw K i))) :
    Rule.CondStep fw (planeA ξ K) ρ k (ξ (-(K : ℤ) + jf fw K k)) := by
  have hit : ∀ i ≤ k, Rule.iter fw (planeA ξ K) i = some (rootK ξ K (jf fw K i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hj : jf fw K 0 = K := by cases fw <;> simp [jf]
      rw [hj]; rfl
    | succ i ih =>
      intro hi
      exact step_core hGS (show i < k by omega) hK fw (ih (by omega)) (R i (by omega))
  refine ⟨fun i hi => ⟨_, hit i hi, R i hi⟩, ?_⟩
  have h0 : 0 < jf fw K k := by cases fw <;> simp [jf] <;> omega
  have h1' : jf fw K k < 2 * K := by cases fw <;> simp [jf] <;> omega
  have := (one_step hGS le_rfl h0 h1' (R k le_rfl) fw).1
  unfold Rule.stepOf
  rw [hit k le_rfl]
  exact this

end Transport

end BipolarBusemann

end
