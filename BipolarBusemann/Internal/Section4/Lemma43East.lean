module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43WestMain
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Frozen.Infinite.xEast
public import BipolarBusemann.Frozen.Infinite.EastOut

/-!
# Lemma 4.3 (packet B1), right half: `τ_k = inf {n : R(n) = -k}` and `λ_{τ_k} = LR[k]`

Deterministic statement for `ζ` with `R = (ZwalkN ζ ·).2` unbounded below.  Write `η_k` for the first time
`R ≤ -k` (equal to the first time `R = -k`, as `R` is downward skip-free).  The `k`-th edge of the
lower-right boundary is `λ_{η_k}` (`lrEntry_eta`), the `k`-th east vertex is its tail
(`eastVtx_eta`), every east vertex has an outgoing edge, so `x_k = λ_{η_k}^-` and `τ_k = η_k`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The second coordinate of the one-sided walk. -/
abbrev Rw2 (ζ : ℕ → Step) (n : ℕ) : ℤ := (ZwalkN ζ n).2

theorem Rw2_succ_ge (ζ : ℕ → Step) (n : ℕ) : Rw2 ζ n - 1 ≤ Rw2 ζ (n + 1) := by
  have := congrArg Prod.snd (ZwalkN_succ ζ n)
  simp only [Prod.snd_add] at this
  unfold Rw2
  rw [this]
  cases ζ n <;> simp [Step.vec] <;> omega

/-- The first time `R ≤ -k` (`0` if there is none). -/
noncomputable def eta (ζ : ℕ → Step) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, Rw2 ζ n ≤ -(k : ℤ) then Nat.find h else 0

theorem eta_spec {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    Rw2 ζ (eta ζ k) ≤ -(k : ℤ) ∧ ∀ j < eta ζ k, -(k : ℤ) < Rw2 ζ j := by
  classical
  have h := hR (-(k : ℤ))
  unfold eta
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h), fun j hj => not_le.mp (Nat.find_min h hj)⟩

theorem eta_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    Rw2 ζ (eta ζ k) = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := eta_spec hR k
  rcases Nat.eq_zero_or_pos (eta ζ k) with h0 | hpos
  · have h00 : Rw2 ζ 0 = 0 := by simp [Rw2, ZwalkN]
    rw [h0] at h1 ⊢
    omega
  · have := h2 (eta ζ k - 1) (by omega)
    have h3 := Rw2_succ_ge ζ (eta ζ k - 1)
    rw [Nat.sub_add_cancel hpos] at h3
    omega

theorem eta_zero (ζ : ℕ → Step) : eta ζ 0 = 0 := by
  classical
  unfold eta
  rw [dif_pos ⟨0, by simp [Rw2, ZwalkN]⟩]
  exact Nat.find_eq_zero _ |>.mpr (by simp [Rw2, ZwalkN])

/-- The length of the lower-right boundary. -/
abbrev LRn (ζ : ℕ → Step) (n : ℕ) : ℕ := (stageN ζ n).LR.length

theorem LRn_eq (ζ : ℕ → Step) (n : ℕ) : (LRn ζ n : ℤ) = - walkMin (Rw2 ζ) n + 1 :=
  LR_length_stageN ζ n

theorem LRn_mono (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) : LRn ζ a ≤ LRn ζ b :=
  (lemma_2_7_mono_LR ζ h).length_le

theorem LRn_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) : LRn ζ (eta ζ k) = k + 1 := by
  obtain ⟨h1, h2⟩ := eta_spec hR k
  have h3 := eta_eq hR k
  have hw : walkMin (Rw2 ζ) (eta ζ k) = Rw2 ζ (eta ζ k) :=
    walkMin_eq_of le_rfl (fun i hi => by
      rcases Nat.lt_or_ge i (eta ζ k) with h | h
      · have := h2 i h; omega
      · have : i = eta ζ k := by omega
        subst this; exact le_rfl)
  have := LRn_eq ζ (eta ζ k)
  omega

theorem LRn_lt_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k n : ℕ} (hn : n < eta ζ k) :
    LRn ζ n ≤ k := by
  obtain ⟨h1, h2⟩ := eta_spec hR k
  obtain ⟨j, hj, hw⟩ := walkMin_attained (Rw2 ζ) n
  have := h2 j (by omega)
  have := LRn_eq ζ n
  omega

theorem LR_step_cases (ζ : ℕ → Step) (n : ℕ) :
    (stageN ζ (n + 1)).LR = (stageN ζ n).LR ∨
      ((stageN ζ (n + 1)).LR = (stageN ζ n).LR ++ [lamId ζ (n + 1)] ∧ ζ n = Step.east ∧
        (stageN ζ n).UR = [] ∧
        ((stageN ζ (n + 1)).edge (lamId ζ (n + 1))).head = (stageN ζ n).nv) := by
  have hs : stageN ζ (n + 1) = (stageN ζ n).step (ζ n) := KState.stageN_succ ζ n
  cases hz : ζ n with
  | face x y =>
    left; rw [hs, hz]; exact KState.stepFace_LR _ x y
  | east =>
    have hstep : (stageN ζ n).step Step.east = (stageN ζ n).stepEast := rfl
    rw [hs, hz, hstep]
    cases hUR : (stageN ζ n).UR with
    | cons e UR' => left; exact (KState.stepEast_cons_fields _ e UR' hUR).2.2.2.1
    | nil =>
      right
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, -⟩ := KState.stepEast_nil_fields _ hUR
      have hact := KState.active_stepEast_nil hUR
      have hlam : lamId ζ (n + 1) = (stageN ζ n).E.length := by
        rw [KState.lamId_succ, hz, hstep]; exact hact
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [hLR, hlam]
      · rw [hlam, KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
        simp

end BipolarBusemann.Internal.Section4

end
