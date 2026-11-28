module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverRule

/-!
# Half-plane recovery (packet W1): the chain condition and its transport

`CondH A ρ k s`: the chain of `k` moves R3 from the root of `A` reads inside the radius-`ρ` ball (with the
one-sided face reads `phiL`, `phiR`) and the step R1 at its end is `s`.  The condition is a function of the
radius-`ρ` ball (`condH_ball_iff`) and is invariant under isomorphisms (`CondH.of_iso`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.LocalLimit.Ball

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- Everything read by R3 at the root `d` lies in the radius-`ρ` ball (with the reverse darts). -/
def ReadGoodS (A : RFMapOn D) (ρ : ℕ) (d : D) : Prop :=
  ∀ x ∈ rotSet (A.withRoot d) ∪ phiL (A.withRoot d), x ∈ A.Reach ρ ∧ A.edgeInv x ∈ A.Reach ρ

/-- Everything read by R1 at the root `d` lies in the radius-`ρ` ball (with the reverse darts). -/
def ReadGoodR (A : RFMapOn D) (ρ : ℕ) (d : D) : Prop :=
  ∀ x ∈ rotSet (A.withRoot d) ∪ phiR (A.withRoot d), x ∈ A.Reach ρ ∧ A.edgeInv x ∈ A.Reach ρ

/-- The chain of `k` moves R3 followed by R1 is read inside the radius-`ρ` ball and ends with `s`. -/
def CondH (A : RFMapOn D) (ρ k : ℕ) (s : Step) : Prop :=
  (∀ i < k, ∃ d, Rule.iter true A i = some d ∧ ReadGoodS A ρ d) ∧
    (∃ d, Rule.iter true A k = some d ∧ ReadGoodR A ρ d) ∧ Rule.stepOf true A k = some s

section Chain

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

theorem iterS_map (P : D → Prop) (hroot : ι A.root = B.root)
    (hag : ∀ d, P d → AgreeS (A.withRoot d) (B.withRoot (ι d)) ι) :
    ∀ k : ℕ, (∀ i < k, ∃ d, Rule.iter true A i = some d ∧ P d) →
      Rule.iter true B k = (Rule.iter true A k).map ι := by
  intro k
  induction k with
  | zero => intro _; simp [Rule.iter, hroot]
  | succ k ih =>
    intro hP
    obtain ⟨d, hd, hPd⟩ := hP k (Nat.lt_succ_self k)
    have ih' := ih (fun i hi => hP i (by omega))
    simp only [Rule.iter, ih', hd, Option.map_some, Option.bind_some]
    exact (hag d hPd).succ_eq

theorem AgreeS.readSet_subset (h : AgreeS A B ι) :
    rotSet B ∪ phiL B ⊆ ι '' (rotSet A ∪ phiL A) := by
  have hrs : rotSet B ⊆ ι '' rotSet A := by
    rintro x (hx | hx)
    · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
      have := h.toAgreeV.rot_iter root_mem_rotSet i
      refine ⟨_, this.1, ?_⟩
      rw [this.2, h.root, ← hi, Equiv.Perm.iterate_eq_pow]
    · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
      have := h.toAgreeV.rot_iter edgeRoot_mem_rotSet i
      refine ⟨_, this.1, ?_⟩
      rw [this.2, h.toAgreeV.edge_root, ← hi, Equiv.Perm.iterate_eq_pow]
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := hrs hx
    exact ⟨y, Or.inl hy, rfl⟩
  · obtain ⟨hc, hsc⟩ := hx
    have hcA : A.tail (A.phiPerm A.root) = false := by
      rw [← h.toAgreeV.tail_phi_root]; exact hc
    have hmem : A.root ∈ phiL A := ⟨hcA, Equiv.Perm.SameCycle.refl _ _⟩
    obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
    have := iter_transport _ _ ι (phiL A) (fun d hd => phiL_phi hd) h.phi hmem i
    refine ⟨_, Or.inr this.1, ?_⟩
    rw [this.2, h.root, ← hi, Equiv.Perm.iterate_eq_pow]

theorem AgreeR.readSet_subset (h : AgreeR A B ι) :
    rotSet B ∪ phiR B ⊆ ι '' (rotSet A ∪ phiR A) := by
  have hrs : rotSet B ⊆ ι '' rotSet A := by
    rintro x (hx | hx)
    · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
      have := h.toAgreeV.rot_iter root_mem_rotSet i
      refine ⟨_, this.1, ?_⟩
      rw [this.2, h.root, ← hi, Equiv.Perm.iterate_eq_pow]
    · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
      have := h.toAgreeV.rot_iter edgeRoot_mem_rotSet i
      refine ⟨_, this.1, ?_⟩
      rw [this.2, h.toAgreeV.edge_root, ← hi, Equiv.Perm.iterate_eq_pow]
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := hrs hx
    exact ⟨y, Or.inl hy, rfl⟩
  · obtain ⟨hc, hsc⟩ := hx
    have hcA : A.tail (A.phiPerm (A.edgeInv A.root)) = true := by
      rw [← h.toAgreeV.tail_phi_edgeRoot]; exact hc
    have hmem : A.edgeInv A.root ∈ phiR A := ⟨hcA, Equiv.Perm.SameCycle.refl _ _⟩
    obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
    have := iter_transport _ _ ι (phiR A) (fun d hd => phiR_phi hd) h.phi hmem i
    refine ⟨_, Or.inr this.1, ?_⟩
    rw [this.2, h.toAgreeV.edge_root, ← hi, Equiv.Perm.iterate_eq_pow]

theorem ReadGoodS.map {ρ : ℕ} {d : D} (hag : AgreeS (A.withRoot d) (B.withRoot (ι d)) ι)
    (hR : ∀ y ∈ A.Reach ρ, ι y ∈ B.Reach ρ) (h : ReadGoodS A ρ d) : ReadGoodS B ρ (ι d) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hag.readSet_subset hx
  obtain ⟨h1, h2⟩ := h y hy
  refine ⟨hR y h1, ?_⟩
  have e : B.edgeInv (ι y) = ι (A.edgeInv y) := by
    rcases hy with hy | hy
    · exact (hag.toAgreeV.edge y hy).symm
    · exact (hag.edgeL y hy).symm
  rw [e]
  exact hR _ h2

theorem ReadGoodR.map {ρ : ℕ} {d : D} (hag : AgreeR (A.withRoot d) (B.withRoot (ι d)) ι)
    (hR : ∀ y ∈ A.Reach ρ, ι y ∈ B.Reach ρ) (h : ReadGoodR A ρ d) : ReadGoodR B ρ (ι d) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hag.readSet_subset hx
  obtain ⟨h1, h2⟩ := h y hy
  refine ⟨hR y h1, ?_⟩
  have e : B.edgeInv (ι y) = ι (A.edgeInv y) := by
    rcases hy with hy | hy
    · exact (hag.toAgreeV.edge y hy).symm
    · exact (hag.edgeR y hy).symm
  rw [e]
  exact hR _ h2

end Chain

end BipolarBusemann.Internal.Section4.Recover

end

end
