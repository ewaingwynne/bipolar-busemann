module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Shift

/-!
# Half-plane recovery (packet W1): forward rules with one-sided face reads

In the half-plane map the faces next to the boundary edges are unbounded, so the face reads of the plane
condition `Rule.ReadGood` (which asks for the whole face orbits of the root and of its reverse) cannot hold
near the boundary.  The forward rules read less:

* the move R3 (`Rule.succ`) reads the orbit of the root under the face permutation only when `phi root` is a
  reverse dart (`phiL`), and otherwise only the rotation orbits;
* the step R1 (`Rule.step`) reads the orbit of the reverse of the root under the face permutation only when
  `phi (edgeInv root)` is a forward dart (`phiR`).

This file develops the condition `CondH` for the chain `R3^k` followed by `R1`, with these smaller read sets:
transport along agreeing maps, along balls (`condH_ball_iff`) and along isomorphisms (`CondH.of_iso`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.LocalLimit.Ball

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- The face orbit of the root, read by R3 when `phi root` is a reverse dart. -/
def phiL (A : RFMapOn D) : Set D :=
  {d | A.tail (A.phiPerm A.root) = false ∧ A.phiPerm.SameCycle A.root d}

/-- The face orbit of the reverse of the root, read by R1 when `phi (edgeInv root)` is a forward dart. -/
def phiR (A : RFMapOn D) : Set D :=
  {d | A.tail (A.phiPerm (A.edgeInv A.root)) = true ∧ A.phiPerm.SameCycle (A.edgeInv A.root) d}

theorem phiL_phi {A : RFMapOn D} {d : D} (hd : d ∈ phiL A) : A.phiPerm d ∈ phiL A :=
  ⟨hd.1, Rule.orbit_apply hd.2⟩

theorem phiR_phi {A : RFMapOn D} {d : D} (hd : d ∈ phiR A) : A.phiPerm d ∈ phiR A :=
  ⟨hd.1, Rule.orbit_apply hd.2⟩

theorem phi_eq_rotInv (A : RFMapOn D) (d : D) : A.phiPerm d = A.rot⁻¹ (A.edgeInv d) := rfl

theorem phi_edgeInv_root (A : RFMapOn D) : A.phiPerm (A.edgeInv A.root) = A.rot⁻¹ A.root := by
  rw [phi_eq_rotInv, A.inv_invol]

theorem phi_root_mem_rotSet (A : RFMapOn D) : A.phiPerm A.root ∈ rotSet A := by
  rw [phi_eq_rotInv]; exact rotSet_rot_inv _ edgeRoot_mem_rotSet

theorem phi_edgeRoot_mem_rotSet (A : RFMapOn D) : A.phiPerm (A.edgeInv A.root) ∈ rotSet A := by
  rw [phi_edgeInv_root]; exact rotSet_rot_inv _ root_mem_rotSet

/-- Agreement of the data read at the vertices of the root edge. -/
structure AgreeV (A : RFMapOn D) (B : RFMapOn D') (ι : D → D') : Prop where
  root : ι A.root = B.root
  edge : ∀ d ∈ rotSet A, ι (A.edgeInv d) = B.edgeInv (ι d)
  tail : ∀ d ∈ rotSet A, B.tail (ι d) = A.tail d
  rot : ∀ d ∈ rotSet A, ι (A.rot d) = B.rot (ι d)

/-- Agreement of the data read by R3. -/
structure AgreeS (A : RFMapOn D) (B : RFMapOn D') (ι : D → D') : Prop extends AgreeV A B ι where
  edgeL : ∀ d ∈ phiL A, ι (A.edgeInv d) = B.edgeInv (ι d)
  tailL : ∀ d ∈ phiL A, B.tail (ι d) = A.tail d
  phi : ∀ d ∈ phiL A, ι (A.phiPerm d) = B.phiPerm (ι d)

/-- Agreement of the data read by R1. -/
structure AgreeR (A : RFMapOn D) (B : RFMapOn D') (ι : D → D') : Prop extends AgreeV A B ι where
  edgeR : ∀ d ∈ phiR A, ι (A.edgeInv d) = B.edgeInv (ι d)
  tailR : ∀ d ∈ phiR A, B.tail (ι d) = A.tail d
  phi : ∀ d ∈ phiR A, ι (A.phiPerm d) = B.phiPerm (ι d)
  inj : Set.InjOn ι (phiR A)

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

theorem AgreeV.edge_root (h : AgreeV A B ι) : ι (A.edgeInv A.root) = B.edgeInv B.root := by
  rw [h.edge A.root root_mem_rotSet, h.root]

theorem AgreeV.rot_inv (h : AgreeV A B ι) {d : D} (hd : d ∈ rotSet A) :
    ι (A.rot⁻¹ d) = B.rot⁻¹ (ι d) := by
  have h1 := h.rot _ (rotSet_rot_inv d hd)
  have h2 : A.rot (A.rot⁻¹ d) = d := by simp
  rw [h2] at h1
  rw [h1]; simp

theorem AgreeV.rot_iter (h : AgreeV A B ι) {x : D} (hx : x ∈ rotSet A) (i : ℕ) :
    (⇑A.rot)^[i] x ∈ rotSet A ∧ ι ((⇑A.rot)^[i] x) = (⇑B.rot)^[i] (ι x) :=
  iter_transport _ _ ι (rotSet A) rotSet_rot h.rot hx i

theorem AgreeV.rotInv_iter (h : AgreeV A B ι) {x : D} (hx : x ∈ rotSet A) (i : ℕ) :
    (⇑A.rot⁻¹)^[i] x ∈ rotSet A ∧ ι ((⇑A.rot⁻¹)^[i] x) = (⇑B.rot⁻¹)^[i] (ι x) :=
  iter_transport _ _ ι (rotSet A) rotSet_rot_inv (fun _ hd => h.rot_inv hd) hx i

theorem AgreeV.tail_root (h : AgreeV A B ι) : B.tail B.root = A.tail A.root := by
  rw [← h.root]; exact h.tail A.root root_mem_rotSet

theorem AgreeV.phi_root (h : AgreeV A B ι) : B.phiPerm B.root = ι (A.phiPerm A.root) := by
  rw [phi_eq_rotInv, phi_eq_rotInv, h.rot_inv edgeRoot_mem_rotSet, h.edge_root]

theorem AgreeV.phi_edgeRoot (h : AgreeV A B ι) :
    B.phiPerm (B.edgeInv B.root) = ι (A.phiPerm (A.edgeInv A.root)) := by
  rw [phi_edgeInv_root, phi_edgeInv_root, h.rot_inv root_mem_rotSet, h.root]

theorem AgreeV.tail_phi_root (h : AgreeV A B ι) :
    B.tail (B.phiPerm B.root) = A.tail (A.phiPerm A.root) := by
  rw [h.phi_root]; exact h.tail _ (phi_root_mem_rotSet A)

theorem AgreeV.tail_phi_edgeRoot (h : AgreeV A B ι) :
    B.tail (B.phiPerm (B.edgeInv B.root)) = A.tail (A.phiPerm (A.edgeInv A.root)) := by
  rw [h.phi_edgeRoot]; exact h.tail _ (phi_edgeRoot_mem_rotSet A)

/-- **R3 on agreeing maps.** -/
theorem AgreeS.succ_eq (h : AgreeS A B ι) : Rule.succ B = (Rule.succ A).map ι := by
  have h2 := h.toAgreeV.tail_phi_root
  by_cases ht : A.tail A.root = false
  · simp [Rule.succ, h.toAgreeV.tail_root, ht]
  · have ht' : A.tail A.root = true := by simpa using ht
    by_cases ht2 : A.tail (A.phiPerm A.root) = false
    · have hmem : A.root ∈ phiL A := ⟨ht2, Equiv.Perm.SameCycle.refl _ _⟩
      have hit : ∀ i, (⇑A.phiPerm)^[i] A.root ∈ phiL A ∧
          ι ((⇑A.phiPerm)^[i] A.root) = (⇑B.phiPerm)^[i] B.root := by
        intro i
        have := iter_transport _ _ ι (phiL A) (fun d hd => phiL_phi hd) h.phi hmem i
        rwa [h.root] at this
      have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.phiPerm)^[i + 1] B.root) = true) =
          Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true) := by
        congr 1
        funext i
        have := hit (i + 1)
        rw [← this.2, h.tailL _ this.1]
      simp only [Rule.succ, h.toAgreeV.tail_root, h2, ht', ht2, hfi, Bool.true_eq_false,
        ↓reduceIte, Option.map_some]
      congr 1
      have := hit (Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true))
      rw [← this.2, h.edgeL _ this.1]
    · have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.rot⁻¹)^[i] (B.edgeInv B.root)) = false) =
          Rule.firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) := by
        congr 1
        funext i
        have := h.toAgreeV.rotInv_iter edgeRoot_mem_rotSet i
        rw [← h.toAgreeV.edge_root, ← this.2, h.toAgreeV.tail _ this.1]
      simp only [Rule.succ, h.toAgreeV.tail_root, h2, ht', ht2, hfi, Bool.true_eq_false,
        ↓reduceIte, Option.map_some]
      congr 1
      have := h.toAgreeV.rotInv_iter edgeRoot_mem_rotSet
        (Rule.firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) - 1)
      rw [← h.toAgreeV.edge_root, ← this.2]

theorem AgreeR.card_orbit (h : AgreeR A B ι) (hc : A.tail (A.phiPerm (A.edgeInv A.root)) = true)
    (b : Bool)
    [DecidablePred fun d => A.phiPerm.SameCycle (A.edgeInv A.root) d ∧ A.tail d = b]
    [DecidablePred fun d => B.phiPerm.SameCycle (B.edgeInv B.root) d ∧ B.tail d = b] :
    (Finset.univ.filter (fun d => B.phiPerm.SameCycle (B.edgeInv B.root) d ∧ B.tail d = b)).card =
    (Finset.univ.filter (fun d => A.phiPerm.SameCycle (A.edgeInv A.root) d ∧ A.tail d = b)).card := by
  have hmem : A.edgeInv A.root ∈ phiR A := ⟨hc, Equiv.Perm.SameCycle.refl _ _⟩
  have hit : ∀ i, (⇑A.phiPerm)^[i] (A.edgeInv A.root) ∈ phiR A ∧
      ι ((⇑A.phiPerm)^[i] (A.edgeInv A.root)) = (⇑B.phiPerm)^[i] (B.edgeInv B.root) := by
    intro i
    have := iter_transport _ _ ι (phiR A) (fun d hd => phiR_phi hd) h.phi hmem i
    rwa [h.toAgreeV.edge_root] at this
  symm
  refine Finset.card_bij (fun d _ => ι d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨hsc, ht⟩ := hd
    obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
    have := hit k
    rw [← Equiv.Perm.iterate_eq_pow] at hk
    rw [hk] at this
    refine ⟨⟨k, ?_⟩, ?_⟩
    · rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← this.2]
    · rw [h.tailR d (by rw [← hk]; exact (hit k).1), ht]
  · intro d hd d' hd' hdd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact h.inj ⟨hc, hd.1⟩ ⟨hc, hd'.1⟩ hdd
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    obtain ⟨hsc, ht⟩ := hd'
    obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
    rw [← Equiv.Perm.iterate_eq_pow] at hk
    have := hit k
    refine ⟨(⇑A.phiPerm)^[k] (A.edgeInv A.root), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩, ?_⟩
      rw [← h.tailR _ this.1, this.2, hk]
      exact ht
    · show ι _ = d'
      rw [this.2, hk]

/-- **R1 on agreeing maps.** -/
theorem AgreeR.step_eq (h : AgreeR A B ι) : Rule.step B = Rule.step A := by
  have h2 := h.toAgreeV.tail_phi_edgeRoot
  by_cases hc : A.tail (A.phiPerm (A.edgeInv A.root)) = true
  · have hnf := h.card_orbit hc true
    have hnb := h.card_orbit hc false
    simp only [Rule.step, h.toAgreeV.tail_root, h2, hnf, hnb]
  · have hc' : A.tail (A.phiPerm (A.edgeInv A.root)) = false := by simpa using hc
    simp only [Rule.step, h.toAgreeV.tail_root, h2, hc', ↓reduceIte]

end BipolarBusemann.Internal.Section4.Recover

end

end
