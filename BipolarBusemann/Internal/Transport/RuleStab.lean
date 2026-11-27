module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleDef

/-!
# Stabilisation of the rules under embeddings (packet LL-T1, deliverable T2)

The rules `Rule.step`, `Rule.pred`, `Rule.succ` read only the darts at the tail `s` and at the head `T` of
the root edge (the rotation orbits of the root and of its reverse) and the darts of the two faces adjacent to
the root edge (the `phi`-orbits of the root and of its reverse).  A map `ι` between rooted rotation systems
which preserves the root, `edgeInv`, the orientation, `rot` on the vertex orbits and `phi` on the face orbits
(injectively on the face orbit of the reverse of the root) leaves all three rules unchanged.
-/

@[expose] public section

namespace BipolarBusemann

namespace Rule

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- The darts at the tail and at the head of the root edge. -/
def rotSet (A : RFMapOn D) : Set D :=
  {d | A.rot.SameCycle A.root d} ∪ {d | A.rot.SameCycle (A.edgeInv A.root) d}

/-- The darts of the faces on the left and on the right of the root edge. -/
def phiSet (A : RFMapOn D) : Set D :=
  {d | A.phiPerm.SameCycle (A.edgeInv A.root) d} ∪ {d | A.phiPerm.SameCycle A.root d}

/-- The map `ι : A → B` preserves everything the rules read. -/
structure Agree (A : RFMapOn D) (B : RFMapOn D') (ι : D → D') : Prop where
  root : ι A.root = B.root
  edge : ∀ d ∈ rotSet A ∪ phiSet A, ι (A.edgeInv d) = B.edgeInv (ι d)
  tail : ∀ d ∈ rotSet A ∪ phiSet A, B.tail (ι d) = A.tail d
  rot : ∀ d ∈ rotSet A, ι (A.rot d) = B.rot (ι d)
  phi : ∀ d ∈ phiSet A, ι (A.phiPerm d) = B.phiPerm (ι d)
  inj : Set.InjOn ι {d | A.phiPerm.SameCycle (A.edgeInv A.root) d}

/-- Non-vacuity: every rooted rotation system agrees with itself along the identity. -/
theorem Agree.refl (A : RFMapOn D) : Agree A A id :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Set.injOn_id _⟩

theorem iter_transport {α β : Type} (f : α → α) (g : β → β) (ι : α → β) (S : Set α)
    (hS : ∀ d ∈ S, f d ∈ S) (hc : ∀ d ∈ S, ι (f d) = g (ι d)) {x : α} (hx : x ∈ S) (i : ℕ) :
    f^[i] x ∈ S ∧ ι (f^[i] x) = g^[i] (ι x) := by
  induction i with
  | zero => exact ⟨hx, rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hS _ ih.1, by rw [hc _ ih.1, ih.2]⟩

theorem orbit_apply {σ : Equiv.Perm D} {x d : D} (h : σ.SameCycle x d) : σ.SameCycle x (σ d) :=
  Equiv.Perm.sameCycle_apply_right.mpr h

theorem orbit_inv_apply {σ : Equiv.Perm D} {x d : D} (h : σ.SameCycle x d) :
    σ.SameCycle x (σ⁻¹ d) :=
  h.trans ⟨-1, by simp⟩

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

theorem rotSet_rot (d : D) (hd : d ∈ rotSet A) : A.rot d ∈ rotSet A := by
  rcases hd with h | h
  · exact Or.inl (orbit_apply h)
  · exact Or.inr (orbit_apply h)

theorem rotSet_rot_inv (d : D) (hd : d ∈ rotSet A) : A.rot⁻¹ d ∈ rotSet A := by
  rcases hd with h | h
  · exact Or.inl (orbit_inv_apply h)
  · exact Or.inr (orbit_inv_apply h)

theorem phiSet_phi (d : D) (hd : d ∈ phiSet A) : A.phiPerm d ∈ phiSet A := by
  rcases hd with h | h
  · exact Or.inl (orbit_apply h)
  · exact Or.inr (orbit_apply h)

theorem root_mem_rotSet : A.root ∈ rotSet A := Or.inl (Equiv.Perm.SameCycle.refl _ _)

theorem edgeRoot_mem_rotSet : A.edgeInv A.root ∈ rotSet A := Or.inr (Equiv.Perm.SameCycle.refl _ _)

theorem edgeRoot_mem_phiSet : A.edgeInv A.root ∈ phiSet A := Or.inl (Equiv.Perm.SameCycle.refl _ _)

theorem root_mem_phiSet : A.root ∈ phiSet A := Or.inr (Equiv.Perm.SameCycle.refl _ _)

theorem Agree.edge_root (h : Agree A B ι) : ι (A.edgeInv A.root) = B.edgeInv B.root := by
  rw [h.edge A.root (Or.inl root_mem_rotSet), h.root]

theorem Agree.rot_inv (h : Agree A B ι) {d : D} (hd : d ∈ rotSet A) :
    ι (A.rot⁻¹ d) = B.rot⁻¹ (ι d) := by
  have h1 := h.rot _ (rotSet_rot_inv d hd)
  have h2 : A.rot (A.rot⁻¹ d) = d := by simp
  rw [h2] at h1
  rw [h1]; simp

theorem Agree.phi_iter (h : Agree A B ι) {x : D} (hx : x ∈ phiSet A) (i : ℕ) :
    (⇑A.phiPerm)^[i] x ∈ phiSet A ∧ ι ((⇑A.phiPerm)^[i] x) = (⇑B.phiPerm)^[i] (ι x) :=
  iter_transport _ _ ι (phiSet A) phiSet_phi h.phi hx i

theorem Agree.rot_iter (h : Agree A B ι) {x : D} (hx : x ∈ rotSet A) (i : ℕ) :
    (⇑A.rot)^[i] x ∈ rotSet A ∧ ι ((⇑A.rot)^[i] x) = (⇑B.rot)^[i] (ι x) :=
  iter_transport _ _ ι (rotSet A) rotSet_rot h.rot hx i

theorem Agree.rotInv_iter (h : Agree A B ι) {x : D} (hx : x ∈ rotSet A) (i : ℕ) :
    (⇑A.rot⁻¹)^[i] x ∈ rotSet A ∧ ι ((⇑A.rot⁻¹)^[i] x) = (⇑B.rot⁻¹)^[i] (ι x) :=
  iter_transport _ _ ι (rotSet A) rotSet_rot_inv (fun _ hd => h.rot_inv hd) hx i

theorem Agree.tail_root (h : Agree A B ι) : B.tail B.root = A.tail A.root := by
  rw [← h.root]; exact h.tail A.root (Or.inl root_mem_rotSet)

theorem Agree.phi_edgeRoot (h : Agree A B ι) :
    B.phiPerm (B.edgeInv B.root) = ι (A.phiPerm (A.edgeInv A.root)) := by
  rw [h.phi _ edgeRoot_mem_phiSet, h.edge_root]

theorem Agree.phi_root (h : Agree A B ι) : B.phiPerm B.root = ι (A.phiPerm A.root) := by
  rw [h.phi _ root_mem_phiSet, h.root]

theorem Agree.card_orbit (h : Agree A B ι) (b : Bool)
    [DecidablePred fun d => A.phiPerm.SameCycle (A.edgeInv A.root) d ∧ A.tail d = b]
    [DecidablePred fun d => B.phiPerm.SameCycle (B.edgeInv B.root) d ∧ B.tail d = b] :
    (Finset.univ.filter (fun d => B.phiPerm.SameCycle (B.edgeInv B.root) d ∧ B.tail d = b)).card =
    (Finset.univ.filter (fun d => A.phiPerm.SameCycle (A.edgeInv A.root) d ∧ A.tail d = b)).card := by
  symm
  refine Finset.card_bij (fun d _ => ι d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨hsc, ht⟩ := hd
    obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
    have := (h.phi_iter edgeRoot_mem_phiSet k)
    rw [← Equiv.Perm.iterate_eq_pow] at hk
    rw [hk] at this
    refine ⟨⟨k, ?_⟩, ?_⟩
    · rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← h.edge_root, ← this.2]
    · rw [h.tail d (Or.inr this.1), ht]
  · intro d hd d' hd' hdd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact h.inj hd.1 hd'.1 hdd
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    obtain ⟨hsc, ht⟩ := hd'
    obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
    rw [← Equiv.Perm.iterate_eq_pow] at hk
    have := (h.phi_iter edgeRoot_mem_phiSet k)
    refine ⟨(⇑A.phiPerm)^[k] (A.edgeInv A.root), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩, ?_⟩
      rw [← h.tail _ (Or.inr this.1), this.2, h.edge_root, hk]
      exact ht
    · show ι _ = d'
      rw [this.2, h.edge_root, hk]

/-- **T2 (R1).**  The step read from `B` is the step read from `A`. -/
theorem Agree.step_eq (h : Agree A B ι) : Rule.step B = Rule.step A := by
  have hnf := h.card_orbit true
  have hnb := h.card_orbit false
  have h2 : B.tail (B.phiPerm (B.edgeInv B.root)) = A.tail (A.phiPerm (A.edgeInv A.root)) := by
    rw [h.phi_edgeRoot]
    exact h.tail _ (Or.inr (phiSet_phi _ edgeRoot_mem_phiSet))
  simp only [Rule.step, h.tail_root, h2, hnf, hnb]

/-- **T2 (R2).**  The predecessor read from `B` is the image of the predecessor read from `A`. -/
theorem Agree.pred_eq (h : Agree A B ι) : Rule.pred B = (Rule.pred A).map ι := by
  have hs := h.step_eq
  unfold Rule.pred
  rw [hs]
  cases hA : Rule.step A with
  | none => rfl
  | some st =>
    cases st with
    | east =>
      have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.rot)^[i] B.root) = false) =
          Rule.firstIdx (fun i => A.tail ((⇑A.rot)^[i] A.root) = false) := by
        congr 1
        funext i
        have := h.rot_iter root_mem_rotSet i
        rw [← h.root, ← this.2, h.tail _ (Or.inl this.1)]
      simp only [Option.map_some, hfi]
      congr 1
      have := h.rot_iter root_mem_rotSet
        (Rule.firstIdx (fun i => A.tail ((⇑A.rot)^[i] A.root) = false))
      rw [← h.root, ← this.2, h.edge _ (Or.inl this.1)]
    | face x y =>
      have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.phiPerm)^[i] (B.edgeInv B.root)) = false) =
          Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i] (A.edgeInv A.root)) = false) := by
        congr 1
        funext i
        have := h.phi_iter edgeRoot_mem_phiSet i
        rw [← h.edge_root, ← this.2, h.tail _ (Or.inr this.1)]
      simp only [Option.map_some, hfi]
      congr 1
      have := h.phi_iter edgeRoot_mem_phiSet
        (Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i] (A.edgeInv A.root)) = false) - 1)
      rw [← h.edge_root, ← this.2]

/-- **T2 (R3).**  The successor read from `B` is the image of the successor read from `A`. -/
theorem Agree.succ_eq (h : Agree A B ι) : Rule.succ B = (Rule.succ A).map ι := by
  have h2 : B.tail (B.phiPerm B.root) = A.tail (A.phiPerm A.root) := by
    rw [h.phi_root]; exact h.tail _ (Or.inr (phiSet_phi _ root_mem_phiSet))
  by_cases ht : A.tail A.root = false
  · simp [Rule.succ, h.tail_root, ht]
  · have ht' : A.tail A.root = true := by simpa using ht
    by_cases ht2 : A.tail (A.phiPerm A.root) = false
    · have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.phiPerm)^[i + 1] B.root) = true) =
          Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true) := by
        congr 1
        funext i
        have := h.phi_iter root_mem_phiSet (i + 1)
        rw [← h.root, ← this.2, h.tail _ (Or.inr this.1)]
      simp only [Rule.succ, h.tail_root, h2, ht', ht2, hfi, Bool.true_eq_false, ↓reduceIte, Option.map_some]
      congr 1
      have := h.phi_iter root_mem_phiSet
        (Rule.firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true))
      rw [← h.root, ← this.2, h.edge _ (Or.inr this.1)]
    · have hfi : Rule.firstIdx (fun i => B.tail ((⇑B.rot⁻¹)^[i] (B.edgeInv B.root)) = false) =
          Rule.firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) := by
        congr 1
        funext i
        have := h.rotInv_iter edgeRoot_mem_rotSet i
        rw [← h.edge_root, ← this.2, h.tail _ (Or.inl this.1)]
      simp only [Rule.succ, h.tail_root, h2, ht', ht2, hfi, Bool.true_eq_false, ↓reduceIte, Option.map_some]
      congr 1
      have := h.rotInv_iter edgeRoot_mem_rotSet
        (Rule.firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) - 1)
      rw [← h.edge_root, ← this.2]

end Rule

end BipolarBusemann

end
