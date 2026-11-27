module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleStab
public import BipolarBusemann.Internal.LocalLimit.BallEmbed

/-!
# Chains of rules, and their transport along balls and isomorphisms (packet LL-T2)

The rules `Rule.step`, `Rule.pred`, `Rule.succ` of LL-T1 are applied along a chain of re-rootings of one finite
rooted rotation system `A`: `iter fw A k` is the root dart after `k` moves (`fw = true`: `Rule.succ`, the root
shift R3; `fw = false`: `Rule.pred`, R2), and `stepOf fw A k` is the step `Rule.step` read at that root.

`ReadGood A ρ d` says that everything the rules read at the root `d` (the rotation orbits and the face orbits of
`d` and of its reverse) lies in `A.Reach ρ`, with its reverse darts.  `CondStep fw A ρ k s` packages "all `k + 1`
roots of the chain are good at radius `ρ`, and the step at the last root is `s`".

Main results:

* `CondStep.map`: the condition is transported along a family of `Agree` maps;
* `condStep_ball_iff`: `CondStep fw (A.ball ρ) ρ k s ↔ CondStep fw A ρ k s`, so the condition is a function of
  the radius-`ρ` ball;
* `CondStep.of_iso`: it is invariant under isomorphisms of rooted systems.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

/-- Re-root a rotation system at the dart `d`. -/
def RFMapOn.withRoot {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (d : D) : RFMapOn D :=
  { A with root := d }

@[simp] theorem RFMapOn.withRoot_root {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (d : D) :
    (A.withRoot d).root = d := rfl

namespace Rule

open Internal.LocalLimit.Ball

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- One move of the chain: R3 (`fw = true`) or R2 (`fw = false`). -/
def mvOf (fw : Bool) (A : RFMapOn D) : Option D := if fw then Rule.succ A else Rule.pred A

/-- The root after `k` moves, starting from the root of `A`. -/
def iter (fw : Bool) (A : RFMapOn D) : ℕ → Option D
  | 0 => some A.root
  | k + 1 => (iter fw A k).bind fun d => mvOf fw (A.withRoot d)

/-- The step read at the root after `k` moves. -/
def stepOf (fw : Bool) (A : RFMapOn D) (k : ℕ) : Option Step :=
  (iter fw A k).bind fun d => Rule.step (A.withRoot d)

/-- Everything read by the rules at the root `d` lies in `A.Reach ρ` (and so do the reverse darts). -/
def ReadGood (A : RFMapOn D) (ρ : ℕ) (d : D) : Prop :=
  ∀ x ∈ rotSet (A.withRoot d) ∪ phiSet (A.withRoot d), x ∈ A.Reach ρ ∧ A.edgeInv x ∈ A.Reach ρ

/-- All roots `0, …, k` of the chain are good. -/
def GoodIter (fw : Bool) (A : RFMapOn D) (ρ k : ℕ) : Prop :=
  ∀ i ≤ k, ∃ d, iter fw A i = some d ∧ ReadGood A ρ d

/-- The condition: the chain of `k` moves is read inside the radius-`ρ` ball and ends with the step `s`. -/
def CondStep (fw : Bool) (A : RFMapOn D) (ρ k : ℕ) (s : Step) : Prop :=
  GoodIter fw A ρ k ∧ stepOf fw A k = some s

/-! ### Agreement and read sets -/

section Agree

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

theorem Agree.mvOf_eq (fw : Bool) (h : Agree A B ι) : mvOf fw B = (mvOf fw A).map ι := by
  cases fw
  · exact h.pred_eq
  · exact h.succ_eq

theorem Agree.rotSet_subset (h : Agree A B ι) : rotSet B ⊆ ι '' rotSet A := by
  rintro x (hx | hx)
  · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
    have := h.rot_iter root_mem_rotSet i
    refine ⟨_, this.1, ?_⟩
    rw [this.2, h.root, ← hi, Equiv.Perm.iterate_eq_pow]
  · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
    have := h.rot_iter edgeRoot_mem_rotSet i
    refine ⟨_, this.1, ?_⟩
    rw [this.2, h.edge_root, ← hi, Equiv.Perm.iterate_eq_pow]

theorem Agree.phiSet_subset (h : Agree A B ι) : phiSet B ⊆ ι '' phiSet A := by
  rintro x (hx | hx)
  · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
    have := h.phi_iter edgeRoot_mem_phiSet i
    refine ⟨_, this.1, ?_⟩
    rw [this.2, h.edge_root, ← hi, Equiv.Perm.iterate_eq_pow]
  · obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
    have := h.phi_iter root_mem_phiSet i
    refine ⟨_, this.1, ?_⟩
    rw [this.2, h.root, ← hi, Equiv.Perm.iterate_eq_pow]

theorem readSet_subset (h : Agree A B ι) :
    rotSet B ∪ phiSet B ⊆ ι '' (rotSet A ∪ phiSet A) := by
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := h.rotSet_subset hx
    exact ⟨y, Or.inl hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := h.phiSet_subset hx
    exact ⟨y, Or.inr hy, rfl⟩

/-- An isomorphism of rooted systems is an `Agree` map. -/
theorem Agree.ofIso (φ : RFIso A B) : Agree A B φ.e := by
  have hphi : ∀ z, φ.e (A.rot⁻¹ z) = B.rot⁻¹ (φ.e z) := by
    intro z
    have := φ.rot (A.rot⁻¹ z)
    rw [show A.rot (A.rot⁻¹ z) = z by simp] at this
    rw [this]; simp
  refine ⟨φ.root, fun d _ => φ.edgeInv d, fun d _ => (φ.tail d).symm, fun d _ => φ.rot d, ?_,
    fun x _ y _ h => φ.e.injective h⟩
  intro d _
  show φ.e (A.rot⁻¹ (A.edgeInv d)) = B.rot⁻¹ (B.edgeInv (φ.e d))
  rw [hphi, φ.edgeInv]

end Agree

def withRoot_iso {A : RFMapOn D} {B : RFMapOn D'} (φ : RFIso A B) (d : D) :
    RFIso (A.withRoot d) (B.withRoot (φ.e d)) :=
  { e := φ.e, edgeInv := φ.edgeInv, rot := φ.rot, missing := φ.missing, tail := φ.tail, root := rfl }

/-! ### Chains along an `Agree` family -/

section Chain

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

theorem iter_map_of_agree (fw : Bool) (P : D → Prop) (hroot : ι A.root = B.root)
    (hag : ∀ d, P d → Agree (A.withRoot d) (B.withRoot (ι d)) ι) :
    ∀ k : ℕ, (∀ i < k, ∃ d, iter fw A i = some d ∧ P d) →
      iter fw B k = (iter fw A k).map ι := by
  intro k
  induction k with
  | zero => intro _; simp [iter, hroot]
  | succ k ih =>
    intro hP
    obtain ⟨d, hd, hPd⟩ := hP k (Nat.lt_succ_self k)
    have ih' := ih (fun i hi => hP i (by omega))
    simp only [iter, ih', hd, Option.map_some, Option.bind_some]
    exact (hag d hPd).mvOf_eq fw

theorem stepOf_eq_of_agree (fw : Bool) (P : D → Prop) (hroot : ι A.root = B.root)
    (hag : ∀ d, P d → Agree (A.withRoot d) (B.withRoot (ι d)) ι) (k : ℕ)
    (hP : ∀ i ≤ k, ∃ d, iter fw A i = some d ∧ P d) :
    stepOf fw B k = stepOf fw A k := by
  have h1 := iter_map_of_agree fw P hroot hag k (fun i hi => hP i hi.le)
  obtain ⟨d, hd, hPd⟩ := hP k le_rfl
  simp only [stepOf, h1, hd, Option.map_some, Option.bind_some]
  exact (hag d hPd).step_eq

theorem ReadGood.map {ρ : ℕ} {d : D} (hag : Agree (A.withRoot d) (B.withRoot (ι d)) ι)
    (hR : ∀ y ∈ A.Reach ρ, ι y ∈ B.Reach ρ) (h : ReadGood A ρ d) : ReadGood B ρ (ι d) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := readSet_subset hag hx
  obtain ⟨h1, h2⟩ := h y hy
  refine ⟨hR y h1, ?_⟩
  have e : B.edgeInv (ι y) = ι (A.edgeInv y) := (hag.edge y hy).symm
  rw [e]
  exact hR _ h2

/-- Transport of the condition along an `Agree` family. -/
theorem CondStep.map {fw : Bool} {ρ k : ℕ} {s : Step} (hroot : ι A.root = B.root)
    (hag : ∀ d, ReadGood A ρ d → Agree (A.withRoot d) (B.withRoot (ι d)) ι)
    (hR : ∀ y ∈ A.Reach ρ, ι y ∈ B.Reach ρ) (h : CondStep fw A ρ k s) :
    CondStep fw B ρ k s := by
  obtain ⟨hg, hs⟩ := h
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨d, hd, hgd⟩ := hg i hi
    have h1 := iter_map_of_agree fw (ReadGood A ρ) hroot hag i
      (fun j hj => hg j (by omega))
    exact ⟨ι d, by rw [h1, hd]; rfl, hgd.map (hag d hgd) hR⟩
  · rw [stepOf_eq_of_agree fw (ReadGood A ρ) hroot hag k (fun i hi => hg i hi)]
    exact hs

end Chain

/-! ### Balls -/

section Ball

open Classical

variable (A : RFMapOn D) (ρ : ℕ)

/-- The inclusion of the darts into the stub ball (junk outside). -/
def ballEmb : D → {d // d ∈ A.Keep ρ} := fun d =>
  if h : d ∈ A.Keep ρ then ⟨d, h⟩ else ⟨A.root, Or.inl (root_mem_Reach A ρ)⟩

theorem ballEmb_of_mem {d : D} (h : d ∈ A.Keep ρ) : ballEmb A ρ d = ⟨d, h⟩ := by
  simp [ballEmb, h]

theorem Reach_sub_Keep {d : D} (h : d ∈ A.Reach ρ) : d ∈ A.Keep ρ := Or.inl h

theorem edgeInv_mem_Keep {d : D} (h : d ∈ A.Reach ρ) : A.edgeInv d ∈ A.Keep ρ :=
  Or.inr ⟨d, h, rfl⟩

theorem ball_rot_val (d : {d // d ∈ A.Keep ρ}) :
    ((A.ball ρ).rot d).1 = if d.1 ∈ A.Reach ρ then A.rot d.1 else d.1 := by
  by_cases h : d.1 ∈ A.Reach ρ <;> simp [RFMapOn.ball, h]

theorem ball_rotSymm_val (d : {d // d ∈ A.Keep ρ}) :
    ((A.ball ρ).rot.symm d).1 = if d.1 ∈ A.Reach ρ then A.rot.symm d.1 else d.1 := by
  by_cases h : d.1 ∈ A.Reach ρ <;> simp [RFMapOn.ball, h]

theorem ball_rot_of_mem {d : D} (hd : d ∈ A.Reach ρ) :
    (A.ball ρ).rot ⟨d, Or.inl hd⟩ = ⟨A.rot d, Or.inl ((Reach_rot_iff A ρ d).1 hd)⟩ := by
  apply Subtype.ext
  rw [ball_rot_val]
  simp [hd]

theorem Reach_rotInv {s : ℕ} {d : D} (hd : d ∈ A.Reach s) : A.rot⁻¹ d ∈ A.Reach s := by
  refine (Reach_rot_iff A s (A.rot⁻¹ d)).2 ?_
  simpa using hd

theorem ball_rotInv_val_of_mem {d : D} (hd : d ∈ A.Reach ρ) :
    (((A.ball ρ).rot⁻¹) ⟨d, Or.inl hd⟩).1 = A.rot⁻¹ d := by
  show ((A.ball ρ).rot.symm ⟨d, Or.inl hd⟩).1 = _
  rw [ball_rotSymm_val]
  simp [hd]

theorem ball_edgeInv_val (d : {d // d ∈ A.Keep ρ}) : ((A.ball ρ).edgeInv d).1 = A.edgeInv d.1 := rfl

theorem ballEmb_rot {d : D} (hd : d ∈ A.Reach ρ) :
    ballEmb A ρ (A.rot d) = (A.ball ρ).rot (ballEmb A ρ d) := by
  rw [ballEmb_of_mem A ρ (Or.inl hd), ballEmb_of_mem A ρ (Or.inl ((Reach_rot_iff A ρ d).1 hd))]
  exact (ball_rot_of_mem A ρ hd).symm

theorem ballEmb_edgeInv {d : D} (hd : d ∈ A.Reach ρ) :
    ballEmb A ρ (A.edgeInv d) = (A.ball ρ).edgeInv (ballEmb A ρ d) := by
  rw [ballEmb_of_mem A ρ (Or.inl hd), ballEmb_of_mem A ρ (edgeInv_mem_Keep A ρ hd)]
  rfl

theorem ball_Reach_emb {y : D} (hy : y ∈ A.Reach ρ) : ballEmb A ρ y ∈ (A.ball ρ).Reach ρ := by
  have h := Reach_image A (A.ball ρ) ρ (ballEmb A ρ) (fun d hd => ballEmb_rot A ρ hd)
    (fun d hd => ballEmb_edgeInv A ρ hd)
    (by rw [ballEmb_of_mem A ρ (Or.inl (root_mem_Reach A ρ))]; rfl) ρ le_rfl
  rw [h]
  exact ⟨y, hy, rfl⟩

theorem ball_Reach_val {x : {d // d ∈ A.Keep ρ}} (hx : x ∈ (A.ball ρ).Reach ρ) : x.1 ∈ A.Reach ρ := by
  have h := Reach_image A (A.ball ρ) ρ (ballEmb A ρ) (fun d hd => ballEmb_rot A ρ hd)
    (fun d hd => ballEmb_edgeInv A ρ hd)
    (by rw [ballEmb_of_mem A ρ (Or.inl (root_mem_Reach A ρ))]; rfl) ρ le_rfl
  rw [h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [ballEmb_of_mem A ρ (Or.inl hy)]
  exact hy

/-- From the ball inclusion `A → A.ball ρ`, on a good root. -/
theorem agree_up {d : D} (h : ReadGood A ρ d) :
    Agree (A.withRoot d) ((A.ball ρ).withRoot (ballEmb A ρ d)) (ballEmb A ρ) := by
  have hk : ∀ x ∈ rotSet (A.withRoot d) ∪ phiSet (A.withRoot d), x ∈ A.Keep ρ := fun x hx =>
    Or.inl (h x hx).1
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ballEmb_edgeInv A ρ (h x hx).1
  · intro x hx
    rw [ballEmb_of_mem A ρ (hk x hx)]
    rfl
  · intro x hx
    exact ballEmb_rot A ρ (h x (Or.inl hx)).1
  · intro x hx
    have hx' := h x (Or.inr hx)
    show ballEmb A ρ (A.rot⁻¹ (A.edgeInv x)) = (A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv (ballEmb A ρ x))
    rw [← ballEmb_edgeInv A ρ hx'.1, ballEmb_of_mem A ρ (Or.inl hx'.2),
      ballEmb_of_mem A ρ (Or.inl (Reach_rotInv A hx'.2))]
    apply Subtype.ext
    rw [ball_rotInv_val_of_mem A ρ hx'.2]
  · intro x hx y hy hxy
    have hx' := hk x (Or.inr (Or.inl hx))
    have hy' := hk y (Or.inr (Or.inl hy))
    rw [ballEmb_of_mem A ρ hx', ballEmb_of_mem A ρ hy'] at hxy
    exact congrArg Subtype.val hxy

/-- From the ball inclusion `A.ball ρ → A`, on a good root of the ball. -/
theorem agree_down {e : {d // d ∈ A.Keep ρ}} (h : ReadGood (A.ball ρ) ρ e) :
    Agree ((A.ball ρ).withRoot e) (A.withRoot e.1) Subtype.val := by
  have hv : ∀ x ∈ rotSet ((A.ball ρ).withRoot e) ∪ phiSet ((A.ball ρ).withRoot e),
      x.1 ∈ A.Reach ρ ∧ A.edgeInv x.1 ∈ A.Reach ρ := fun x hx =>
    ⟨ball_Reach_val A ρ (h x hx).1, ball_Reach_val A ρ (h x hx).2⟩
  have hrot : ∀ x : {d // d ∈ A.Keep ρ}, x.1 ∈ A.Reach ρ →
      ((A.ball ρ).rot x).1 = A.rot x.1 := fun x hx => by
    rw [ball_rot_val]; simp [hx]
  refine ⟨rfl, fun x _ => rfl, fun x _ => rfl, ?_, ?_, fun x _ y _ hxy => Subtype.ext hxy⟩
  · intro x hx
    exact hrot x (hv x (Or.inl hx)).1
  · intro x hx
    have hx' := hv x (Or.inr hx)
    show ((A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv x)).1 = A.rot⁻¹ (A.edgeInv x.1)
    have : (A.ball ρ).edgeInv x = ⟨A.edgeInv x.1, Or.inl hx'.2⟩ := rfl
    rw [this, ball_rotInv_val_of_mem A ρ hx'.2]

theorem ReadGood.of_ball {e : {d // d ∈ A.Keep ρ}} (h : ReadGood (A.ball ρ) ρ e) :
    ReadGood A ρ e.1 :=
  ReadGood.map (agree_down A ρ h) (fun _ hy => ball_Reach_val A ρ hy) h

/-- **The condition is a function of the radius-`ρ` ball.** -/
theorem condStep_ball_iff (fw : Bool) (k : ℕ) (s : Step) :
    CondStep fw (A.ball ρ) ρ k s ↔ CondStep fw A ρ k s := by
  constructor
  · intro h
    exact CondStep.map (ι := Subtype.val) (A := A.ball ρ) (B := A) rfl
      (fun e he => agree_down A ρ he) (fun y hy => ball_Reach_val A ρ hy) h
  · intro h
    refine CondStep.map (ι := ballEmb A ρ) (A := A) (B := A.ball ρ) ?_
      (fun d hd => agree_up A ρ hd) (fun y hy => ball_Reach_emb A ρ hy) h
    exact ballEmb_of_mem A ρ (Or.inl (root_mem_Reach A ρ))

end Ball

/-- The condition is invariant under isomorphisms of rooted systems. -/
theorem CondStep.of_iso {A : RFMapOn D} {B : RFMapOn D'} (φ : RFIso A B) {fw : Bool} {ρ k : ℕ}
    {s : Step} (h : CondStep fw A ρ k s) : CondStep fw B ρ k s := by
  refine CondStep.map (ι := φ.e) φ.root (fun d _ => Agree.ofIso (withRoot_iso φ d)) ?_ h
  intro y hy
  have := Reach_image A B ρ φ.e (fun d _ => φ.rot d) (fun d _ => φ.edgeInv d) φ.root ρ le_rfl
  rw [this]
  exact ⟨y, hy, rfl⟩

end Rule

end BipolarBusemann

end
