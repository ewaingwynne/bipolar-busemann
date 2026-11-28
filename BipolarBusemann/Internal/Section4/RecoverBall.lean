module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverChain

/-!
# Half-plane recovery (packet W1): `CondH` is a function of the ball

Transport of `CondH` along `Agree`-families (`CondH.map`), along the inclusion of the radius-`ρ` ball
(`condH_ball_iff`) and along isomorphisms of rooted systems (`CondH.of_iso`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.LocalLimit.Ball

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

section Chain

variable {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'}

/-- Transport of the condition along an `Agree` family. -/
theorem CondH.map {ρ k : ℕ} {s : Step} (hroot : ι A.root = B.root)
    (hagS : ∀ d, ReadGoodS A ρ d → AgreeS (A.withRoot d) (B.withRoot (ι d)) ι)
    (hagR : ∀ d, ReadGoodR A ρ d → AgreeR (A.withRoot d) (B.withRoot (ι d)) ι)
    (hR : ∀ y ∈ A.Reach ρ, ι y ∈ B.Reach ρ) (h : CondH A ρ k s) : CondH B ρ k s := by
  obtain ⟨hg, ⟨dk, hdk, hgk⟩, hs⟩ := h
  have h1 : ∀ i ≤ k, Rule.iter true B i = (Rule.iter true A i).map ι := fun i hi =>
    iterS_map (ReadGoodS A ρ) hroot hagS i (fun j hj => hg j (by omega))
  refine ⟨fun i hi => ?_, ⟨ι dk, ?_, (hgk.map (hagR dk hgk) hR)⟩, ?_⟩
  · obtain ⟨d, hd, hgd⟩ := hg i hi
    exact ⟨ι d, by rw [h1 i hi.le, hd]; rfl, hgd.map (hagS d hgd) hR⟩
  · rw [h1 k le_rfl, hdk]; rfl
  · have := (hagR dk hgk).step_eq
    simp only [Rule.stepOf, h1 k le_rfl, hdk, Option.map_some, Option.bind_some]
    rw [this]
    simpa [Rule.stepOf, hdk] using hs

end Chain

section Ball

open Classical

variable (A : RFMapOn D) (ρ : ℕ)

theorem agreeV_up {d : D}
    (h : ∀ x ∈ rotSet (A.withRoot d), x ∈ A.Reach ρ ∧ A.edgeInv x ∈ A.Reach ρ) :
    AgreeV (A.withRoot d) ((A.ball ρ).withRoot (ballEmb A ρ d)) (ballEmb A ρ) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    exact ballEmb_edgeInv A ρ (h x hx).1
  · intro x hx
    rw [ballEmb_of_mem A ρ (Or.inl (h x hx).1)]
    rfl
  · intro x hx
    exact ballEmb_rot A ρ (h x hx).1

theorem agreeS_up {d : D} (h : ReadGoodS A ρ d) :
    AgreeS (A.withRoot d) ((A.ball ρ).withRoot (ballEmb A ρ d)) (ballEmb A ρ) := by
  refine ⟨agreeV_up A ρ (fun x hx => h x (Or.inl hx)), ?_, ?_, ?_⟩
  · intro x hx
    exact ballEmb_edgeInv A ρ (h x (Or.inr hx)).1
  · intro x hx
    rw [ballEmb_of_mem A ρ (Or.inl (h x (Or.inr hx)).1)]
    rfl
  · intro x hx
    have hx' := h x (Or.inr hx)
    show ballEmb A ρ (A.rot⁻¹ (A.edgeInv x)) = (A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv (ballEmb A ρ x))
    rw [← ballEmb_edgeInv A ρ hx'.1, ballEmb_of_mem A ρ (Or.inl hx'.2),
      ballEmb_of_mem A ρ (Or.inl (Reach_rotInv A hx'.2))]
    apply Subtype.ext
    rw [ball_rotInv_val_of_mem A ρ hx'.2]

theorem agreeR_up {d : D} (h : ReadGoodR A ρ d) :
    AgreeR (A.withRoot d) ((A.ball ρ).withRoot (ballEmb A ρ d)) (ballEmb A ρ) := by
  refine ⟨agreeV_up A ρ (fun x hx => h x (Or.inl hx)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ballEmb_edgeInv A ρ (h x (Or.inr hx)).1
  · intro x hx
    rw [ballEmb_of_mem A ρ (Or.inl (h x (Or.inr hx)).1)]
    rfl
  · intro x hx
    have hx' := h x (Or.inr hx)
    show ballEmb A ρ (A.rot⁻¹ (A.edgeInv x)) = (A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv (ballEmb A ρ x))
    rw [← ballEmb_edgeInv A ρ hx'.1, ballEmb_of_mem A ρ (Or.inl hx'.2),
      ballEmb_of_mem A ρ (Or.inl (Reach_rotInv A hx'.2))]
    apply Subtype.ext
    rw [ball_rotInv_val_of_mem A ρ hx'.2]
  · intro x hx y hy hxy
    have hx' := (h x (Or.inr hx)).1
    have hy' := (h y (Or.inr hy)).1
    rw [ballEmb_of_mem A ρ (Or.inl hx'), ballEmb_of_mem A ρ (Or.inl hy')] at hxy
    exact congrArg Subtype.val hxy

theorem agreeV_down {e : {d // d ∈ A.Keep ρ}}
    (hv : ∀ x ∈ rotSet ((A.ball ρ).withRoot e), x.1 ∈ A.Reach ρ) :
    AgreeV ((A.ball ρ).withRoot e) (A.withRoot e.1) Subtype.val := by
  refine ⟨rfl, fun x _ => rfl, fun x _ => rfl, ?_⟩
  intro x hx
  have hx' := hv x hx
  show ((A.ball ρ).rot x).1 = A.rot x.1
  rw [ball_rot_val]; simp [hx']

theorem agreeS_down {e : {d // d ∈ A.Keep ρ}} (h : ReadGoodS (A.ball ρ) ρ e) :
    AgreeS ((A.ball ρ).withRoot e) (A.withRoot e.1) Subtype.val := by
  have hv : ∀ x ∈ rotSet ((A.ball ρ).withRoot e) ∪ phiL ((A.ball ρ).withRoot e),
      x.1 ∈ A.Reach ρ ∧ A.edgeInv x.1 ∈ A.Reach ρ := fun x hx =>
    ⟨ball_Reach_val A ρ (h x hx).1, ball_Reach_val A ρ (h x hx).2⟩
  refine ⟨agreeV_down A ρ (fun x hx => (hv x (Or.inl hx)).1), fun x _ => rfl, fun x _ => rfl, ?_⟩
  intro x hx
  have hx' := hv x (Or.inr hx)
  show ((A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv x)).1 = A.rot⁻¹ (A.edgeInv x.1)
  have : (A.ball ρ).edgeInv x = ⟨A.edgeInv x.1, Or.inl hx'.2⟩ := rfl
  rw [this, ball_rotInv_val_of_mem A ρ hx'.2]

theorem agreeR_down {e : {d // d ∈ A.Keep ρ}} (h : ReadGoodR (A.ball ρ) ρ e) :
    AgreeR ((A.ball ρ).withRoot e) (A.withRoot e.1) Subtype.val := by
  have hv : ∀ x ∈ rotSet ((A.ball ρ).withRoot e) ∪ phiR ((A.ball ρ).withRoot e),
      x.1 ∈ A.Reach ρ ∧ A.edgeInv x.1 ∈ A.Reach ρ := fun x hx =>
    ⟨ball_Reach_val A ρ (h x hx).1, ball_Reach_val A ρ (h x hx).2⟩
  refine ⟨agreeV_down A ρ (fun x hx => (hv x (Or.inl hx)).1), fun x _ => rfl, fun x _ => rfl, ?_,
    fun x _ y _ hxy => Subtype.ext hxy⟩
  intro x hx
  have hx' := hv x (Or.inr hx)
  show ((A.ball ρ).rot⁻¹ ((A.ball ρ).edgeInv x)).1 = A.rot⁻¹ (A.edgeInv x.1)
  have : (A.ball ρ).edgeInv x = ⟨A.edgeInv x.1, Or.inl hx'.2⟩ := rfl
  rw [this, ball_rotInv_val_of_mem A ρ hx'.2]

/-- **The condition is a function of the radius-`ρ` ball.** -/
theorem condH_ball_iff (k : ℕ) (s : Step) : CondH (A.ball ρ) ρ k s ↔ CondH A ρ k s := by
  constructor
  · intro h
    refine CondH.map (ι := Subtype.val) (A := A.ball ρ) (B := A) rfl
      (fun e he => agreeS_down A ρ he) (fun e he => agreeR_down A ρ he)
      (fun y hy => ball_Reach_val A ρ hy) h
  · intro h
    refine CondH.map (ι := ballEmb A ρ) (A := A) (B := A.ball ρ) ?_
      (fun d hd => agreeS_up A ρ hd) (fun d hd => agreeR_up A ρ hd)
      (fun y hy => ball_Reach_emb A ρ hy) h
    exact ballEmb_of_mem A ρ (Or.inl (root_mem_Reach A ρ))

end Ball

/-- An isomorphism of rooted systems is an `AgreeS`/`AgreeR` map. -/
theorem agreeV_ofIso {A : RFMapOn D} {B : RFMapOn D'} (φ : RFIso A B) : AgreeV A B φ.e :=
  ⟨φ.root, fun d _ => φ.edgeInv d, fun d _ => (φ.tail d).symm, fun d _ => φ.rot d⟩

theorem phi_ofIso {A : RFMapOn D} {B : RFMapOn D'} (φ : RFIso A B) (d : D) :
    φ.e (A.phiPerm d) = B.phiPerm (φ.e d) := by
  have hphi : ∀ z, φ.e (A.rot⁻¹ z) = B.rot⁻¹ (φ.e z) := by
    intro z
    have := φ.rot (A.rot⁻¹ z)
    rw [show A.rot (A.rot⁻¹ z) = z by simp] at this
    rw [this]; simp
  show φ.e (A.rot⁻¹ (A.edgeInv d)) = B.rot⁻¹ (B.edgeInv (φ.e d))
  rw [hphi, φ.edgeInv]

/-- The condition is invariant under isomorphisms of rooted systems. -/
theorem CondH.of_iso {A : RFMapOn D} {B : RFMapOn D'} (φ : RFIso A B) {ρ k : ℕ} {s : Step}
    (h : CondH A ρ k s) : CondH B ρ k s := by
  have hagS : ∀ d, AgreeS (A.withRoot d) (B.withRoot (φ.e d)) φ.e := fun d =>
    ⟨agreeV_ofIso (withRoot_iso φ d), fun x _ => φ.edgeInv x, fun x _ => (φ.tail x).symm,
      fun x _ => phi_ofIso (withRoot_iso φ d) x⟩
  have hagR : ∀ d, AgreeR (A.withRoot d) (B.withRoot (φ.e d)) φ.e := fun d =>
    ⟨agreeV_ofIso (withRoot_iso φ d), fun x _ => φ.edgeInv x, fun x _ => (φ.tail x).symm,
      fun x _ => phi_ofIso (withRoot_iso φ d) x, fun x _ y _ h => φ.e.injective h⟩
  refine CondH.map (ι := φ.e) φ.root (fun d _ => hagS d) (fun d _ => hagR d) ?_ h
  intro y hy
  have := Reach_image A B ρ φ.e (fun d _ => φ.rot d) (fun d _ => φ.edgeInv d) φ.root ρ le_rfl
  rw [this]
  exact ⟨y, hy, rfl⟩

end BipolarBusemann.Internal.Section4.Recover

end

end
