module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QCanon
public import BipolarBusemann.Internal.Section4.BR2QRestr
public import BipolarBusemann.Internal.Section4.ContainQEmb

/-!
# BR2 at the quiver level (packet BR2+), part 3: the embedding of `M(Ẑ)` into `M_{0,∞}`

Carriers (named explicitly, ERRATA R6):

* `HalfPlane (Zhat ζ)`, the quiver of the walk `Ẑ`, and `UsedHP (Zhat ζ)` its used ids;
* `HalfPlane ζ`, the quiver of `M_{0,∞}`;
* `HatSubV ζ := RestrQ (HalfPlane ζ) (HatArrowP ζ)`, the quiver of `M_{0,∞}` restricted to the `S_1`-created
  edges, i.e. the quiver of `M̂_{0,∞}` (the arrows of `M_{0,∞}` that are edges of `M̂_{0,∞}`; they are
  `{e | S1c ζ e}` by `hatEdges_eq_S1c`).

`hatQEmb hL hR : QEmb (UsedHP (Zhat ζ)) (HatSubV ζ)` is a quiver embedding (fully faithful, injective, its image
contains every vertex of `M̂` incident to an arrow), `v ↦ endId ζ (jdict ζ i) σ` on the endpoint `endId (Zhat ζ) i σ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Classical

/-- The arrows of `M_{0,∞}` that are edges of `M̂_{0,∞}`: the `S_1`-created edges. -/
def HatArrowP (ζ : ℕ → Step) : ∀ {a b : HalfPlane ζ}, (a ⟶ b) → Prop := fun e => S1c ζ e.1

/-- The quiver of `M̂_{0,∞}`: the quiver of `M_{0,∞} = HalfPlane ζ` restricted to the `S_1`-created edges. -/
abbrev HatSubV (ζ : ℕ → Step) : Type := RestrQ (HalfPlane ζ) (HatArrowP ζ)

/-- Arrows of the half-plane quiver as indices `k` (`λ_k`). -/
def arrIdx (ζ : ℕ → Step) (a b : HalfPlane ζ) :
    (a ⟶ b) ≃ {k : ℕ // endId ζ k false = a ∧ endId ζ k true = b} where
  toFun e := ⟨(arrow_data e).choose, (arrow_data e).choose_spec.2⟩
  invFun k := ⟨lamId ζ k.1, ⟨k.1, rfl⟩, by rw [edgeEnd_lamId]; exact congrArg some k.2.1,
    by rw [edgeEnd_lamId]; exact congrArg some k.2.2⟩
  left_inv e := Subtype.ext (by
    change lamId ζ _ = e.1
    exact (arrow_data e).choose_spec.1.symm)
  right_inv k := Subtype.ext (by
    have h := (arrow_data (⟨lamId ζ k.1, ⟨k.1, rfl⟩, by rw [edgeEnd_lamId]; exact congrArg some k.2.1,
      by rw [edgeEnd_lamId]; exact congrArg some k.2.2⟩ : a ⟶ b)).choose_spec.1
    exact (KState.lamId_inj _ h).symm)

theorem arrIdx_lam (ζ : ℕ → Step) {a b : HalfPlane ζ} (e : a ⟶ b) :
    e.1 = lamId ζ (arrIdx ζ a b e).1 := (arrow_data e).choose_spec.1

section
variable {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)

/-- The vertex map: `endId (Zhat ζ) i σ ↦ endId ζ (jdict ζ i) σ`. -/
def hatVtxQ (ζ : ℕ → Step) (v : UsedHP (Zhat ζ)) : HalfPlane ζ :=
  endId ζ (jdict ζ (Classical.choose v.2)) (Classical.choose (Classical.choose_spec v.2))

include hL hR in
theorem hatVtxQ_eq {v : UsedHP (Zhat ζ)} {i : ℕ} {σ : Bool} (h : endId (Zhat ζ) i σ = v.1) :
    hatVtxQ ζ v = endId ζ (jdict ζ i) σ := by
  unfold hatVtxQ
  exact (canon_endId_iff hL hR _ _ _ _).2
    ((Classical.choose_spec (Classical.choose_spec v.2)).trans h.symm)

include hL hR in
theorem hatVtxQ_inj : Function.Injective (hatVtxQ ζ) := by
  intro u v h
  obtain ⟨i, σ, hi⟩ := u.2
  obtain ⟨j, τ, hj⟩ := v.2
  rw [hatVtxQ_eq hL hR hi, hatVtxQ_eq hL hR hj] at h
  exact Subtype.ext (hi.symm.trans (((canon_endId_iff hL hR _ _ _ _).1 h).trans hj))

include hL hR in
theorem endId_hat_iff (v : UsedHP (Zhat ζ)) (i : ℕ) (σ : Bool) :
    endId ζ (jdict ζ i) σ = hatVtxQ ζ v ↔ endId (Zhat ζ) i σ = v.1 := by
  obtain ⟨i0, σ0, h0⟩ := v.2
  rw [hatVtxQ_eq hL hR h0]
  rw [canon_endId_iff hL hR, h0]

/-- The arrow of `M̂` over the `i`-th edge of `Ẑ`. -/
def hatArrow (a b : UsedHP (Zhat ζ)) (i : ℕ) (h : endId (Zhat ζ) i false = a.1 ∧
    endId (Zhat ζ) i true = b.1) :
    (RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ a) ⟶ RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ b)) :=
  Subtype.mk (⟨lamId ζ (jdict ζ i), ⟨_, rfl⟩,
    by rw [edgeEnd_lamId]; exact congrArg some ((endId_hat_iff hL hR a i false).2 h.1),
    by rw [edgeEnd_lamId]; exact congrArg some ((endId_hat_iff hL hR b i true).2 h.2)⟩ :
      hatVtxQ ζ a ⟶ hatVtxQ ζ b) (canon_lam_S1c hL hR i)

theorem hatArrow_val (a b : UsedHP (Zhat ζ)) (i : ℕ) (h : endId (Zhat ζ) i false = a.1 ∧
    endId (Zhat ζ) i true = b.1) : (hatArrow hL hR a b i h).1.1 = lamId ζ (jdict ζ i) := rfl

include hL hR in
theorem hatArrow_surj (a b : UsedHP (Zhat ζ))
    (e : RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ a) ⟶ RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ b)) :
    ∃ (i : ℕ) (h : endId (Zhat ζ) i false = a.1 ∧ endId (Zhat ζ) i true = b.1),
      hatArrow hL hR a b i h = e := by
  have hact : IsActiveEdge ζ e.1.1 := e.1.2.1
  obtain ⟨i, hi⟩ := canon_surj hL hR hact e.2
  have hk := arrIdx_lam ζ e.1
  have hj : jdict ζ i = (arrIdx ζ _ _ e.1).1 := KState.lamId_inj _ (hi.trans hk)
  have h2 := (arrIdx ζ _ _ e.1).2
  rw [← hj] at h2
  refine ⟨i, ⟨(endId_hat_iff hL hR a i false).1 h2.1, (endId_hat_iff hL hR b i true).1 h2.2⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hi)

/-- The arrows of `M(Ẑ)` between used ids are the arrows of `M̂`. -/
def hatHom (a b : UsedHP (Zhat ζ)) :
    (a ⟶ b) ≃ (RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ a) ⟶ RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ b)) :=
  Equiv.ofBijective (fun e => hatArrow hL hR a b (arrIdx (Zhat ζ) a.1 b.1 e).1
      (arrIdx (Zhat ζ) a.1 b.1 e).2) ⟨by
    intro e e' h
    have h1 := congrArg (fun x => x.1.1) h
    simp only [hatArrow_val] at h1
    have h2 := canon_jdict_inj hL hR (KState.lamId_inj _ h1)
    exact (arrIdx (Zhat ζ) a.1 b.1).injective (Subtype.ext h2), by
    intro e'
    obtain ⟨i, hi, he⟩ := hatArrow_surj hL hR a b e'
    refine ⟨(arrIdx (Zhat ζ) a.1 b.1).symm ⟨i, hi⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact he⟩

/-- **BR2 at the quiver level.**  The quiver `M(Ẑ)` embeds in the quiver `M̂_{0,∞}` (the restriction of
`M_{0,∞}` to the `S_1`-created edges). -/
def hatQEmb : QEmb (UsedHP (Zhat ζ)) (HatSubV ζ) where
  f v := RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ v)
  inj := hatVtxQ_inj hL hR
  hom a b := hatHom hL hR a b
  surj_inc := by
    intro w hw
    have key : ∀ (k : ℕ) (σ : Bool), endId ζ k σ = (w : HalfPlane ζ) → S1c ζ (lamId ζ k) →
        w ∈ Set.range (fun v : UsedHP (Zhat ζ) => RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ v)) := by
      intro k σ hk hs
      obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ hs
      have hj : jdict ζ i = k := KState.lamId_inj _ hi
      subst hj
      refine ⟨⟨endId (Zhat ζ) i σ, i, σ, rfl⟩, ?_⟩
      exact hatVtxQ_eq hL hR rfl |>.trans hk
    obtain ⟨x, hx⟩ := hw
    rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have hk := arrIdx_lam ζ e.1
      exact key _ false (arrIdx ζ _ _ e.1).2.1 (hk ▸ e.2)
    · have hk := arrIdx_lam ζ e.1
      exact key _ true (arrIdx ζ _ _ e.1).2.2 (hk ▸ e.2)

theorem hatQEmb_f (v : UsedHP (Zhat ζ)) :
    (hatQEmb hL hR).f v = RestrQ.mk (HatArrowP ζ) (hatVtxQ ζ v) := rfl

/-- The vertex set of `M̂_{0,∞}`: the endpoints of the `S_1`-created edges. -/
def hatVtxSet (ζ : ℕ → Step) : Set (HalfPlane ζ) :=
  {v | ∃ (k : ℕ) (σ : Bool), endId ζ k σ = v ∧ S1c ζ (lamId ζ k)}

include hL hR in
/-- The image of the embedding is the vertex set of `M̂_{0,∞}`. -/
theorem hatVtxQ_range : Set.range (hatVtxQ ζ) = hatVtxSet ζ := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, σ, hi⟩ := u.2
    exact ⟨jdict ζ i, σ, (hatVtxQ_eq hL hR hi).symm, canon_lam_S1c hL hR i⟩
  · rintro ⟨k, σ, rfl, hs⟩
    obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ hs
    have hj : jdict ζ i = k := KState.lamId_inj _ hi
    subst hj
    exact ⟨⟨endId (Zhat ζ) i σ, i, σ, rfl⟩, hatVtxQ_eq hL hR rfl⟩

end

end BipolarBusemann.Internal.Section4

end

end
