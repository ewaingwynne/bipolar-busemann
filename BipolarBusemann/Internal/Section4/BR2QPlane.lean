module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QEmb
public import BipolarBusemann.Internal.Section4.BetaMain

/-!
# BR2 at the quiver level (packet BR2+), part 4: `M̂_{n,∞}` in the plane quiver

Composition of the embedding `hatQEmb` with the BH1 dictionary `planeVtxOf`/`halfArrowEquiv`.

The link between the half-plane edge set of `M̂` (the `S_1`-created edges, `hatEdges_eq_S1c`) and the plane edge
set `hatEdges ξ n` is the BH2 content (the frozen `SideEdgesHalf ζ (betaEdgesHalf ζ) false` is `hatEdges ξ n`
shifted by the face dictionary of BH1); it is not available in committed form.  The statements here take it
as the explicit hypothesis
`hlink : ∀ k : ℕ, S1c ζ (lamId ζ k) ↔ n + (k : ℤ) ∈ hatEdges ξ n` (`ζ = shiftSeq ξ n`), written inline.

* `hatPlaneQEmb`: `QEmb (UsedHP (Zhat ζ)) (PlaneSubV ξ (hatEdges ξ n))`, `endId (Zhat ζ) i σ ↦ [n + jdict ζ i, σ]`.
* `hatPlane_range`: its image is the set of plane vertices `[n + k, σ]` with `n + k ∈ hatEdges ξ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Classical

section
variable {ξ : ℤ → Step} {n : ℤ}
  (hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ n) n' ≤ c) (hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ n) n' ≤ c)
  (hlink : ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + (k : ℤ) ∈ hatEdges ξ n)

/-- The plane vertex of a vertex of `M(Ẑ)`. -/
def hatPlaneVtx (ξ : ℤ → Step) (n : ℤ) (u : UsedHP (Zhat (shiftSeq ξ n))) : PlaneSubV ξ (hatEdges ξ n) :=
  (planeVtxOf ξ n (hatVtxQ (shiftSeq ξ n) u) : Vtx ξ)

include hL hR in
theorem hatPlaneVtx_eq {u : UsedHP (Zhat (shiftSeq ξ n))} {i : ℕ} {σ : Bool}
    (h : endId (Zhat (shiftSeq ξ n)) i σ = u.1) :
    hatPlaneVtx ξ n u = (Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) i : ℕ), σ) : Vtx ξ) := by
  unfold hatPlaneVtx
  rw [hatVtxQ_eq hL hR h]
  exact planeVtxOf_endId ξ n _ σ

include hL hR in
theorem hatVtxQ_used (u : UsedHP (Zhat (shiftSeq ξ n))) :
    IsUsedId (shiftSeq ξ n) (hatVtxQ (shiftSeq ξ n) u) := by
  obtain ⟨i, σ, hi⟩ := u.2
  exact ⟨jdict _ i, σ, (hatVtxQ_eq hL hR hi).symm⟩

include hL hR in
theorem hatPlaneVtx_inj : Function.Injective (hatPlaneVtx ξ n) := by
  intro u v h
  apply hatVtxQ_inj hL hR
  exact planeVtxOf_injOn ξ n (hatVtxQ_used hL hR u) (hatVtxQ_used hL hR v) h

include hL hR hlink in
/-- The plane arrow over the `i`-th edge of `Ẑ`. -/
def hatPlaneArrow (a b : UsedHP (Zhat (shiftSeq ξ n))) (i : ℕ)
    (h : endId (Zhat (shiftSeq ξ n)) i false = a.1 ∧ endId (Zhat (shiftSeq ξ n)) i true = b.1) :
    (hatPlaneVtx ξ n a ⟶ hatPlaneVtx ξ n b) :=
  Subtype.mk (n + (jdict (shiftSeq ξ n) i : ℕ))
    ⟨(hlink _).1 (canon_lam_S1c hL hR i), (hatPlaneVtx_eq hL hR h.1).symm,
      (hatPlaneVtx_eq hL hR h.2).symm⟩

include hL hR hlink in
theorem hatPlaneArrow_val (a b : UsedHP (Zhat (shiftSeq ξ n))) (i : ℕ)
    (h : endId (Zhat (shiftSeq ξ n)) i false = a.1 ∧ endId (Zhat (shiftSeq ξ n)) i true = b.1) :
    (hatPlaneArrow hL hR hlink a b i h).1 = n + (jdict (shiftSeq ξ n) i : ℕ) := rfl

include hL hR hlink in
/-- Every plane arrow of `M̂_{n,∞}` is the arrow over an edge of `Ẑ`. -/
theorem hatPlaneArrow_surj (a b : UsedHP (Zhat (shiftSeq ξ n)))
    (p : hatPlaneVtx ξ n a ⟶ hatPlaneVtx ξ n b) :
    ∃ (i : ℕ) (h : endId (Zhat (shiftSeq ξ n)) i false = a.1 ∧
      endId (Zhat (shiftSeq ξ n)) i true = b.1), hatPlaneArrow hL hR hlink a b i h = p := by
  obtain ⟨j, hjE, hj1, hj2⟩ := p
  have hjn : n ≤ j := hjE.1
  obtain ⟨k, hkj⟩ : ∃ k : ℕ, n + (k : ℤ) = j := ⟨(j - n).toNat, by omega⟩
  have hS : S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) := (hlink k).2 (hkj ▸ hjE)
  obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ hS
  have hjd : jdict (shiftSeq ξ n) i = k := KState.lamId_inj _ hi
  obtain ⟨ia, σa, ha⟩ := a.2
  obtain ⟨ib, σb, hb⟩ := b.2
  have q1 : (Quot.mk (Glue ξ) (n + (k : ℤ), false) : Vtx ξ) =
      Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) ia : ℕ), σa) := by
    rw [hkj]; exact hj1.trans (hatPlaneVtx_eq hL hR ha)
  have q2 : (Quot.mk (Glue ξ) (n + (k : ℤ), true) : Vtx ξ) =
      Quot.mk (Glue ξ) (n + (jdict (shiftSeq ξ n) ib : ℕ), σb) := by
    rw [hkj]; exact hj2.trans (hatPlaneVtx_eq hL hR hb)
  have e1 : endId (shiftSeq ξ n) k false = hatVtxQ (shiftSeq ξ n) a := by
    rw [hatVtxQ_eq hL hR ha]; exact (quot_eq_iff_endId ξ n _ _ _ _).1 q1
  have e2 : endId (shiftSeq ξ n) k true = hatVtxQ (shiftSeq ξ n) b := by
    rw [hatVtxQ_eq hL hR hb]; exact (quot_eq_iff_endId ξ n _ _ _ _).1 q2
  refine ⟨i, ⟨(endId_hat_iff hL hR a i false).1 (by rw [hjd]; exact e1),
    (endId_hat_iff hL hR b i true).1 (by rw [hjd]; exact e2)⟩, ?_⟩
  apply Subtype.ext
  show n + (jdict (shiftSeq ξ n) i : ℕ) = j
  rw [hjd]; exact hkj

include hL hR hlink in
/-- The arrows of `M(Ẑ)` between used ids are the plane arrows of `M̂_{n,∞}`. -/
def hatPlaneHom (a b : UsedHP (Zhat (shiftSeq ξ n))) :
    (a ⟶ b) ≃ (hatPlaneVtx ξ n a ⟶ hatPlaneVtx ξ n b) :=
  Equiv.ofBijective (fun e => hatPlaneArrow hL hR hlink a b (arrIdx (Zhat (shiftSeq ξ n)) a.1 b.1 e).1
      (arrIdx (Zhat (shiftSeq ξ n)) a.1 b.1 e).2) ⟨by
    intro e e' h
    have h1 := congrArg (fun x => x.1) h
    simp only [hatPlaneArrow_val] at h1
    have h2 := canon_jdict_inj hL hR (by exact_mod_cast (add_left_cancel h1))
    exact (arrIdx (Zhat (shiftSeq ξ n)) a.1 b.1).injective (Subtype.ext h2), by
    intro p
    obtain ⟨i, hi, he⟩ := hatPlaneArrow_surj hL hR hlink a b p
    refine ⟨(arrIdx (Zhat (shiftSeq ξ n)) a.1 b.1).symm ⟨i, hi⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact he⟩

include hL hR hlink in
/-- **BR2 at the quiver level, in the plane.**  `M(Ẑ)` embeds in the plane quiver of the edges `hatEdges ξ n`
(under the link `hlink` between `S_1`-created edges and `hatEdges ξ n`). -/
def hatPlaneQEmb : QEmb (UsedHP (Zhat (shiftSeq ξ n))) (PlaneSubV ξ (hatEdges ξ n)) where
  f := hatPlaneVtx ξ n
  inj := hatPlaneVtx_inj hL hR
  hom a b := hatPlaneHom hL hR hlink a b
  surj_inc := by
    intro w hw
    have key : ∀ (j : ℤ) (σ : Bool), j ∈ hatEdges ξ n → (Quot.mk (Glue ξ) (j, σ) : Vtx ξ) = w →
        w ∈ Set.range (hatPlaneVtx ξ n) := by
      intro j σ hj hjw
      have hjn : n ≤ j := hj.1
      obtain ⟨k, hkj⟩ : ∃ k : ℕ, n + (k : ℤ) = j := ⟨(j - n).toNat, by omega⟩
      have hS : S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) := (hlink k).2 (hkj ▸ hj)
      obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ hS
      have hjd : jdict (shiftSeq ξ n) i = k := KState.lamId_inj _ hi
      refine ⟨⟨endId (Zhat (shiftSeq ξ n)) i σ, i, σ, rfl⟩, ?_⟩
      rw [hatPlaneVtx_eq hL hR (u := ⟨endId (Zhat (shiftSeq ξ n)) i σ, i, σ, rfl⟩) rfl, hjd, hkj]
      exact hjw
    obtain ⟨x, hx⟩ := hw
    rcases hx with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
    · exact key p.1 false p.2.1 p.2.2.1
    · exact key p.1 true p.2.1 p.2.2.2

include hL hR hlink in
/-- The image of `hatPlaneQEmb` is the set of plane vertices of `M̂_{n,∞}`. -/
theorem hatPlane_range :
    Set.range (hatPlaneVtx ξ n) =
      {w : Vtx ξ | ∃ (k : ℕ) (σ : Bool), n + (k : ℤ) ∈ hatEdges ξ n ∧
        (Quot.mk (Glue ξ) (n + (k : ℤ), σ) : Vtx ξ) = w} := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, σ, hi⟩ := u.2
    exact ⟨jdict _ i, σ, (hlink _).1 (canon_lam_S1c hL hR i), (hatPlaneVtx_eq hL hR hi).symm⟩
  · rintro ⟨k, σ, hk, rfl⟩
    obtain ⟨i, hi⟩ := canon_surj hL hR ⟨k, rfl⟩ ((hlink k).2 hk)
    have hjd : jdict (shiftSeq ξ n) i = k := KState.lamId_inj _ hi
    refine ⟨⟨endId (Zhat (shiftSeq ξ n)) i σ, i, σ, rfl⟩, ?_⟩
    rw [hatPlaneVtx_eq hL hR (u := ⟨endId (Zhat (shiftSeq ξ n)) i σ, i, σ, rfl⟩) rfl, hjd]

end

end BipolarBusemann.Internal.Section4

end

end
