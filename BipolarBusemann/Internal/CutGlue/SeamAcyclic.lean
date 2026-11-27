/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamVertex

/-!
# The glue of two maps along a seam (packet CG7, part 12): acyclicity

The glue of two acyclic maps along a seam is acyclic.  A directed cycle of the glue would split along
the seam vertices into directed paths of `A` and of `B` between seam vertices; since the seam is a
directed path in both, the seam indices strictly increase along every such piece, which is impossible
around a cycle.

The abstract lemma `seam_reach_lifts` is ported from DLQG1 (`PlanarPathGlueBasePackage`, Apache-2.0,
`jacopoborga/DLQG1-bipolar-triangulations-Lean` @ `5c4602b`), generalized verbatim (it only concerns
relations).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open Relation

/-- Ported from DLQG1 `PlanarPathGlueBasePackage.seam_reach_lifts`: a `C`-walk in the pushout of the
two relations `A` and `B` along the seam `lf`/`rg` lifts to an `A`-path or to an `A`-path to a seam
index followed by a `B`-path. -/
theorem seam_reach_lifts
    {X Y V I : Type*} {A : X → X → Prop} {B : Y → Y → Prop}
    {C : V → V → Prop} (f : X → V) (g : Y → V)
    (lf : I → X) (rg : I → Y)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hcross : ∀ x y, f x = g y ↔ ∃ i, x = lf i ∧ y = rg i)
    (hstep : ∀ u v, C u v →
      (∃ x y, A x y ∧ f x = u ∧ f y = v) ∨
      (∃ x y, B x y ∧ g x = u ∧ g y = v))
    (hseam : ∀ i j, TransGen B (rg i) (rg j) → TransGen A (lf i) (lf j))
    {u v : V} (h : TransGen C u v) :
    ∀ a, f a = u →
      (∀ b, f b = v → TransGen A a b) ∧
      (∀ b, g b = v → ∃ i, ReflTransGen A a (lf i) ∧
        ReflTransGen B (rg i) b) := by
  induction h with
  | single huv =>
    intro a ha
    rcases hstep _ _ huv with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
    · have hax := hf (ha.trans hx.symm)
      subst x
      constructor
      · intro b hb
        have hby := hf (hb.trans hy.symm)
        subst b
        exact TransGen.single hxy
      · intro b hb
        obtain ⟨i, hi, hb'⟩ := (hcross y b).mp (hy.trans hb.symm)
        subst y
        subst b
        exact ⟨i, ReflTransGen.single hxy, ReflTransGen.refl⟩
    · obtain ⟨i, hi, hx'⟩ := (hcross a x).mp (ha.trans hx.symm)
      subst a
      subst x
      constructor
      · intro b hb
        obtain ⟨j, hb', hy'⟩ := (hcross b y).mp (hb.trans hy.symm)
        subst b
        subst y
        exact hseam i j (TransGen.single hxy)
      · intro b hb
        have hby := hg (hb.trans hy.symm)
        subst b
        exact ⟨i, ReflTransGen.refl, ReflTransGen.single hxy⟩
  | tail huv hvw ih =>
    intro a ha
    obtain ⟨hL, hR⟩ := ih a ha
    rcases hstep _ _ hvw with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
    · have hax := hL x hx
      constructor
      · intro b hb
        have hby := hf (hb.trans hy.symm)
        subst b
        exact hax.tail hxy
      · intro b hb
        obtain ⟨i, hi, hb'⟩ := (hcross y b).mp (hy.trans hb.symm)
        subst y
        subst b
        exact ⟨i, (hax.tail hxy).to_reflTransGen, ReflTransGen.refl⟩
    · obtain ⟨i, hai, hix⟩ := hR x hx
      constructor
      · intro b hb
        obtain ⟨j, hb', hy'⟩ := (hcross b y).mp (hb.trans hy.symm)
        subst b
        subst y
        exact TransGen.trans_right hai (hseam i j (TransGen.tail' hix hxy))
      · intro b hb
        have hby := hg (hb.trans hy.symm)
        subst b
        exact ⟨i, hai, hix.tail hxy⟩

theorem seq_forward {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (v : ℕ → MapVertex M) (n : ℕ)
    (hs : ∀ t < n, M.directedStep (v t) (v (t + 1))) {t t' : ℕ} (hlt : t < t') (ht' : t' ≤ n) :
    TransGen M.directedStep (v t) (v t') := by
  have : ∀ d, t + 1 + d ≤ n → TransGen M.directedStep (v t) (v (t + 1 + d)) := by
    intro d
    induction d with
    | zero => intro hd; exact TransGen.single (hs t (by omega))
    | succ d ih =>
      intro hd
      exact (ih (by omega)).tail (hs (t + 1 + d) (by omega))
  have h2 := this (t' - t - 1) (by omega)
  rwa [show t + 1 + (t' - t - 1) = t' by omega] at h2

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

theorem vB_index_lt {i j : ℕ} (hi : i ≤ C.h) (_hj : j ≤ C.h)
    (h : TransGen B.directedStep (C.vB i) (C.vB j)) : i < j := by
  by_contra hn
  push Not at hn
  rcases Nat.eq_or_lt_of_le hn with hij | hij
  · subst hij; exact C.acB _ h
  · exact C.acB _ (h.trans (seq_forward C.vB C.h (fun _ hs => C.step_vB hs) hij hi))

theorem vA_index_lt {i j : ℕ} (hi : i ≤ C.h) (_hj : j ≤ C.h)
    (h : TransGen A.directedStep (C.vA i) (C.vA j)) : i < j := by
  by_contra hn
  push Not at hn
  rcases Nat.eq_or_lt_of_le hn with hij | hij
  · subst hij; exact C.acA _ h
  · exact C.acA _ (h.trans (seq_forward C.vA C.h (fun _ hs => C.step_vA hs) hij hi))

theorem acyclic_glue : C.glueMap.IsAcyclic := by
  have hf := C.fV_injective
  have hg := C.gV_injective
  have hc : ∀ x y, C.fV x = C.gV y ↔ ∃ i : Fin (C.h + 1), x = C.vA i ∧ y = C.vB i := by
    intro x y
    constructor
    · intro h
      obtain ⟨i, hi, h1, h2⟩ := C.vertex_cross h
      exact ⟨⟨i, by omega⟩, h1, h2⟩
    · rintro ⟨i, rfl, rfl⟩
      exact C.fV_seam (by omega)
  have hseam : ∀ i j : Fin (C.h + 1), TransGen B.directedStep (C.vB i) (C.vB j) →
      TransGen A.directedStep (C.vA i) (C.vA j) := by
    intro i j h
    have := C.vB_index_lt (by omega) (by omega) h
    exact seq_forward C.vA C.h (fun _ hs => C.step_vA hs) this (by omega)
  intro v hv
  rcases C.vertex_cover v with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · exact C.acA u ((seam_reach_lifts (A := A.directedStep) (B := B.directedStep)
      (C := C.glueMap.directedStep) C.fV C.gV (fun i : Fin (C.h + 1) => C.vA i)
      (fun i : Fin (C.h + 1) => C.vB i) hf hg hc (fun u v h => C.step_cases h) hseam hv u rfl).1 u rfl)
  · have hc' : ∀ y x, C.gV y = C.fV x ↔ ∃ i : Fin (C.h + 1), y = C.vB i ∧ x = C.vA i := by
      intro y x
      rw [eq_comm, hc]
      constructor
      · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
      · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
    have hseam' : ∀ i j : Fin (C.h + 1), TransGen A.directedStep (C.vA i) (C.vA j) →
        TransGen B.directedStep (C.vB i) (C.vB j) := by
      intro i j h
      have := C.vA_index_lt (by omega) (by omega) h
      exact seq_forward C.vB C.h (fun _ hs => C.step_vB hs) this (by omega)
    exact C.acB w ((seam_reach_lifts (A := B.directedStep) (B := A.directedStep)
      (C := C.glueMap.directedStep) C.gV C.fV (fun i : Fin (C.h + 1) => C.vB i)
      (fun i : Fin (C.h + 1) => C.vA i) hg hf hc' (fun u v h => (C.step_cases h).symm) hseam'
      hv w rfl).1 w rfl)

end SeamCfg

end CutGlue

end BipolarBusemann

end
