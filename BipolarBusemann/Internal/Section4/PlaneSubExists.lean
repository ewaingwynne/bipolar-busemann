module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneSubDef
public import BipolarBusemann.Internal.Section4.PlaneSubEngine
public import BipolarBusemann.Internal.Section4.PlaneSubInterior

/-!
# Plane sub-maps: existence of the ball limit (packet BH2)

`planeSubBall_exists`: if `VertexExh ξ` (almost sure) and the root edge `λ_root` belongs to the edge set `E`,
then `planeSubBall ξ E X root` is `some _`, for every `E` and `X`.  Proof: around `λ_root` the radius-`r`
ball of a sufficiently large stage has only interior vertices (`exists_gsat`); the restriction of the stage
to the edges with times in `E` is compared, for all larger stages, by `ballCls_ksub_eq_of_loc`, the edge
times of present edges being preserved by the embeddings (`planeEdgeTime_embed`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- The reach of a restriction is contained in the reach of the whole map. -/
theorem ksub_reach_sub_kRF {s : KState} (hs : Good s) {D Xm : Set ℕ} {r0 N : ℕ} {A : RFMap N}
    (K : KSub s D Xm r0 A) (hr0 : r0 < 2 * s.E.length) (j : ℕ) :
    ∀ x ∈ A.Reach j, (⟨(K.e x).1, (K.e x).2.1⟩ : Fin (2 * s.E.length)) ∈
      (kRF s hs ⟨r0, hr0⟩).Reach j := by
  classical
  let f : Fin N → Fin (2 * s.E.length) := fun x => ⟨(K.e x).1, (K.e x).2.1⟩
  have hstep : ∀ x, (kRF s hs ⟨r0, hr0⟩).rot.SameCycle (f x) (f (A.rot x)) := by
    intro x
    obtain ⟨m, -, hm, -⟩ := K.rot x
    have h1 := rotIter_kRF hs ⟨r0, hr0⟩ m (f x)
    have h2 : (((kRF s hs ⟨r0, hr0⟩).rot^[m]) (f x)) = f (A.rot x) :=
      Fin.ext (Option.some.inj (h1.symm.trans hm))
    refine ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact h2
  have hcyc : ∀ x y, A.rot.SameCycle x y →
      (kRF s hs ⟨r0, hr0⟩).rot.SameCycle (f x) (f y) := by
    intro x y h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    rw [← hi]
    clear hi
    induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
  have hinv : ∀ x, (kRF s hs ⟨r0, hr0⟩).edgeInv (f x) = f (A.edgeInv x) := by
    intro x
    apply Fin.ext
    change (f x).1 ^^^ 1 = (K.e (A.edgeInv x)).1
    rw [K.edgeInv]
  intro x hx
  induction j generalizing x with
  | zero =>
    have : (f A.root) = ⟨r0, hr0⟩ := Fin.ext K.root
    have h := hcyc _ _ hx
    rw [this] at h
    exact h
  | succ j ih =>
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with hx | ⟨e, he, hsc⟩
    · exact Or.inl (ih x hx)
    · refine Or.inr ⟨f e, ih e he, ?_⟩
      rw [hinv]
      exact hcyc _ _ hsc

end BipolarBusemann.Internal.Section4

end
