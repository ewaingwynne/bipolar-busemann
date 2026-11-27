module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadRestr

/-!
# The bead `B_j` as an explicit `KSubDM` of a later stage (packet G3, part 5d)

`ksubDM_of_kiso` (committed) only asserts `Nonempty (KSubDM …)`.  We rebuild the structure with the
explicit dart correspondence `(e x).1 = (K.e x).1`, so that the embedding `ι` of `B_j` into `B_J`
agrees with the stage dart ids (`ksubOfKiso`, `ksubOfKiso_val`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The explicit `KSubDM` structure of a map `KIso` to the stage `m` at a cut time, inside every
later stage `k ≥ m`. -/
def ksubOfKiso {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (K : KIso (stageN ζ m) M) {k : ℕ} (hk : m ≤ k)
    {o : ℕ} (ho : (K.e M.outer).1 = o) : KSubDM (stageN ζ k) {e | e < m + 1} ∅ o M :=
  have hEm : (stageN ζ m).E.length = m + 1 := E_length_at_cut hL hA
  have hpres := (lemma_3_8_second hL hA).2.2.2.2.1
  have hEk : (stageN ζ m).E.length ≤ (stageN ζ k).E.length := KState.stageN_E_mono ζ hk
  have hs := KState.good_stageN ζ m
  have hiff : ∀ d : ℕ, d < 2 * (stageN ζ m).E.length ↔
      (d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ {e : ℕ | e < m + 1}) := fun d => by
    simp only [Set.mem_setOf_eq]; omega
  have hdm : ∀ x, (K.e x).1 < 2 * (stageN ζ m).E.length := fun x => (K.e x).2
  have hmissm : ∀ x, ¬ M.missing x := by
    intro x hx
    have h1 := (K.missing x).mp hx
    have hd := hdm x
    rw [KState.missing_iff hd] at h1
    have := (hpres ((K.e x).1 / 2) (by have := hd; omega)).1
    rw [this] at h1
    exact absurd h1 (by simp)
  { e := K.e.trans (Equiv.subtypeEquivRight hiff)
    edgeInv := fun x => by exact K.edgeInv x
    rot := by
      intro x
      set g := M.toCombinatorialMap.faceSucc.symm x with hg
      have hgx : M.toCombinatorialMap.faceSucc g = x := by simp [hg]
      have h1 := K.phi g
      rw [hgx] at h1
      have hl : (stageN ζ m).leftNb (K.e x).1 = some (K.e (M.rot x)).1 := by
        have := KState.leftNb_of_phi hs (g := (K.e g).1) (by have := hdm g; omega) h1
        rw [this, Thm25.rot_eq M.toCombinatorialMap x, K.edgeInv g]
      obtain ⟨m', hm', hrot, hmin⟩ := stage_firstRet hL m k hk _ (by have := hdm x; omega) _ hl
      refine ⟨m', hm', hrot, ?_⟩
      intro j hj hj' y hy hy2
      apply hmin j hj hj' y hy
      have := hy2.2
      simp only [Set.mem_setOf_eq] at this
      omega
    missing := by
      intro x
      constructor
      · intro hm; exact absurd hm (hmissm x)
      · rintro (h | h)
        · exact absurd h (by simp)
        · exfalso
          have h : Option.map ERec.missing (stageN ζ k).E[(K.e x).1 / 2]? = some true := h
          have hd : (K.e x).1 < 2 * (stageN ζ k).E.length := by have := hdm x; omega
          rw [KState.missing_iff hd] at h
          have hlt : (K.e x).1 / 2 < (stageN ζ m).E.length := by have := hdm x; omega
          have := KState.stageN_present ζ hk hlt (hpres ((K.e x).1 / 2) hlt).1
          rw [this] at h
          exact absurd h (by simp)
    tail := by
      intro x
      rw [K.tail x, KState.presentFwd_iff (hdm x)]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨h1, hmissm x⟩
      · rintro ⟨h1, -⟩
        exact ⟨h1, (hpres _ (by have := hdm x; omega)).1⟩
    outer := ho }

theorem ksubOfKiso_val {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) {k : ℕ} (hk : m ≤ k) {o : ℕ} (ho : (K.e M.outer).1 = o) (x : Fin N) :
    ((ksubOfKiso hL hA K hk ho).e x).1 = (K.e x).1 := rfl

end BipolarBusemann.Internal.Quadrant

end
