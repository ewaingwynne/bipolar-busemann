/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadAssemble
public import BipolarBusemann.Internal.Quadrant.BeadFaceSet
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Internal.CutGlue.PartsIso

/-!
# Re-marking and `Rep` existence at a cut time (packet G78c, deliverable 1)

Moving the marked dart of a finite map within its external face (`remark`) keeps the external face, hence the
bipolar structure, `leftLen`, `rightLen` and the isomorphism class.  At an `A_{m+1}` time the stage `m` has a
representative `M' : Rep (m+1) ℓ r` with a `KIso` whose marked dart is any prescribed dart of the external
`phi`-cycle of the stage.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- Move the marked dart of `M` to another dart `o` of its external face. -/
def remark {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (o : Fin N) (h : M.IsOuter o) :
    DirectedMapWithMissing (Fin N) :=
  { M with
    outer := o
    missing_outer := fun d hd => by
      have h' : Equiv.Perm.SameCycle M.toCombinatorialMap.faceSucc o M.outer := h.symm
      rcases M.missing_outer d hd with h1 | h1
      · exact Or.inl (h'.trans h1)
      · exact Or.inr (h'.trans h1) }

theorem isOuter_remark {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (o : Fin N) (h : M.IsOuter o)
    (d : Fin N) : (remark M o h).IsOuter d ↔ M.IsOuter d := by
  have h' : Equiv.Perm.SameCycle M.toCombinatorialMap.faceSucc o M.outer := h.symm
  unfold DirectedMapWithMissing.IsOuter CombinatorialMap.IsOuter
  change Equiv.Perm.SameCycle M.toCombinatorialMap.faceSucc o d ↔ _
  exact ⟨fun h1 => h.trans h1, fun h1 => h'.trans h1⟩

/-- The identity is an isomorphism `M ≅ remark M o`. -/
def remarkDIso {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (o : Fin N) (h : M.IsOuter o) :
    DIso M (remark M o h) where
  e := Equiv.refl _
  edgeInv _ := rfl
  rot _ := rfl
  missing _ := Iff.rfl
  tail _ := Iff.rfl
  outer d := (isOuter_remark M o h d).symm

theorem isBipolar_remark {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hB : IsBipolar M) (o : Fin N)
    (h : M.IsOuter o) : IsBipolar (remark M o h) where
  noMissing := hB.noMissing
  planar := hB.planar
  acyclic := hB.acyclic
  exists_source := hB.exists_source
  exists_sink := hB.exists_sink
  source_outer v hv := by
    obtain ⟨d, hd1, hd2⟩ := hB.source_outer v hv
    exact ⟨d, (isOuter_remark M o h d).mpr hd1, hd2⟩
  sink_outer v hv := by
    obtain ⟨d, hd1, hd2⟩ := hB.sink_outer v hv
    exact ⟨d, (isOuter_remark M o h d).mpr hd1, hd2⟩

/-- A representative of the stage `m` at an `A_{m+1}` time, with the marked dart on a prescribed dart `o` of
the external cycle. -/
theorem exists_marked_rep {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) {ℓ r : ℕ} (hℓ : ((ZwalkN ζ m).1 + 1).toNat = ℓ)
    (hr : (1 - (ZwalkN ζ m).2).toNat = r) {o : ℕ} (ho : o ∈ (stageN ζ m).outerCycle) :
    ∃ M' : Rep (m + 1) ℓ r, ∃ K : KIso (stageN ζ m) M'.1, (K.e M'.1.outer).1 = o := by
  obtain ⟨hz, -⟩ := lemma_3_8_second hL hA
  have hcw := isConeWalk_of_quadA hL hA hz
  rw [hℓ, hr] at hcw
  have hR0 : (ZwalkN ζ m).2 ≤ 0 := by
    have h1 := ZwalkN_succ_east hz
    have hA0 := hA 0 (by omega)
    have hR0 : (ZwalkN ζ 0).2 = 0 := by simp [ZwalkN]
    have hRm : (ZwalkN ζ (m + 1)).2 = (ZwalkN ζ m).2 - 1 := by rw [h1]; simp; ring
    omega
  have hℓ1 : 1 ≤ ℓ := by have := hL m; omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨c, M0, -, ⟨K0⟩⟩ := Thm25.exists_kreps_cone hℓ1 hr1
    (⟨(List.range m).map ζ, hcw⟩ : ConeWalk (m + 1) ℓ r)
  have hrun : stageN ζ m = runSteps ((List.range m).map ζ) := stageN_eq_runSteps ζ m
  have K1 : KIso (stageN ζ m) M0.1 := by rw [hrun]; exact K0
  have hs := KState.good_stageN ζ m
  have hlt : o < 2 * (stageN ζ m).E.length :=
    CycPart.lt_of_cyc hs.perm (KState.outerCycle_mem_cycles _) ho
  let x : Fin (2 * (m + 1)) := K1.e.symm ⟨o, hlt⟩
  have hxe : (K1.e x).1 = o := congrArg Subtype.val (K1.e.apply_symm_apply ⟨o, hlt⟩)
  have hxo : M0.1.IsOuter x := by
    rw [Thm25.kisoEh_outer K1 hs]
    have : (Thm25.kisoEh K1 x).1 = o := hxe
    rw [this]; exact ho
  have hl : leftLen (remark M0.1 x hxo) = ℓ := by
    refine Eq.trans ?_ M0.2.2.1
    unfold leftLen
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [isOuter_remark]; exact Iff.rfl)
  have hr' : rightLen (remark M0.1 x hxo) = r := by
    refine Eq.trans ?_ M0.2.2.2
    unfold rightLen
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [isOuter_remark]; exact Iff.rfl)
  refine ⟨⟨remark M0.1 x hxo, isBipolar_remark M0.2.1 x hxo, hl, hr'⟩,
    { e := K1.e, edgeInv := K1.edgeInv, phi := K1.phi, missing := K1.missing, tail := K1.tail,
      outer := ?_ }, hxe⟩
  change (K1.e x).1 ∈ (stageN ζ m).outerCycle
  rw [hxe]; exact ho

end BipolarBusemann.Internal.Quadrant

end
