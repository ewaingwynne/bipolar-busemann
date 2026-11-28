module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodGlue
public import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic

/-!
# The glued geodesic with the prefix property (packet G4c, part 1)

`exists_infGeodesicHP_prefix`: for every vertex `x` of a good sample path there are a base bead `b`
(a cut time `m0` with `x < (stageN ζ m0).nv`) and an infinite XDP geodesic `p` from `x` such that for
every later cut time `m` and **every** frame `F` of the base at `m`, `p i = F.eids[i]` for all
`i < F.eids.length`.  (`exists_infGeodesicHP` only produces `p` from a particular choice of frames.)
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- The frozen `IsInfGeodesic` is the internal `IsInfGeodesicHP` (after the R6 re-freeze). -/
theorem isInfGeodesic_iff_HP (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) :
    BipolarBusemann.IsInfGeodesic X ζ x p ↔ IsInfGeodesicHP X ζ x p := Iff.rfl

theorem exists_infGeodesicHP_prefix (hg : BeadGood ζ) (X : XDPKind) (left : Bool) (x : ℕ) :
    ∃ (m0 : ℕ) (_ : IsCut ζ m0) (b : Base ζ x m0) (p : ℕ → ℕ), IsInfGeodesicHP X ζ x p ∧
      ∀ m (_ : m0 + 1 ≤ m) (_ : IsCut ζ m) (F : Frame b X left m) (i : ℕ) (hi : i < F.eids.length),
        p i = F.eids[i] := by
  obtain ⟨m0, hc0, hx⟩ := exists_cut_nv hg x
  obtain ⟨b⟩ := exists_base hg.1 hc0.1 hx
  let P : ℕ → Prop := fun m => IsCut ζ m ∧ m0 + 1 ≤ m
  have hinf : (setOf P).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨m, hm, hmc⟩ := exists_cut_ge hg (max a m0 + 1)
    exact ⟨m, ⟨hmc, by omega⟩, by omega⟩
  obtain ⟨mk, hmk, hmono⟩ : ∃ mk : ℕ → ℕ, (∀ k, P (mk k)) ∧ StrictMono mk :=
    ⟨Nat.nth P, fun k => Nat.nth_mem_of_infinite hinf k, Nat.nth_strictMono hinf⟩
  let F : ∀ k, Frame b X left (mk k) := fun k =>
    Classical.choice (exists_frame hg b hc0 X left (hmk k).2 (hmk k).1)
  let E : ℕ → List ℕ := fun k => (F k).eids
  have hstep : ∀ k, ∃ k', E (k + 1) = E k ++ k' ∧ k' ≠ [] := fun k =>
    frame_prefix hg b hc0 X left (hmk k).2 (hmk k).1
      (by have := hmono (show k < k + 1 by omega); omega)
      (hmk (k + 1)).1 (F k) (F (k + 1))
  have hpre : ∀ j k, j ≤ k → E j <+: E k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih =>
      obtain ⟨k', hk', -⟩ := hstep k
      exact ih.trans ⟨k', hk'.symm⟩
  have hlen : ∀ k, k ≤ (E k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨k', hk', hne⟩ := hstep k
      rw [hk']
      have : 0 < k'.length := List.length_pos_iff.mpr hne
      simp only [List.length_append]
      omega
  have hinfgeo : IsInfGeodesicHP X ζ x (fun i => (E (i + 1)).getD i 0) := by
    apply isInfGeodesicHP_of_beadGeod hg.1 X
    intro n
    refine ⟨E (n + 1), ?_, by have := hlen (n + 1); omega, fun i hi => ?_⟩
    · refine ⟨mk (n + 1), (F (n + 1)).bm, vmap (F (n + 1)).hR b.xv, (F (n + 1)).t, (F (n + 1)).g,
        (hmk (n + 1)).1, ?_, ?_, rfl⟩
      · rw [vid_vmap_bead hg.1 (by have := (hmk (n + 1)).2; omega) hc0.1 b.bm.K (F (n + 1)).bm.K
          (F (n + 1)).hR (F (n + 1)).hid, b.hxv]
      · have := (F (n + 1)).hg
        cases left
        · exact this.1
        · exact this.1
    · have hi1 : i < (E (i + 1)).length := by have := hlen (i + 1); omega
      have h1 := getD_eq_of_prefix (hpre (i + 1) (max (i + 1) (n + 1)) (le_max_left _ _)) hi1
      have h2 := getD_eq_of_prefix (hpre (n + 1) (max (i + 1) (n + 1)) (le_max_right _ _)) hi
      exact h1.trans h2.symm
  refine ⟨m0, hc0, b, _, hinfgeo, ?_⟩
  intro m hm hc F' i hi
  have hkm : m + 1 ≤ mk (m + 1) := hmono.id_le (m + 1)
  obtain ⟨kk, hkk, -⟩ := frame_prefix hg b hc0 X left hm hc hkm (hmk (m + 1)).1 F' (F (m + 1))
  have hA : F'.eids <+: E (m + 1) := ⟨kk, hkk.symm⟩
  set T := max (i + 1) (m + 1) with hT
  have hB : E (m + 1) <+: E T := hpre _ _ (le_max_right _ _)
  have hC : E (i + 1) <+: E T := hpre _ _ (le_max_left _ _)
  have hi1 : i < (E (i + 1)).length := by have := hlen (i + 1); omega
  have e1 := getD_eq_of_prefix hC hi1
  have e2 := getD_eq_of_prefix (hA.trans hB) hi
  show (E (i + 1)).getD i 0 = _
  rw [e1, ← e2]
  simp [List.getD_eq_getElem?_getD, hi]

end BipolarBusemann.Internal.Quadrant

end
