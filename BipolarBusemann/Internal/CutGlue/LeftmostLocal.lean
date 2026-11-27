module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.LeftmostScan
public import BipolarBusemann.Internal.CutGlue.LeftmostVertices

/-!
# The local colour lemma at the vertices of a path (packet CG6, part 3)

At a vertex `v = tail p` of a simple source-sink path `P` (`p ∈ P`), scan the darts of `v` with
`rot⁻¹`, starting after a reference dart `ref`: the reverse `α p'` of the previous dart `p'` of `P`,
or, at the source, a fixed dart `a₀` (`SrcRef`) just before the outer corner.  A forward dart `x ≠ p`
at `v` has side colour `true` exactly when it is scanned before `p` (`local_colour`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The scan reference at the source: a forward dart `a₀` at the source just before the outer corner. -/
def SrcRef (M : DirectedMapWithMissing (Fin N)) (s : MapVertex M) (a₀ : Fin N) : Prop :=
  dartTailVertex M a₀ = s ∧ (∀ x, dartTailVertex M x = s → M.IsOuter (M.edgeInv x) → x = a₀) ∧
    M.IsOuter (M.rot⁻¹ a₀) ∧ M.tail (M.rot⁻¹ a₀)

theorem exists_srcRef (hB : IsBipolar M) {s t : MapVertex M} (hs : IsSourceV M s)
    (ht : IsSinkV M t) : ∃ a₀, SrcRef M s a₀ := by
  obtain ⟨y, a, c, hy, hsh, hys, -, -, -⟩ := FaceShape.outer_shape hB hs ht
  set φ := M.toCombinatorialMap.faceSucc with hφ
  have hm := hB.noMissing
  have hall := FaceShape.outer_iff_sameCycle hy
  have hsrc : ∀ x, dartTailVertex M x = s → M.tail x := by
    intro x hx
    exact FaceShape.source_all_tail hm (x := x) (by rw [hx]; exact hs) (Equiv.Perm.SameCycle.refl _ _)
  have hinv : ∀ x, M.rot⁻¹ x = φ (M.edgeInv x) → True := fun _ _ => trivial
  have hρ : ∀ x, M.toCombinatorialMap.rot⁻¹ x = φ (M.edgeInv x) := by
    intro x
    rw [FaceShape.phi_apply, M.edgeInv_invol]
  refine ⟨M.edgeInv (φ.symm y), ?_, ?_, ?_, ?_⟩
  · show dartTailVertex M (M.edgeInv (φ.symm y)) = s
    have : dartTailVertex M (M.edgeInv (φ.symm y)) = dartHeadVertex M (φ.symm y) := rfl
    rw [this, ← FaceShape.vtx_phi, Equiv.apply_symm_apply, hys]
  · intro x hx hxo
    have hxt := hsrc x hx
    have hnt : ¬ M.tail (M.edgeInv x) := (FaceShape.tail_edgeInv hm x).not.mpr (not_not.mpr hxt)
    have hft : CycleChanges.FT φ M.tail (M.edgeInv x) := by
      refine ⟨hnt, ?_⟩
      apply hsrc
      rw [FaceShape.vtx_phi, FaceShape.head_edgeInv]
      exact hx
    have := hsh.ft_eq ((hall _).mp hxo) hft
    have h2 : M.edgeInv x = φ.symm y := by rw [Equiv.eq_symm_apply]; exact this
    rw [← h2, M.edgeInv_invol]
  · rw [hρ, M.edgeInv_invol, Equiv.apply_symm_apply]; exact hy
  · rw [hρ, M.edgeInv_invol, Equiv.apply_symm_apply]
    apply hsrc; exact hys

namespace CutSetup

variable {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
  (h : CutSetup M P side s t)

/-- `ref` is a valid scan reference for the dart `p ∈ P`. -/
def IsRef (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (s : MapVertex M) (a₀ : Fin N)
    (ref p : Fin N) : Prop :=
  (dartTailVertex M p = s ∧ ref = a₀) ∨
    (∃ p' ∈ P, dartHeadVertex M p' = dartTailVertex M p ∧ ref = M.edgeInv p')

omit h in
theorem rotinv_apply (x : Fin N) :
    M.toCombinatorialMap.rot⁻¹ x = M.toCombinatorialMap.faceSucc (M.edgeInv x) := by
  rw [FaceShape.phi_apply, M.edgeInv_invol]

include h

theorem local_colour {a₀ : Fin N} (ha₀ : SrcRef M s a₀) {p ref : Fin N} (hp : p ∈ P)
    (hr : IsRef M P s a₀ ref p) {x : Fin N} (hx : M.tail x)
    (hxv : dartTailVertex M x = dartTailVertex M p) (hxp : x ≠ p) :
    side x = true ↔ scanIdx M.toCombinatorialMap.rot⁻¹ ref x <
      scanIdx M.toCombinatorialMap.rot⁻¹ ref p := by
  have hm := h.noMissing
  set ρ := M.toCombinatorialMap.rot⁻¹ with hρdef
  set v := dartTailVertex M p with hv
  have hvt : v ≠ t := h.tail_ne_snk hp
  have hreftv : dartTailVertex M ref = v := by
    rcases hr with ⟨h1, rfl⟩ | ⟨p', -, h1, rfl⟩
    · exact ha₀.1.trans h1.symm
    · exact h1
  have hcyc : ∀ y, dartTailVertex M y = v → ρ.SameCycle ref y := by
    intro y hy
    rw [Equiv.Perm.sameCycle_inv]
    exact (FaceShape.vtx_eq_iff M _ _).mp (hreftv.trans hy.symm)
  have hcyc' : ∀ y, ρ.SameCycle ref y → dartTailVertex M y = v := by
    intro y hy
    rw [Equiv.Perm.sameCycle_inv] at hy
    exact ((FaceShape.vtx_eq_iff M _ _).mpr hy).symm.trans hreftv
  have hsrc_tail : ∀ y, dartTailVertex M y = s → M.tail y := by
    intro y hy
    exact FaceShape.source_all_tail hm (x := y) (by rw [hy]; exact h.src)
      (Equiv.Perm.SameCycle.refl _ _)
  -- the colour of `φ (α y)` at `v`
  have hphi : ∀ y, dartTailVertex M y = v → y ≠ ref →
      side (ρ y) = side (M.edgeInv y) := by
    intro y hy hyr
    rw [hρdef, rotinv_apply]
    rcases hr with ⟨h3, rfl⟩ | ⟨p', hp', h3, rfl⟩
    · have hno : ¬ M.IsOuter (M.edgeInv y) := fun ho => hyr (ha₀.2.1 y (hy.trans h3) ho)
      exact h.col.2.2.1 _ hno
    · apply h.side_faceSucc
      · rw [FaceShape.head_edgeInv, hy]; exact fun e => h.head_ne_src hp' (h3.trans e)
      · rw [FaceShape.head_edgeInv, hy]; exact hvt
  have hseam : ∀ y, dartTailVertex M y = v → y ≠ ref → y ≠ p → y ∉ P ∧ M.edgeInv y ∉ P := by
    intro y hy hyr hyp
    constructor
    · intro hyP; exact hyp (h.tail_inj hyP hp hy)
    · intro hyP
      rcases hr with ⟨h1, rfl⟩ | ⟨p', hp', h1, rfl⟩
      · apply h.head_ne_src hyP
        rw [FaceShape.head_edgeInv, hy]; exact h1
      · apply hyr
        have : M.edgeInv y = p' := h.head_inj hyP hp' (by
          rw [FaceShape.head_edgeInv, hy, h1])
        rw [← this, M.edgeInv_invol]
  by_cases hxr : x = ref
  · -- `x = ref = a₀`
    have hrf : ref = a₀ := by
      rcases hr with ⟨h1, he⟩ | ⟨p', hp', h1, he⟩
      · exact he
      · exfalso
        have : ¬ M.tail ref := by
          rw [he]; exact (FaceShape.tail_edgeInv hm p').not.mpr (not_not.mpr (h.tail_of_mem hp'))
        exact this (hxr ▸ hx)
    have hvs : v = s := by rw [← hreftv, hrf]; exact ha₀.1
    have hrefp : ref ≠ p := fun e => hxp (hxr.trans e)
    have hlt := scanIdx_lt_period (hcyc p rfl) hrefp.symm
    have hnot : ¬ scanIdx ρ ref x < scanIdx ρ ref p := by
      rw [hxr]; exact not_lt.mpr hlt.le
    refine ⟨fun hc => ?_, fun hc => absurd hc hnot⟩
    exfalso
    have hxP : x ∉ P := fun hxP => hxp (h.tail_inj hxP hp hxv)
    have hxP' : M.edgeInv x ∉ P := fun hxP =>
      h.head_ne_src hxP (by rw [FaceShape.head_edgeInv, hxv]; exact hvs)
    have e1 : side (M.edgeInv x) = side x := h.col.2.2.2 x (by tauto)
    have hout : M.IsOuter (M.edgeInv x) := by
      have := ha₀.2.2.1
      rw [← hrf, ← hxr, rotinv_apply] at this
      exact (outer_faceSucc_iff _).mp this
    have hnt : ¬ M.tail (M.edgeInv x) :=
      (FaceShape.tail_edgeInv hm x).not.mpr (not_not.mpr hx)
    have := h.side_outer hout
    rw [e1, hc] at this
    simp [hnt] at this
  · have hxcyc := hcyc x hxv
    have hpcyc := hcyc p rfl
    have hxv' : dartTailVertex M x = v := hxv
    refine scan_colour side ref p hpcyc ?_ ?_ ?_ hxcyc hxr hxp
    · intro y hy hyr hyp
      have hyv := hcyc' y hy
      obtain ⟨h1, h2⟩ := hseam y hyv hyr hyp
      rw [hphi y hyv hyr]
      exact h.col.2.2.2 y (by tauto)
    · rcases hr with ⟨h3, rfl⟩ | ⟨p', hp', h3, rfl⟩
      · have ho := ha₀.2.2.1
        rw [h.side_outer ho]; exact decide_eq_true ha₀.2.2.2
      · rw [hρdef, rotinv_apply, M.edgeInv_invol]
        rw [h.side_faceSucc p' (h.head_ne_src hp') (by rw [h3]; exact hvt)]
        exact h.side_of_mem hp'
    · intro hpr
      rw [hphi p rfl hpr]
      exact h.side_edgeInv_of_mem hp

end CutSetup

end CutGlue

end BipolarBusemann

end
