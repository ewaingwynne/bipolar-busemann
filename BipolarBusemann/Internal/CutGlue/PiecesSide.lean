module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SideSets
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# The side colouring along the faces and around the vertices (packet CG5, part 1)

Let `M` be bipolar with source `s` and sink `t`, `P` a simple source-sink path and `side` the planar
side colouring of `side_coloring` (`IsSideColouring`).  We bundle the data as `CutSetup` and prove:

* `mem_sideDarts_iff`: `SideDarts M P c = {d | side d = c ∨ side (α d) = c}`;
* `side_faceSucc`: `side (φ d) = side d` unless `d` ends at a pole;
* `side_rot`, `side_eq_of_not_onPath`: around a vertex that is not on `P`, the colouring is constant.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {P : List (Fin N)} {side : Fin N → Bool}
  {s t : MapVertex M}

/-- The data of a cut: a bipolar map, a simple source-sink path and its side colouring. -/
structure CutSetup (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (side : Fin N → Bool)
    (s t : MapVertex M) : Prop where
  bip : IsBipolar M
  src : IsSourceV M s
  snk : IsSinkV M t
  path : IsDartPathFromTo M s t P
  simple : IsSimplePath M P
  col : IsSideColouring M P side

theorem exists_cutSetup (hB : IsBipolar M) (hP : IsSSPath M P) :
    ∃ (side : Fin N → Bool) (s t : MapVertex M), CutSetup M P side s t := by
  obtain ⟨side, hs⟩ := exists_sideColouring hB hP
  obtain ⟨s, t, hs', ht', hPt, hsimp⟩ := hP
  exact ⟨side, s, t, ⟨hB, hs', ht', hPt, hsimp, hs⟩⟩

theorem rot_eq' (M : DirectedMapWithMissing (Fin N)) (x : Fin N) :
    M.rot x = M.edgeInv (M.toCombinatorialMap.faceSucc.symm x) := by
  have : M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.faceSucc.symm x) = x :=
    Equiv.apply_symm_apply _ _
  set y := M.toCombinatorialMap.faceSucc.symm x
  change M.rot.symm (M.edgeInv y) = x at this
  rw [Equiv.symm_apply_eq] at this
  exact this.symm

theorem vtx_rot' (M : DirectedMapWithMissing (Fin N)) (x : Fin N) :
    dartTailVertex M (M.rot x) = dartTailVertex M x :=
  Quotient.sound ⟨-1, by simp⟩

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem noMissing (d : Fin N) : ¬ M.missing d := h.bip.noMissing d

theorem tail_of_mem {p : Fin N} (hp : p ∈ P) : M.tail p := (h.path.1.1 p hp).2

theorem side_of_mem {p : Fin N} (hp : p ∈ P) : side p = true := h.col.1 _ (Or.inr hp)

theorem side_edgeInv_of_mem {p : Fin N} (hp : p ∈ P) : side (M.edgeInv p) = false :=
  h.col.2.1 _ (Or.inr (by rw [M.edgeInv_invol]; exact hp))

theorem ne_nil : P ≠ [] := by
  intro hP
  have hst : s = t := h.path.2.2.2 hP
  subst hst
  exact FaceShape.not_source_and_sink h.noMissing s ⟨h.src, h.snk⟩

theorem not_mem_edgeInv_of_mem {p : Fin N} (hp : p ∈ P) : M.edgeInv p ∉ P := fun h' => by
  have h1 := h.tail_of_mem hp
  have h2 := h.tail_of_mem h'
  exact (FaceShape.tail_edgeInv h.noMissing p).mp h2 h1

theorem lset_iff (d : Fin N) : d ∈ Lset M P ↔ side d = true := by
  refine ⟨lset_subset h.col, fun hd => ?_⟩
  rcases lset_rset_cover h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩ d with h1 | h1
  · exact h1
  · have := rset_subset h.col h1
    rw [hd] at this; exact absurd this (by decide)

theorem rset_iff (d : Fin N) : d ∈ Rset M P ↔ side d = false := by
  refine ⟨rset_subset h.col, fun hd => ?_⟩
  rcases lset_rset_cover h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩ d with h1 | h1
  · have := lset_subset h.col h1
    rw [hd] at this; exact absurd this (by decide)
  · exact h1

/-- The closed sides are the darts of colour `c` and the reverses of darts of colour `c`. -/
theorem mem_sideDarts_iff (c : Bool) (d : Fin N) :
    d ∈ SideDarts M P c ↔ side d = c ∨ side (M.edgeInv d) = c := by
  have hP : IsSSPath M P := ⟨s, t, h.src, h.snk, h.path, h.simple⟩
  cases c
  · rw [sideDarts_false_eq h.bip hP]
    simp only [Set.mem_ofPred_eq, h.rset_iff]
  · rw [sideDarts_true_eq h.bip hP]
    simp only [Set.mem_ofPred_eq, h.lset_iff]

theorem side_outer {d : Fin N} (hd : M.IsOuter d) : side d = decide (M.tail d) := by
  rcases outer_mem_arcs h.noMissing hd with hu | hl
  · have := h.col.1 d (Or.inl hu)
    rw [this]; simp [ulDarts_tail hu]
  · have := h.col.2.1 d (Or.inl hl)
    rw [this]; simp [hl.2.1]

/-- The corners of the external face: `tail` changes along `φ` only at the poles. -/
theorem outer_corner {d : Fin N} (hd : M.IsOuter d)
    (hne : ¬ (M.tail d ↔ M.tail (M.toCombinatorialMap.faceSucc d))) :
    dartHeadVertex M d = s ∨ dartHeadVertex M d = t := by
  obtain ⟨y, a, c, hy, hsh, hys, hyt, -, -⟩ := FaceShape.outer_shape h.bip h.src h.snk
  have hc : M.toCombinatorialMap.faceSucc.SameCycle y d := (FaceShape.outer_iff_sameCycle hy d).mp hd
  by_cases ht : M.tail d
  · right
    have hn : ¬ M.tail (M.toCombinatorialMap.faceSucc d) := fun h' => hne ⟨fun _ => h', fun _ => ht⟩
    have := hsh.tf_eq hc ⟨ht, hn⟩
    rw [this, hyt]
  · left
    have hp : M.tail (M.toCombinatorialMap.faceSucc d) := by
      by_contra h'; exact hne ⟨fun a => absurd a ht, fun a => absurd a h'⟩
    have := hsh.ft_eq hc ⟨ht, hp⟩
    rw [← FaceShape.vtx_phi, this, hys]

theorem side_faceSucc (d : Fin N) (hs : dartHeadVertex M d ≠ s) (ht : dartHeadVertex M d ≠ t) :
    side (M.toCombinatorialMap.faceSucc d) = side d := by
  by_cases ho : M.IsOuter d
  · have ho' : M.IsOuter (M.toCombinatorialMap.faceSucc d) := (outer_faceSucc_iff d).mpr ho
    rw [h.side_outer ho, h.side_outer ho']
    have : (M.tail d ↔ M.tail (M.toCombinatorialMap.faceSucc d)) := by
      by_contra hne
      rcases h.outer_corner ho hne with h1 | h1
      · exact hs h1
      · exact ht h1
    simp only [decide_eq_decide]
    exact this.symm
  · exact h.col.2.2.1 d ho

/-- Rotation preserves the colour at a vertex off the poles, as long as no seam dart is involved. -/
theorem side_rot (x : Fin N) (hs : dartTailVertex M x ≠ s) (ht : dartTailVertex M x ≠ t)
    (h1 : M.rot x ∉ P) (h2 : M.edgeInv (M.rot x) ∉ P) : side (M.rot x) = side x := by
  set y := M.toCombinatorialMap.faceSucc.symm x with hy
  have hyx : M.toCombinatorialMap.faceSucc y = x := Equiv.apply_symm_apply _ _
  have hhead : dartHeadVertex M y = dartTailVertex M x := by
    rw [← hyx, FaceShape.vtx_phi]
  have e1 : side x = side y := by
    rw [← hyx]; exact h.side_faceSucc y (hhead ▸ hs) (hhead ▸ ht)
  have hr : M.rot x = M.edgeInv y := rot_eq' M x
  have hseam : ¬ (y ∈ P ∨ M.edgeInv y ∈ P) := by
    rintro (h3 | h3)
    · apply h2; rw [hr, M.edgeInv_invol]; exact h3
    · apply h1; rw [hr]; exact h3
  rw [hr, h.col.2.2.2 y hseam, e1]

/-- A vertex lies on the path `P` if it is the tail or the head of a dart of `P`. -/
def OnPath (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (v : MapVertex M) : Prop :=
  ∃ p ∈ P, dartTailVertex M p = v ∨ dartHeadVertex M p = v

theorem s_onPath : OnPath M P s := by
  obtain ⟨p, ps, hP⟩ := List.exists_cons_of_ne_nil h.ne_nil
  refine ⟨p, by rw [hP]; simp, Or.inl ?_⟩
  have := h.path.2.1 p (by rw [hP]; simp)
  exact this

theorem t_onPath : OnPath M P t := by
  obtain ⟨p, hp⟩ : ∃ p, P.getLast? = some p := by
    cases hl : P.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ne_nil
    | some p => exact ⟨p, rfl⟩
  exact ⟨p, List.mem_of_getLast? hp, Or.inr (h.path.2.2.1 p (by rw [hp]; rfl))⟩

theorem not_onPath_ne {v : MapVertex M} (hv : ¬ OnPath M P v) : v ≠ s ∧ v ≠ t :=
  ⟨fun e => hv (e ▸ h.s_onPath), fun e => hv (e ▸ h.t_onPath)⟩

omit h in
theorem rot_not_seam {x : Fin N} (hv : ¬ OnPath M P (dartTailVertex M x)) :
    M.rot x ∉ P ∧ M.edgeInv (M.rot x) ∉ P := by
  constructor
  · intro hp
    exact hv ⟨_, hp, Or.inl (vtx_rot' M x)⟩
  · intro hp
    refine hv ⟨_, hp, Or.inr ?_⟩
    unfold dartHeadVertex
    rw [M.edgeInv_invol]
    exact vtx_rot' M x

theorem side_rot_of_not_onPath {x : Fin N} (hv : ¬ OnPath M P (dartTailVertex M x)) :
    side (M.rot x) = side x := by
  obtain ⟨hs, ht⟩ := h.not_onPath_ne hv
  obtain ⟨h1, h2⟩ := rot_not_seam hv
  exact h.side_rot x hs ht h1 h2

theorem side_eq_of_not_onPath {x y : Fin N} (hv : ¬ OnPath M P (dartTailVertex M x))
    (hxy : M.rot.SameCycle x y) : side y = side x := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hvn : ∀ n : ℕ, dartTailVertex M ((M.rot ^ n) x) = dartTailVertex M x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih' => rw [pow_succ', Equiv.Perm.mul_apply, vtx_rot', ih']
    have hv' : ¬ OnPath M P (dartTailVertex M ((M.rot ^ n) x)) := by
      rwa [hvn n]
    rw [h.side_rot_of_not_onPath hv', ih]

end CutSetup

end CutGlue

end BipolarBusemann

end
