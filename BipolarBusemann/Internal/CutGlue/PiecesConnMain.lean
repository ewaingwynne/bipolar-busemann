module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PiecesConn
public import BipolarBusemann.Internal.CutGlue.PiecesRun
public import BipolarBusemann.Internal.CutGlue.RestrictLemmas

/-!
# The cut pieces are connected (packet CG5, part 5b)

`isConnected_restrict`: a restriction of the bipolar map `M` to `SideDarts M P c` is connected.
Every dart is joined to the first dart of `P` (`ConnTo`): the darts of `P`, the reversed darts of `P`
and the external run of colour `c` are joined by vertex steps and face steps, and the closure
steps `LStep`/`RStep` of CG23 are face steps of the restriction (inner darts keep their face) or
edge steps.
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

/-- The darts of `M` that are images of darts of `M'` joined to `b`. -/
def ConnTo {N' : ℕ} (M' : DirectedMapWithMissing (Fin N')) {N : ℕ} (ι : Fin N' ↪ Fin N) (b : Fin N')
    (d : Fin N) : Prop :=
  ∃ d', ι d' = d ∧ MapConn M' b d'

section CnSteps

variable {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
  (hR : IsRestriction M M' ι) {b : Fin N'}

include hR

theorem cn_edgeInv {d : Fin N} (hd : ConnTo M' ι b d) : ConnTo M' ι b (M.edgeInv d) := by
  obtain ⟨d', rfl, hc⟩ := hd
  exact ⟨M'.edgeInv d', (hR.1 d'), conn_trans M' hc (conn_edgeInv M' d')⟩

theorem cn_faceSucc {d : Fin N} (hd : ConnTo M' ι b d) (hφ : M.toCombinatorialMap.faceSucc d ∈ Set.range ι) :
    ConnTo M' ι b (M.toCombinatorialMap.faceSucc d) := by
  obtain ⟨d', rfl, hc⟩ := hd
  exact ⟨M'.toCombinatorialMap.faceSucc d', restr_faceSucc hR d' hφ,
    conn_trans M' hc (conn_faceSucc M' d')⟩

theorem cn_vertex {d e : Fin N} (hd : ConnTo M' ι b d) (he : e ∈ Set.range ι)
    (hc : M.rot.SameCycle d e) : ConnTo M' ι b e := by
  obtain ⟨d', rfl, hcd⟩ := hd
  obtain ⟨e', rfl⟩ := he
  exact ⟨e', rfl, conn_trans M' hcd (conn_of_sameCycle M' (restr_sameCycle_of' hR hc))⟩

end CnSteps

namespace CutSetup

variable (h : CutSetup M P side s t)

include h

theorem seam_mem (c : Bool) {p : Fin N} (hp : p ∈ P) :
    p ∈ SideDarts M P c ∧ M.edgeInv p ∈ SideDarts M P c := by
  rw [h.mem_sideDarts_iff, h.mem_sideDarts_iff, M.edgeInv_invol, h.side_of_mem hp,
    h.side_edgeInv_of_mem hp]
  cases c <;> simp

variable {c : Bool} {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {ι : Fin N' ↪ Fin N}
  (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P c) {b : Fin N'}

include hR hr

theorem cn_P (hb : ConnTo M' ι b (P.head h.ne_nil)) : ∀ p ∈ P, ConnTo M' ι b p := by
  have key : ∀ (l : List (Fin N)) (a : Fin N), (a :: l).IsChain
      (fun d d' => M.rot.SameCycle (M.edgeInv d) d') → (∀ p ∈ a :: l, p ∈ P) →
      ConnTo M' ι b a → ∀ p ∈ a :: l, ConnTo M' ι b p := by
    intro l
    induction l with
    | nil =>
      intro a _ _ ha p hp
      simp only [List.mem_singleton] at hp
      subst hp; exact ha
    | cons b' l ih =>
      intro a hc hmem ha p hp
      rw [List.isChain_cons_cons] at hc
      have hb' : ConnTo M' ι b b' := by
        refine cn_vertex hR (cn_edgeInv hR ha) ?_ hc.1
        rw [hr]; exact (h.seam_mem c (hmem b' (by simp))).1
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ha
      · exact ih b' hc.2 (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hb' p hp'
  obtain ⟨p₀, rest, hP⟩ : ∃ p₀ rest, P = p₀ :: rest := by
    cases hl : P with
    | nil => exact absurd hl h.ne_nil
    | cons p₀ rest => exact ⟨p₀, rest, rfl⟩
  have hhead : P.head h.ne_nil = p₀ := by simp [hP]
  rw [hhead] at hb
  have hc := h.path.1.2
  rw [hP] at hc
  intro p hp
  rw [hP] at hp
  exact key rest p₀ hc (by rw [← hP]; exact fun q hq => hq) hb p hp

theorem cn_closure {Step : Fin N → Fin N → Prop} {Seed : Fin N → Prop}
    (hseed : ∀ a, Seed a → ConnTo M' ι b a)
    (hcol : ∀ a, Seed a → ∀ e, Relation.ReflTransGen Step a e → side e = c)
    (hStep : ∀ x e, Step x e → e = M.toCombinatorialMap.faceSucc x ∨ e = M.edgeInv x) :
    ∀ a, Seed a → ∀ e, Relation.ReflTransGen Step a e → ConnTo M' ι b e := by
  intro a ha e hch
  induction hch with
  | refl => exact hseed a ha
  | @tail x e hch' hstep ih =>
    have hside := hcol a ha e (hch'.tail hstep)
    have hmem : e ∈ Set.range ι := by
      rw [hr, h.mem_sideDarts_iff]; exact Or.inl hside
    rcases hStep x e hstep with rfl | rfl
    · exact cn_faceSucc hR ih hmem
    · exact cn_edgeInv hR ih

theorem cn_outer_true (hc : c = true) (hP : ∀ p ∈ P, ConnTo M' ι b p) {d : Fin N} (hd : M.IsOuter d)
    (hs : side d = true) : ConnTo M' ι b d := by
  subst hc
  obtain ⟨y, a, c', ha, hc', hall, hT, hF, hys, hyt⟩ := h.outer_run
  have hout : ∀ i < a + c', M.IsOuter (M.toCombinatorialMap.faceSucc^[i] y) :=
    fun i hi => (hall _).mpr ⟨i, hi, rfl⟩
  have hside : ∀ i < a, side (M.toCombinatorialMap.faceSucc^[i] y) = true := fun i hi => by
    rw [h.side_outer (hout i (by omega))]; simp [hT i hi]
  have hrange : ∀ i < a, M.toCombinatorialMap.faceSucc^[i] y ∈ Set.range ι := fun i hi => by
    rw [hr, h.mem_sideDarts_iff]; exact Or.inl (hside i hi)
  have hcn : ∀ i < a, ConnTo M' ι b (M.toCombinatorialMap.faceSucc^[i] y) := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨p₀, rest, hP'⟩ : ∃ p₀ rest, P = p₀ :: rest := by
        cases hl : P with
        | nil => exact absurd hl h.ne_nil
        | cons p₀ rest => exact ⟨p₀, rest, rfl⟩
      have hp₀ : p₀ ∈ P := by rw [hP']; simp
      refine cn_vertex hR (hP p₀ hp₀) (hrange 0 hi) ?_
      have := h.path.2.1 p₀ (by rw [hP']; rfl)
      exact (FaceShape.vtx_eq_iff M p₀ y).mp (by rw [this, hys])
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact cn_faceSucc hR (ih (by omega)) (by rw [← Function.iterate_succ_apply' M.toCombinatorialMap.faceSucc]; exact hrange (i + 1) hi)
  obtain ⟨i, hi, rfl⟩ := (hall d).mp hd
  have : i < a := by
    by_contra hge
    have := hF (i - a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    have h2 := h.side_outer hd
    rw [hs] at h2
    simp [this] at h2
  exact hcn i this

theorem cn_outer_false (hc : c = false) (hP : ∀ p ∈ P, ConnTo M' ι b p) {d : Fin N} (hd : M.IsOuter d)
    (hs : side d = false) : ConnTo M' ι b d := by
  subst hc
  obtain ⟨y, a, c', ha, hc', hall, hT, hF, hys, hyt⟩ := h.outer_run
  have hout : ∀ i < a + c', M.IsOuter (M.toCombinatorialMap.faceSucc^[i] y) :=
    fun i hi => (hall _).mpr ⟨i, hi, rfl⟩
  have hside : ∀ j < c', side (M.toCombinatorialMap.faceSucc^[a + j] y) = false := fun j hj => by
    rw [h.side_outer (hout (a + j) (by omega))]; simp [hF j hj]
  have hrange : ∀ j < c', M.toCombinatorialMap.faceSucc^[a + j] y ∈ Set.range ι := fun j hj => by
    rw [hr, h.mem_sideDarts_iff]; exact Or.inl (hside j hj)
  have hcn : ∀ j < c', ConnTo M' ι b (M.toCombinatorialMap.faceSucc^[a + j] y) := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨q, hq⟩ : ∃ q, P.getLast? = some q := by
        cases hl : P.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h.ne_nil
        | some q => exact ⟨q, rfl⟩
      have hqP : q ∈ P := List.mem_of_getLast? hq
      have hqh : dartHeadVertex M q = t := h.path.2.2.1 q (by rw [hq]; rfl)
      refine cn_vertex hR (cn_edgeInv hR (hP q hqP)) (hrange 0 hj) ?_
      refine (FaceShape.vtx_eq_iff M (M.edgeInv q) _).mp ?_
      change dartHeadVertex M q = _
      rw [hqh]; simpa using hyt.symm
    | succ j ih =>
      intro hj
      rw [← add_assoc, Function.iterate_succ_apply']
      exact cn_faceSucc hR (by simpa using ih (by omega))
        (by rw [← Function.iterate_succ_apply' M.toCombinatorialMap.faceSucc]
            simpa [add_assoc] using hrange (j + 1) hj)
  obtain ⟨i, hi, rfl⟩ := (hall d).mp hd
  have hge : a ≤ i := by
    by_contra hlt
    have h2 := h.side_outer hd
    rw [hs] at h2
    have := hT i (by omega)
    simp [this] at h2
  have := hcn (i - a) (by omega)
  rwa [Nat.add_sub_cancel' hge] at this

theorem cn_all (hb : ConnTo M' ι b (P.head h.ne_nil)) : ∀ x ∈ Set.range ι, ConnTo M' ι b x := by
  have hP := h.cn_P hR hr hb
  have hP2 : ∀ p ∈ P, ConnTo M' ι b (M.edgeInv p) := fun p hp => cn_edgeInv hR (hP p hp)
  have hPred : ∀ a e, Relation.ReflTransGen (LStep M P) a e →
      Relation.ReflTransGen (LStep M P) a e := fun _ _ h => h
  have hsteps : ∀ x e, LStep M P x e → e = M.toCombinatorialMap.faceSucc x ∨ e = M.edgeInv x := by
    rintro x e (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hstepsR : ∀ x e, RStep M P x e → e = M.toCombinatorialMap.faceSucc x ∨ e = M.edgeInv x := by
    rintro x e (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hα : ∀ x, ConnTo M' ι b x → ConnTo M' ι b (M.edgeInv x) := fun x hx => cn_edgeInv hR hx
  have hinvol : ∀ x, M.edgeInv (M.edgeInv x) = x := M.edgeInv_invol
  intro x hx
  rw [hr] at hx
  cases c
  · -- right side
    have hcl := h.cn_closure hR hr (b := b) (Step := RStep M P)
      (Seed := fun a => a ∈ M.lrDarts ∨ ∃ p ∈ P, a = M.edgeInv p)
      (fun a ha => by
        rcases ha with ha | ⟨p, hp, rfl⟩
        · exact h.cn_outer_false hR hr rfl hP ha.2.2 (h.col.2.1 a (Or.inl ha))
        · exact hP2 p hp)
      (fun a ha e he => rset_subset h.col ⟨a, ha, he⟩) hstepsR
    rw [sideDarts_false_eq h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩] at hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, hch⟩ := hx
      exact hcl a ha x hch
    · obtain ⟨a, ha, hch⟩ := hx
      have := hα _ (hcl a ha _ hch)
      rwa [hinvol] at this
  · -- left side
    have hcl := h.cn_closure hR hr (b := b) (Step := LStep M P)
      (Seed := fun a => a ∈ M.ulDarts ∨ a ∈ P)
      (fun a ha => by
        rcases ha with ha | hp
        · exact h.cn_outer_true hR hr rfl hP ha.2.2 (h.col.1 a (Or.inl ha))
        · exact hP a hp)
      (fun a ha e he => lset_subset h.col ⟨a, ha, he⟩) hsteps
    rw [sideDarts_true_eq h.bip ⟨s, t, h.src, h.snk, h.path, h.simple⟩] at hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, hch⟩ := hx
      exact hcl a ha x hch
    · obtain ⟨a, ha, hch⟩ := hx
      have := hα _ (hcl a ha _ hch)
      rwa [hinvol] at this

/-- A restriction of a bipolar map to a closed side of a simple source-sink path is connected. -/
theorem isConnected_restrict : M'.toCombinatorialMap.IsConnected := by
  have hp₀ : P.head h.ne_nil ∈ P := List.head_mem h.ne_nil
  have hmem : P.head h.ne_nil ∈ Set.range ι := by
    rw [hr]; exact (h.seam_mem c hp₀).1
  obtain ⟨b, hb⟩ := hmem
  have hcb : ConnTo M' ι b (P.head h.ne_nil) := ⟨b, hb, Relation.ReflTransGen.refl⟩
  have hall := h.cn_all hR hr hcb
  have key : ∀ x, MapConn M' b x := fun x => by
    obtain ⟨x', hx', hc⟩ := hall (ι x) ⟨x, rfl⟩
    rwa [← ι.injective hx']
  intro d e
  exact conn_trans M' (conn_symm M' (key d)) (key e)

end CutSetup

end CutGlue

end BipolarBusemann

end
