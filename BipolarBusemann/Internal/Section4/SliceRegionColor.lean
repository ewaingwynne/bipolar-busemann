module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanPlane

/-!
# Slice structure (packet SS), the planar source: dart colourings of a stage map

The stage map `kmapCM (stageN ζ K)` is a finite planar map whose faces are the recorded faces and the external
face `outerCycle`.  `planar_cycle_eq_faceBoundary` (DLQG1) writes a mod-two cycle as a sum of face boundaries.

* `stage_coloring`: if the chain `γ + A` (`γ` a set of edges, `A` a list of darts) has even degree at every
  vertex, there is a function `g` on darts with `g d + g (d xor 1) = [d / 2 ∈ γ]` which is constant along every
  face cycle up to the indicator of `A`.
* `coloring_rot`, `coloring_vertex`: the rule for one rotation step, and the vertex lemma: at a vertex with
  exactly two darts of `γ` and no switching corner the two darts have different colours.
* `walk_parity`: the chain of a walk of darts has even degree except at its two ends.
* `outer_arc`, `outer_infix_switch`: two outer darts at different vertices cut an arc `A` out of the outer cycle,
  and membership in `A` changes along the face permutation only at the ends of the arc.
* `stage_path_coloring_arc`, `stage_path_coloring`: for a simple path of the stage between two vertices of the outer cycle there is a
  colouring that changes exactly across the edges of the path, is constant on the darts of every recorded face
  and takes one value on the left darts of all the edges of the path (the discrete Jordan fact for a path
  joining two boundary vertices).
-/

@[expose] public section

open DirectedDistances.PlanarMap (CombinatorialMap planar_cycle_eq_faceBoundary edgeClass vertexClass
  faceClass faceBoundary vertexBoundary faceBoundary_apply EdgeSpace FaceSpace)

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState

/-- The mod-two edge chain `γ + A` read on darts (`A` is a list of darts). -/
def sliceCst (γ : Finset ℕ) (A : List ℕ) (d : ℕ) : ZMod 2 :=
  (if d / 2 ∈ γ then 1 else 0) + (if d ∈ A then 1 else 0) + (if d ^^^ 1 ∈ A then 1 else 0)

theorem sliceCst_xor (γ : Finset ℕ) (A : List ℕ) (d : ℕ) : sliceCst γ A (d ^^^ 1) = sliceCst γ A d := by
  unfold sliceCst
  rw [xor1_div, xor1_xor1]
  ring

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination a * h2

open Classical in
/-- **The dart colouring of a stage.**  If the chain `γ + A` has even degree at every vertex of the stage, there is
a function `g` on darts that changes across an edge exactly when the edge is in `γ`, and that is constant along
every face cycle up to the indicator of `A`. -/
theorem stage_coloring {s : KState} (h : Good s) (γ : Finset ℕ) (A : List ℕ)
    (hvb : ∀ v : ℕ, (∑ d ∈ Finset.range (2 * s.E.length),
      if s.vt d = v then sliceCst γ A d else 0) = 0) :
    ∃ g : ℕ → ZMod 2,
      (∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ γ then 1 else 0) ∧
      (∀ d d' : Fin (2 * s.E.length), (phiOf h).SameCycle d d' →
        g d.1 + (if d.1 ∈ A then 1 else 0) = g d'.1 + (if d'.1 ∈ A then 1 else 0)) := by
  set N := s.E.length with hN
  set M := kmapCM s h with hM
  let cstage : EdgeSpace M := Quotient.lift (fun D : Fin (2 * N) => sliceCst γ A D.1) (by
    intro D D' hDD
    rcases (CombinatorialMap.edgeInv_sameCycle_iff M D D').mp hDD with h1 | h1
    · rw [h1]
    · have : D'.1 = D.1 ^^^ 1 := by rw [h1]; rfl
      simp only [this, sliceCst_xor])
  have hcs : ∀ D : Fin (2 * N), cstage (edgeClass M D) = sliceCst γ A D.1 := fun D => rfl
  have hvb' : vertexBoundary M cstage = 0 := by
    funext v
    refine Quotient.inductionOn v (fun D0 => ?_)
    have hterm : ∀ D : Fin (2 * N),
        (if vertexClass M D = Quotient.mk _ D0 then cstage (edgeClass M D) else 0) =
        (fun d : ℕ => if s.vt d = s.vt D0.1 then sliceCst γ A d else 0) D.1 := by
      intro D
      have h1 : vertexClass M D = Quotient.mk _ D0 ↔ M.rot.SameCycle D D0 := Quotient.eq
      have h2 := (Good.vt_eq_iff h (x := D) (y := D0))
      rw [hcs D]; beta_reduce
      by_cases hD : s.vt D.1 = s.vt D0.1
      · simp only [h1.mpr (h2.mp hD), hD, ite_true]
      · simp only [show ¬ (vertexClass M D = Quotient.mk _ D0) from fun hh => hD (h2.mpr (h1.mp hh)), hD, ite_false]
    change ∑ D : Fin (2 * N), (if vertexClass M D = Quotient.mk _ D0 then
        cstage (edgeClass M D) else 0) = 0
    rw [Finset.sum_congr rfl (fun D _ => hterm D),
      Fin.sum_univ_eq_sum_range (fun d : ℕ => if s.vt d = s.vt D0.1 then sliceCst γ A d else 0) (2 * N)]
    exact hvb _
  obtain ⟨S, hS⟩ := planar_cycle_eq_faceBoundary M (kmap_isPlanar h) cstage hvb'
  have hg : ∀ (d : ℕ) (hd : d < 2 * s.E.length),
      (fun d => if hd : d < 2 * s.E.length then S (faceClass M ⟨d, hd⟩) + (if d ∈ A then 1 else 0) else 0) d =
        S (faceClass M ⟨d, hd⟩) + (if d ∈ A then 1 else 0) := fun d hd => by simp [hd]
  refine ⟨fun d => if hd : d < 2 * s.E.length then S (faceClass M ⟨d, hd⟩) + (if d ∈ A then 1 else 0) else 0,
    fun d hd => ?_, fun d d' hdd => ?_⟩
  · have hd' : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
    rw [hg d hd, hg _ hd']
    have key := faceBoundary_apply M S ⟨d, hd⟩
    rw [hS, hcs] at key
    have e : M.edgeInv ⟨d, hd⟩ = ⟨d ^^^ 1, hd'⟩ := rfl
    rw [e] at key
    simp only [sliceCst] at key
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination (-1 : ZMod 2) * key +
      ((if d ∈ A then 1 else 0) + (if d ^^^ 1 ∈ A then 1 else 0)) * h2
  · rw [hg d.1 d.2, hg d'.1 d'.2]
    have e : faceClass M d = faceClass M d' := by
      apply Quotient.sound
      change M.faceSucc.SameCycle d d'
      rw [hM, kmapCM_faceSucc]; exact hdd
    have e1 : (⟨d.1, d.2⟩ : Fin (2 * s.E.length)) = d := rfl
    have e2 : (⟨d'.1, d'.2⟩ : Fin (2 * s.E.length)) = d' := rfl
    rw [e1, e2, e, add_assoc, add_assoc, zmod2_add_self, zmod2_add_self]

/-- Constancy along an orbit segment without weights. -/
theorem orbit_const_zmod2 {α : Type*} (π : Equiv.Perm α) (g w : α → ZMod 2)
    (hg : ∀ d, g (π d) = g d + w d) (D : α) (m : ℕ) (hw : ∀ j < m, w ((π ^ j) D) = 0) :
    g ((π ^ m) D) = g D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hg, ih (fun j hj => hw j (by omega)), hw m (by omega), add_zero]

section Rot

variable {s : KState} (h : Good s) {γ : Finset ℕ} {A : List ℕ} {g : ℕ → ZMod 2}

open Classical in
/-- The weight of one rotation step for a dart colouring. -/
def sliceRotW (h : Good s) (γ : Finset ℕ) (A : List ℕ) (D : Fin (2 * s.E.length)) : ZMod 2 :=
  (if D.1 ∈ A then 1 else 0) + (if ((phiOf h)⁻¹ D).1 ∈ A then 1 else 0) +
    (if ((kmapCM s h).rot D).1 / 2 ∈ γ then 1 else 0)

include h in
theorem coloring_rot (hP1 : ∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ γ then 1 else 0)
    (hP2 : ∀ d d' : Fin (2 * s.E.length), (phiOf h).SameCycle d d' →
        g d.1 + (if d.1 ∈ A then 1 else 0) = g d'.1 + (if d'.1 ∈ A then 1 else 0))
    (D : Fin (2 * s.E.length)) :
    g ((kmapCM s h).rot D).1 = g D.1 + sliceRotW h γ A D := by
  have hrot : ((kmapCM s h).rot D).1 = ((phiOf h)⁻¹ D).1 ^^^ 1 := rfl
  have h1 := hP1 ((phiOf h)⁻¹ D).1 ((phiOf h)⁻¹ D).2
  have h2 := hP2 ((phiOf h)⁻¹ D) D ⟨1, by simp⟩
  unfold sliceRotW
  rw [hrot, xor1_div]
  have h2' : (2 : ZMod 2) = 0 := by decide
  linear_combination h1 - h2 - (g D.1 + (if D.1 ∈ A then 1 else 0)) * h2'

theorem vt_rot_pow (D : Fin (2 * s.E.length)) (j : ℕ) :
    s.vt (((kmapCM s h).rot ^ j) D).1 = s.vt D.1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, Good.vt_rot, ih]

include h in
/-- **The vertex lemma.**  At a vertex without switching corner where exactly two darts `D1`, `D2` carry an edge
of `γ`, the colours of `D1` and `D2` differ. -/
theorem coloring_vertex (hP1 : ∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ γ then 1 else 0)
    (hP2 : ∀ d d' : Fin (2 * s.E.length), (phiOf h).SameCycle d d' →
        g d.1 + (if d.1 ∈ A then 1 else 0) = g d'.1 + (if d'.1 ∈ A then 1 else 0))
    {D1 D2 : Fin (2 * s.E.length)} (hne : D1 ≠ D2)
    (hv : s.vt D1.1 = s.vt D2.1) (h2 : D2.1 / 2 ∈ γ)
    (honly : ∀ D : Fin (2 * s.E.length), s.vt D.1 = s.vt D1.1 → D.1 / 2 ∈ γ → D = D1 ∨ D = D2)
    (hsw : ∀ D : Fin (2 * s.E.length), s.vt D.1 = s.vt D1.1 → (D.1 ∈ A ↔ ((phiOf h)⁻¹ D).1 ∈ A)) :
    g D2.1 = g D1.1 + 1 := by
  classical
  have hsc : (kmapCM s h).rot.SameCycle D1 D2 := (Good.vt_eq_iff h).mp hv
  obtain ⟨m0, hm0⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ m, ((kmapCM s h).rot ^ m) D1 = D2 := ⟨m0, hm0⟩
  have hm : ((kmapCM s h).rot ^ (Nat.find hex)) D1 = D2 := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ((kmapCM s h).rot ^ j) D1 ≠ D2 := fun j hj => Nat.find_min hex hj
  have hm0' : Nat.find hex ≠ 0 := by
    intro h0; rw [h0] at hm; exact hne (by simpa using hm)
  obtain ⟨m', hm'⟩ : ∃ m', Nat.find hex = m' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hswz : ∀ D : Fin (2 * s.E.length), s.vt D.1 = s.vt D1.1 →
      ((if D.1 ∈ A then 1 else 0) + (if ((phiOf h)⁻¹ D).1 ∈ A then 1 else 0) : ZMod 2) = 0 := by
    intro D hD
    by_cases hA : D.1 ∈ A
    · simp only [hA, (hsw D hD).mp hA, ite_true]; decide
    · have hA' : ((phiOf h)⁻¹ D).1 ∉ A := fun hh => hA ((hsw D hD).mpr hh)
      rw [ite_eq_right hA, ite_eq_right hA', add_zero]
  have hconst := orbit_const_zmod2 (kmapCM s h).rot (fun D => g D.1) (sliceRotW h γ A)
    (fun D => coloring_rot h hP1 hP2 D) D1 m' (by
      intro j hj
      have hvt := vt_rot_pow h D1 j
      unfold sliceRotW
      rw [hswz _ hvt, zero_add]
      have e : (kmapCM s h).rot (((kmapCM s h).rot ^ j) D1) = ((kmapCM s h).rot ^ (j + 1)) D1 := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [e]
      by_cases hγ : (((kmapCM s h).rot ^ (j + 1)) D1).1 / 2 ∈ γ
      · exfalso
        rcases honly _ (vt_rot_pow h D1 (j + 1)) hγ with h1 | h1
        · apply hmin (Nat.find hex - (j + 1)) (by omega)
          have : ((kmapCM s h).rot ^ (Nat.find hex)) D1 =
              ((kmapCM s h).rot ^ (Nat.find hex - (j + 1))) (((kmapCM s h).rot ^ (j + 1)) D1) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
          rw [h1] at this
          rw [← this, hm]
        · exact hmin (j + 1) (by omega) h1
      · simp [hγ])
  have hfin := coloring_rot h hP1 hP2 (((kmapCM s h).rot ^ m') D1)
  have e : (kmapCM s h).rot (((kmapCM s h).rot ^ m') D1) = D2 := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hm', hm]
  have hc : g (((kmapCM s h).rot ^ m') D1).1 = g D1.1 := hconst
  rw [e, hc] at hfin
  rw [hfin]
  congr 1
  unfold sliceRotW
  rw [hswz _ (vt_rot_pow h D1 m'), zero_add, e]
  simp [h2]

end Rot

/-! ### Parity of walks -/

theorem walk_deg {s : KState} {a b : ℕ} {L : List ℕ} (hw : Walk s a L b) (v : ℕ) :
    (L.map fun d => ((if s.vt d = v then 1 else 0) + (if s.en d = v then 1 else 0) : ZMod 2)).sum =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  induction hw with
  | nil a => simp [zmod2_add_self]
  | @cons a b d l hv _ ih =>
    rw [List.map_cons, List.sum_cons, ih, hv]
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination (if s.en d = v then (1 : ZMod 2) else 0) * h2

theorem sum_range_mem_list (L : List ℕ) (hnd : L.Nodup) (n : ℕ) (hlt : ∀ d ∈ L, d < n) (F : ℕ → ZMod 2) :
    ∑ d ∈ Finset.range n, (if d ∈ L then F d else 0) = (L.map F).sum := by
  have e : ∀ d ∈ Finset.range n, (if d ∈ L then F d else 0) = if d ∈ L.toFinset then F d else 0 := by
    intro d _; simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, ← List.sum_toFinset F hnd]
  congr 1
  ext d
  simp only [Finset.mem_inter, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun hh => hh.2, fun hh => ⟨hlt d hh, hh⟩⟩

theorem sum_range_xor (N : ℕ) (F : ℕ → ZMod 2) :
    ∑ d ∈ Finset.range (2 * N), F (d ^^^ 1) = ∑ d ∈ Finset.range (2 * N), F d := by
  rw [sum_range_pairs, sum_range_pairs]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [xor1_even, xor1_odd, add_comm]

/-- The chain of a walk of darts has even degree except at its two ends. -/
theorem walk_parity {s : KState} {a b : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hlt : ∀ d ∈ L, d < 2 * s.E.length) (hw : Walk s a L b) (v : ℕ) :
    (∑ d ∈ Finset.range (2 * s.E.length), if s.vt d = v then
      ((if d ∈ L then 1 else 0) + (if d ^^^ 1 ∈ L then 1 else 0) : ZMod 2) else 0) =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  have e1 : ∀ d ∈ Finset.range (2 * s.E.length), (if s.vt d = v then
      ((if d ∈ L then 1 else 0) + (if d ^^^ 1 ∈ L then 1 else 0) : ZMod 2) else 0) =
      (if d ∈ L then (if s.vt d = v then (1 : ZMod 2) else 0) else 0) +
        (fun d => if d ∈ L then (if s.en d = v then (1 : ZMod 2) else 0) else 0) (d ^^^ 1) := by
    intro d _
    have : s.en (d ^^^ 1) = s.vt d := by
      have := vt_xor1 s (d ^^^ 1); rw [xor1_xor1] at this; exact this.symm
    simp only [this]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib,
    sum_range_xor s.E.length (fun d => if d ∈ L then (if s.en d = v then (1 : ZMod 2) else 0) else 0),
    sum_range_mem_list L hnd _ hlt, sum_range_mem_list L hnd _ hlt, ← walk_deg hw v, ← List.sum_map_add]

/-! ### Arcs of the outer cycle -/

theorem outerCycle_nodup {s : KState} (h : Good s) : s.outerCycle.Nodup :=
  (List.nodup_flatten.mp (h.perm.nodup_iff.mpr List.nodup_range)).1 _ (outerCycle_mem_cycles s)

/-- In a nodup list, the cyclic successor of an entry followed by `w` is `w`. -/
theorem nxt_of_split {X Y : List ℕ} {u w : ℕ} (hnd : (X ++ u :: w :: Y).Nodup) :
    CycPart.nxt (X ++ u :: w :: Y) u = w := by
  have hi : X.length < (X ++ u :: w :: Y).length := by simp
  have e : (X ++ u :: w :: Y)[X.length] = u := by simp
  have := CycPart.nxt_getElem hnd hi
  rw [e] at this
  rw [this]
  have hm : (X.length + 1) % (X ++ u :: w :: Y).length = X.length + 1 :=
    Nat.mod_eq_of_lt (by simp)
  have key : ∀ k (hk : k < (X ++ u :: w :: Y).length), k = X.length + 1 → (X ++ u :: w :: Y)[k] = w := by
    intro k hk hk'; subst hk'; simp
  exact key _ _ hm

theorem phi_outer_split {s : KState} (h : Good s) {X Y : List ℕ} {u w : ℕ}
    (hO : s.outerCycle = X ++ u :: w :: Y) (D : Fin (2 * s.E.length)) (hD : D.1 = u) :
    (phiOf h D).1 = w := by
  have hmem : D.1 ∈ s.outerCycle := by rw [hD, hO]; simp
  rw [phiOf, CycPart.phiPerm_val h.perm (outerCycle_mem_cycles s) D hmem, hD]
  have hnd := outerCycle_nodup h
  simp only [hO] at hnd ⊢
  exact nxt_of_split hnd

/-- A dart at which membership in an arc `A` of the outer cycle changes along the face permutation starts at
one of the two ends of the arc. -/
theorem outer_infix_switch {s : KState} (h : Good s) {L1 A L2 : List ℕ}
    (hO : s.outerCycle = L1 ++ A ++ L2) {a b : ℕ} (hw : Walk s a A b) (D : Fin (2 * s.E.length))
    (hD : ¬ (D.1 ∈ A ↔ ((phiOf h)⁻¹ D).1 ∈ A)) : s.vt D.1 = a ∨ s.vt D.1 = b := by
  have hphi : phiOf h ((phiOf h)⁻¹ D) = D := by simp
  by_cases hDA : D.1 ∈ A
  · have hx : ((phiOf h)⁻¹ D).1 ∉ A := fun hh => hD ⟨fun _ => hh, fun _ => hDA⟩
    left
    obtain ⟨A1, A2, hA⟩ := List.append_of_mem hDA
    cases A1 with
    | nil =>
      rw [hA] at hw
      exact hw.vt_head
    | cons c A1' =>
      exfalso
      -- the predecessor of `D` in the list is its `phi`-preimage
      obtain ⟨B, u, hB⟩ : ∃ B u, c :: A1' = B ++ [u] :=
        ⟨(c :: A1').dropLast, (c :: A1').getLast (by simp), (List.dropLast_append_getLast _).symm⟩
      have hO' : s.outerCycle = (L1 ++ B) ++ u :: D.1 :: (A2 ++ L2) := by
        rw [hO, hA, hB]; simp
      have hu : u ∈ s.outerCycle := by rw [hO']; simp
      have hult : u < 2 * s.E.length := CycPart.lt_of_cyc h.perm (outerCycle_mem_cycles s) hu
      have h1 := phi_outer_split h hO' ⟨u, hult⟩ rfl
      have h2 : phiOf h ⟨u, hult⟩ = D := Fin.ext h1
      have h3 : (phiOf h)⁻¹ D = ⟨u, hult⟩ := by rw [← h2]; simp
      apply hx
      rw [h3, hA, hB]; simp
  · have hx : ((phiOf h)⁻¹ D).1 ∈ A := by
      by_contra hh; exact hD ⟨fun h1 => absurd h1 hDA, fun h1 => absurd h1 hh⟩
    right
    obtain ⟨A1, A2, hA⟩ := List.append_of_mem hx
    cases A2 with
    | nil =>
      have hne : A ≠ [] := by rw [hA]; simp
      have hl := hw.end_last hne
      have hlast : A.getLast hne = ((phiOf h)⁻¹ D).1 := by simp [hA]
      rw [hlast] at hl
      have := Good.vt_phi h ((phiOf h)⁻¹ D)
      rw [hphi] at this
      rw [this, hl]
    | cons w A2' =>
      exfalso
      have hO' : s.outerCycle = (L1 ++ A1) ++ ((phiOf h)⁻¹ D).1 :: w :: (A2' ++ L2) := by
        rw [hO, hA]; simp
      have h1 := phi_outer_split h hO' ((phiOf h)⁻¹ D) rfl
      rw [hphi] at h1
      apply hDA
      rw [h1, hA]; simp

/-- Two outer darts starting at different vertices cut an arc out of the outer cycle. -/
theorem outer_arc {s : KState} (h : Good s) {dx dy : ℕ} (hx : dx ∈ s.outerCycle) (hy : dy ∈ s.outerCycle)
    (hne : s.vt dx ≠ s.vt dy) :
    ∃ (L1 A L2 : List ℕ) (a b : ℕ), s.outerCycle = L1 ++ A ++ L2 ∧ Walk s a A b ∧
      ((a = s.vt dx ∧ b = s.vt dy) ∨ (a = s.vt dy ∧ b = s.vt dx)) := by
  obtain ⟨c, hc⟩ := h.closed _ (outerCycle_mem_cycles s)
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hx
  have hdd : dy ≠ dx := fun hh => hne (by rw [hh])
  rw [hXY] at hy hc
  rcases List.mem_append.mp hy with hyX | hyY
  · obtain ⟨X1, X2, hX⟩ := List.append_of_mem hyX
    refine ⟨X1, dy :: X2, dx :: Y, s.vt dy, s.vt dx, by rw [hXY, hX], ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [hX] at hc
    obtain ⟨c1, hc1, hc2⟩ := Walk.append_iff.mp hc
    obtain ⟨c0, -, hc3⟩ := Walk.append_iff.mp hc1
    have e0 := hc3.vt_head
    have e1 := hc2.vt_head
    subst e0; subst e1
    exact hc3
  · rcases List.mem_cons.mp hyY with hh | hyY'
    · exact absurd hh hdd
    obtain ⟨Y1, Y2, hY⟩ := List.append_of_mem hyY'
    refine ⟨X, dx :: Y1, dy :: Y2, s.vt dx, s.vt dy, by rw [hXY, hY]; simp, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [hY] at hc
    have hc' : Walk s c (X ++ ((dx :: Y1) ++ (dy :: Y2))) c := by simpa using hc
    obtain ⟨c1, -, hc2⟩ := Walk.append_iff.mp hc'
    obtain ⟨c0, hc3, hc4⟩ := Walk.append_iff.mp hc2
    have e0 := hc3.vt_head
    have e1 := hc4.vt_head
    subst e0; subst e1
    exact hc3

/-! ### The colouring of a simple path between two outer vertices -/

/-- The forward darts of a path of edges form a walk. -/
theorem fw_path_walk {s : KState} (q v : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, (s.edge (q i)).tail = v i ∧ (s.edge (q i)).head = v (i + 1)) :
    Walk s (v 0) ((List.range n).map fun i => 2 * q i) (v n) := by
  induction n with
  | zero => exact Walk.nil _
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    refine Walk.append (ih fun i hi => hq i (by omega)) ?_
    refine Walk.cons (by rw [vt_fwd]; exact (hq n (by omega)).1) ?_
    rw [en_fwd, (hq n (by omega)).2]
    exact Walk.nil _

theorem pathCst_eq (q : ℕ → ℕ) (n : ℕ) (d : ℕ) :
    ((if d / 2 ∈ (Finset.range n).image q then 1 else 0 : ZMod 2)) =
      (if d ∈ (List.range n).map (fun i => 2 * q i) then 1 else 0) +
        (if d ^^^ 1 ∈ (List.range n).map (fun i => 2 * q i) then 1 else 0) := by
  have hmem : ∀ x : ℕ, x ∈ (List.range n).map (fun i => 2 * q i) ↔ ∃ i < n, 2 * q i = x := by
    intro x; simp
  have hγ : ∀ k : ℕ, k ∈ (Finset.range n).image q ↔ ∃ i < n, q i = k := by
    intro k; simp
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [xor1_even, show 2 * k / 2 = k by omega]
    have h1 : (2 * k + 1) ∉ (List.range n).map (fun i => 2 * q i) := by
      rw [hmem]; rintro ⟨i, -, hi⟩; omega
    have h2 : 2 * k ∈ (List.range n).map (fun i => 2 * q i) ↔ k ∈ (Finset.range n).image q := by
      rw [hmem, hγ]
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, by omega⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, by omega⟩⟩
    by_cases hk : k ∈ (Finset.range n).image q
    · simp [hk, h1, h2.mpr hk]
    · have hne : 2 * k ∉ (List.range n).map (fun i => 2 * q i) := fun hh => hk (h2.mp hh)
      rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right hne, add_zero]
  · rw [xor1_odd, show (2 * k + 1) / 2 = k by omega]
    have h1 : (2 * k + 1) ∉ (List.range n).map (fun i => 2 * q i) := by
      rw [hmem]; rintro ⟨i, -, hi⟩; omega
    have h2 : 2 * k ∈ (List.range n).map (fun i => 2 * q i) ↔ k ∈ (Finset.range n).image q := by
      rw [hmem, hγ]
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, by omega⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, by omega⟩⟩
    by_cases hk : k ∈ (Finset.range n).image q
    · simp [hk, h1, h2.mpr hk]
    · have hne : 2 * k ∉ (List.range n).map (fun i => 2 * q i) := fun hh => hk (h2.mp hh)
      rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right hne, add_zero]

open Classical in
/-- **The colouring of a simple path of a stage between two vertices of the outer cycle, with its arc.**  There
are an arc `A` of the outer cycle joining the two ends of the path and a function `g` on darts that changes
across an edge exactly when the edge is on the path, is constant along every face cycle up to the indicator of
`A` (so it is constant on the darts of every recorded face, and takes two values on the outer cycle, switching
at the ends of the arc), and takes the same value on the left darts of all the edges of the path. -/
theorem stage_path_coloring_arc {s : KState} (h : Good s) (q v : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, q i < s.E.length ∧ (s.edge (q i)).tail = v i ∧ (s.edge (q i)).head = v (i + 1))
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hx : ∃ d ∈ s.outerCycle, s.vt d = v 0) (hy : ∃ d ∈ s.outerCycle, s.vt d = v n) (hn : 0 < n) :
    ∃ (L1 A L2 : List ℕ) (a b : ℕ) (g : ℕ → ZMod 2), s.outerCycle = L1 ++ A ++ L2 ∧ Walk s a A b ∧
      ((a = v 0 ∧ b = v n) ∨ (a = v n ∧ b = v 0)) ∧
      (∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ (Finset.range n).image q then 1 else 0) ∧
      (∀ D D' : Fin (2 * s.E.length), (phiOf h).SameCycle D D' →
        g D.1 + (if D.1 ∈ A then 1 else 0) = g D'.1 + (if D'.1 ∈ A then 1 else 0)) ∧
      (∀ D D' : Fin (2 * s.E.length), D.1 ∉ s.outerCycle → (phiOf h).SameCycle D D' → g D.1 = g D'.1) ∧
      (∀ i, i + 1 < n → g (2 * q (i + 1)) = g (2 * q i)) := by
  obtain ⟨dx, hdx, hvx⟩ := hx
  obtain ⟨dy, hdy, hvy⟩ := hy
  have hxy : s.vt dx ≠ s.vt dy := by
    rw [hvx, hvy]; intro hh; have := hinj 0 (by omega) n le_rfl hh; omega
  obtain ⟨L1, A, L2, a, b, hO, hwA, hab⟩ := outer_arc h hdx hdy hxy
  rw [hvx, hvy] at hab
  set P := (List.range n).map (fun i => 2 * q i) with hP
  have hwP := fw_path_walk (s := s) q v n (fun i hi => (hq i hi).2)
  have hqinj : ∀ i < n, ∀ j < n, q i = q j → i = j := by
    intro i hi j hj hij
    refine hinj i (by omega) j (by omega) ?_
    rw [← (hq i hi).2.1, ← (hq j hj).2.1, hij]
  have hPnd : P.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    exact hqinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) (by omega)
  have hPlt : ∀ d ∈ P, d < 2 * s.E.length := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have := (hq i (List.mem_range.mp hi)).1; omega
  have hAsub : ∀ d ∈ A, d ∈ s.outerCycle := by
    intro d hd; rw [hO]; simp [hd]
  have hAnd : A.Nodup := by
    have := outerCycle_nodup h
    rw [hO] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  have hAlt : ∀ d ∈ A, d < 2 * s.E.length := fun d hd =>
    CycPart.lt_of_cyc h.perm (outerCycle_mem_cycles s) (hAsub d hd)
  have hvb : ∀ v0 : ℕ, (∑ d ∈ Finset.range (2 * s.E.length),
      if s.vt d = v0 then sliceCst ((Finset.range n).image q) A d else 0) = 0 := by
    intro v0
    have e : ∀ d ∈ Finset.range (2 * s.E.length),
        (if s.vt d = v0 then sliceCst ((Finset.range n).image q) A d else 0) =
        (if s.vt d = v0 then ((if d ∈ P then 1 else 0) + (if d ^^^ 1 ∈ P then 1 else 0) : ZMod 2) else 0) +
        (if s.vt d = v0 then ((if d ∈ A then 1 else 0) + (if d ^^^ 1 ∈ A then 1 else 0) : ZMod 2) else 0) := by
      intro d _
      unfold sliceCst
      rw [pathCst_eq q n d]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, walk_parity hPnd hPlt hwP v0,
      walk_parity hAnd hAlt hwA v0]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linear_combination ((if v 0 = v0 then (1 : ZMod 2) else 0) + (if v n = v0 then 1 else 0)) * h2
    · linear_combination ((if v 0 = v0 then (1 : ZMod 2) else 0) + (if v n = v0 then 1 else 0)) * h2
  obtain ⟨g, hP1, hP2⟩ := stage_coloring h ((Finset.range n).image q) A hvb
  refine ⟨L1, A, L2, a, b, g, hO, hwA, hab, hP1, hP2, fun D D' hD hDD => ?_, fun i hi => ?_⟩
  · have hD' : D'.1 ∉ s.outerCycle := fun hh =>
      hD (CycPart.mem_of_sameCycle h.perm (outerCycle_mem_cycles s) hh hDD.symm)
    have := hP2 D D' hDD
    rw [ite_eq_right (fun hh => hD (hAsub _ hh)), ite_eq_right (fun hh => hD' (hAsub _ hh)), add_zero,
      add_zero] at this
    exact this
  · have hi1 := hq (i + 1) hi
    have hi0 := hq i (by omega)
    have hl1 : 2 * q (i + 1) < 2 * s.E.length := by omega
    have hl2 : 2 * q i + 1 < 2 * s.E.length := by omega
    have hγ : q i ∈ (Finset.range n).image q :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    have hvert := coloring_vertex h hP1 hP2 (D1 := ⟨2 * q (i + 1), hl1⟩) (D2 := ⟨2 * q i + 1, hl2⟩)
      (by intro hh; have := congrArg Fin.val hh; simp at this; omega)
      (by change s.vt (2 * q (i + 1)) = s.vt (2 * q i + 1); rw [vt_fwd, vt_bwd, hi1.2.1, hi0.2.2])
      (by change (2 * q i + 1) / 2 ∈ _; rw [show (2 * q i + 1) / 2 = q i by omega]; exact hγ)
      (by
        intro D hD hDγ
        have hD' : s.vt D.1 = v (i + 1) := by rw [hD]; change s.vt (2 * q (i + 1)) = _; rw [vt_fwd, hi1.2.1]
        obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hDγ
        have hj' := Finset.mem_range.mp hj
        rcases Nat.even_or_odd' D.1 with ⟨k, hk | hk⟩
        · left
          have hkq : k = q j := by omega
          rw [hk, vt_fwd, hkq, (hq j hj').2.1] at hD'
          have := hinj j (by omega) (i + 1) (by omega) hD'
          apply Fin.ext; change D.1 = 2 * q (i + 1); rw [hk, hkq, this]
        · right
          have hkq : k = q j := by omega
          rw [hk, vt_bwd, hkq, (hq j hj').2.2] at hD'
          have := hinj (j + 1) (by omega) (i + 1) (by omega) hD'
          have hji : j = i := by omega
          apply Fin.ext; change D.1 = 2 * q i + 1; rw [hk, hkq, hji])
      (by
        intro D hD
        by_contra hsw
        have hD' : s.vt D.1 = v (i + 1) := by rw [hD]; change s.vt (2 * q (i + 1)) = _; rw [vt_fwd, hi1.2.1]
        have := outer_infix_switch h hO hwA D hsw
        rw [hD'] at this
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases this with h1 | h1
          · have := hinj (i + 1) (by omega) 0 (by omega) h1; omega
          · have := hinj (i + 1) (by omega) n le_rfl h1; omega
        · rcases this with h1 | h1
          · have := hinj (i + 1) (by omega) n le_rfl h1; omega
          · have := hinj (i + 1) (by omega) 0 (by omega) h1; omega)
    have h1 := hP1 (2 * q i) (by omega)
    rw [xor1_even, show 2 * q i / 2 = q i by omega, ite_eq_left hγ] at h1
    have hv' : g (2 * q i + 1) = g (2 * q (i + 1)) + 1 := hvert
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h1 - hv' - (g (2 * q i)) * h2

/-- **The colouring of a simple path of a stage between two vertices of the outer cycle.**  The form without
the arc: `g` changes across an edge exactly when the edge is on the path, is constant on the darts of every
recorded face, and takes the same value on the left darts of all the edges of the path. -/
theorem stage_path_coloring {s : KState} (h : Good s) (q v : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, q i < s.E.length ∧ (s.edge (q i)).tail = v i ∧ (s.edge (q i)).head = v (i + 1))
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hx : ∃ d ∈ s.outerCycle, s.vt d = v 0) (hy : ∃ d ∈ s.outerCycle, s.vt d = v n) (hn : 0 < n) :
    ∃ g : ℕ → ZMod 2,
      (∀ d < 2 * s.E.length, g d + g (d ^^^ 1) = if d / 2 ∈ (Finset.range n).image q then 1 else 0) ∧
      (∀ D D' : Fin (2 * s.E.length), D.1 ∉ s.outerCycle → (phiOf h).SameCycle D D' → g D.1 = g D'.1) ∧
      (∀ i, i + 1 < n → g (2 * q (i + 1)) = g (2 * q i)) := by
  obtain ⟨-, -, -, -, -, g, -, -, -, h1, -, h2, h3⟩ := stage_path_coloring_arc h q v n hq hinj hx hy hn
  exact ⟨g, h1, h2, h3⟩

end BipolarBusemann.Internal.Section4

end
