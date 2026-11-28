module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BetaRing
public import DirectedDistances.PlanarMap.PlanarFaceCycleSpace
public import BipolarBusemann.Internal.KMSW.KMapPlanar
public import BipolarBusemann.Internal.KMSW.QBridge

/-!
# Finite cycles of `M_{-∞,∞}` bound face sets (packet B2b, Jordan fact, part 1)

`plane_cut_exists`: let `c` be a finite set of edges of the whole-plane map with even incidence at every
vertex (`EvenAt`).  Then, for every finite set `E` of edges, there is a function `G` on faces with
`G (left face of e) + G (right face of e) = [e ∈ c]` (mod 2) for all `e ∈ E`.

The proof reads everything in one large stage `m_{a, a+k}` in which all endpoints of the edges of `c ∪ E`
are interior vertices: there the faces on both sides of such an edge are the plane faces
(`faceSide_of_stage`), the stage map `kmapCM` is planar, and `planar_cycle_eq_faceBoundary` (DLQG1,
Apache-2.0) writes the mod-two cycle `c` as the boundary of a set of faces.
-/

@[expose] public section

open DirectedDistances.PlanarMap (CombinatorialMap planar_cycle_eq_faceBoundary edgeClass vertexClass
  faceClass faceBoundary vertexBoundary faceBoundary_apply EdgeSpace FaceSpace)

namespace BipolarBusemann

open KState Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

open Classical in
/-- A finite set of edges has even incidence at every vertex of the whole-plane map. -/
noncomputable def EvenAt (ξ : ℤ → Step) (c : Finset ℤ) : Prop :=
  ∀ x : Vtx ξ, (∑ e ∈ c, ((if Quot.mk (Glue ξ) (e, false) = x then (1 : ZMod 2) else 0) +
      (if Quot.mk (Glue ξ) (e, true) = x then 1 else 0))) = 0

/-- Two darts of a stage with the same plane face time lie on the same face of the stage map. -/
theorem faceClass_eq_of_faceT (ξ : ℤ → Step) (a : ℤ) (k : ℕ)
    {D D' : Fin (2 * (stage ξ a k).E.length)} {j : ℤ}
    (h : faceT ξ a k D.1 = some j) (h' : faceT ξ a k D'.1 = some j) :
    faceClass (kmapCM (stage ξ a k) (good_stage ξ a k)) D =
      faceClass (kmapCM (stage ξ a k) (good_stage ξ a k)) D' := by
  have hs := good_stage ξ a k
  have hsh := facesShape_stageN (shiftSeq ξ a) k
  have ex : ∀ {d : ℕ} {j : ℤ}, faceT ξ a k d = some j →
      ∃ (f i : ℕ), faceIdOfDart (stage ξ a k) d = some f ∧ edgeTime (shiftSeq ξ a) k f = some i ∧
        a + (i : ℤ) = j := by
    intro d j hd
    unfold faceT at hd
    obtain ⟨f, hf, hd2⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨z, hz, hzj⟩ := Option.map_eq_some_iff.mp hd2
    cases hE : edgeTime (shiftSeq ξ a) k f with
    | none => simp [hE] at hz
    | some i =>
      simp [hE] at hz
      exact ⟨f, i, hf, hE, by rw [hz]; exact hzj⟩
  obtain ⟨f, i, hf, hi, hij⟩ := ex h
  obtain ⟨f', i', hf', hi', hij'⟩ := ex h'
  have hii : i = i' := by omega
  subst hii
  have hff : f = f' := by
    rw [← (edgeTime_some _ hi).2, ← (edgeTime_some _ hi').2]
  subst hff
  obtain ⟨rl, hrl, hc, hh⟩ := faceIdOfDart_spec hf
  obtain ⟨rl', hrl', hc', hh'⟩ := faceIdOfDart_spec hf'
  obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
  obtain ⟨lam', T', h1', -⟩ := hsh rl' hrl'
  rw [h1] at hh
  rw [h1'] at hh'
  simp only [List.head?_cons, Option.some.injEq] at hh hh'
  have hl : lam = lam' := hh.trans hh'.symm
  subst hl
  have hm1 : 2 * lam + 1 ∈ faceCycle rl := List.mem_of_getLast? (faceCycle_getLast? h1)
  have hm2 : 2 * lam + 1 ∈ faceCycle rl' := List.mem_of_getLast? (faceCycle_getLast? h1')
  have heq := faceCycle_eq_of_mem hs hrl hrl' hm1 hm2
  rw [← heq] at hc'
  have hsc := CycPart.sameCycle_of_mem hs.perm (faceCycle_mem_cycles hrl) (x := D) (y := D') hc hc'
  apply Quotient.sound
  show (kmapCM (stage ξ a k) hs).faceSucc.SameCycle D D'
  rw [kmapCM_faceSucc]
  exact hsc

/-- Sum over `range (2 N)` as a sum over pairs. -/
theorem sum_range_pairs {M : Type*} [AddCommMonoid M] (F : ℕ → M) (N : ℕ) :
    ∑ d ∈ Finset.range (2 * N), F d = ∑ m ∈ Finset.range N, (F (2 * m) + F (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    rw [add_assoc]

open Classical in
/-- The mod-two cycle `c` of the plane, read in the stage `m_{a,a+k}`, has zero vertex boundary. -/
theorem stage_cycle_boundary (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (c : Finset ℤ)
    (hca : ∀ e ∈ c, a ≤ e ∧ (e - a).toNat ≤ k)
    (hint : ∀ e ∈ c, ∀ σ : Bool, IntV (stage ξ a k) (endId (shiftSeq ξ a) (e - a).toNat σ))
    (hc : EvenAt ξ c)
    (cst : ℕ → ZMod 2)
    (hcst : ∀ d, cst d = ∑ e ∈ c, if d / 2 = lamId (shiftSeq ξ a) (e - a).toNat then 1 else 0)
    (cstage : EdgeSpace (kmapCM (stage ξ a k) (good_stage ξ a k)))
    (hcs : ∀ D : Fin (2 * (stage ξ a k).E.length),
      cstage (edgeClass (kmapCM (stage ξ a k) (good_stage ξ a k)) D) = cst D.1) :
    vertexBoundary (kmapCM (stage ξ a k) (good_stage ξ a k)) cstage = 0 := by
  have hs := good_stage ξ a k
  set N := (stage ξ a k).E.length with hN
  set lam : ℤ → ℕ := fun e => lamId (shiftSeq ξ a) (e - a).toNat with hlam
  funext v
  refine Quotient.inductionOn v (fun D0 => ?_)
  set vid := (stage ξ a k).vt D0.1 with hvid
  have hterm : ∀ D : Fin (2 * N),
      (if vertexClass (kmapCM (stage ξ a k) hs) D = Quotient.mk _ D0 then
        cstage (edgeClass (kmapCM (stage ξ a k) hs) D) else 0) =
      (fun d : ℕ => if (stage ξ a k).vt d = vid then cst d else 0) D.1 := by
    intro D
    have h1 : vertexClass (kmapCM (stage ξ a k) hs) D = Quotient.mk _ D0 ↔
        (kmapCM (stage ξ a k) hs).rot.SameCycle D D0 := Quotient.eq
    have h2 := (Good.vt_eq_iff hs (x := D) (y := D0))
    rw [hcs D]; beta_reduce
    by_cases hD : (stage ξ a k).vt D.1 = vid
    · rw [if_pos (h1.mpr (h2.mp hD)), if_pos hD]
    · rw [if_neg (fun h => hD (h2.mpr (h1.mp h))), if_neg hD]
  show ∑ D : Fin (2 * N), (if vertexClass (kmapCM (stage ξ a k) hs) D = Quotient.mk _ D0 then
        cstage (edgeClass (kmapCM (stage ξ a k) hs) D) else 0) = 0
  rw [Finset.sum_congr rfl (fun D _ => hterm D),
    Fin.sum_univ_eq_sum_range (fun d : ℕ => if (stage ξ a k).vt d = vid then cst d else 0) (2 * N),
    sum_range_pairs]
  have hlt : ∀ e ∈ c, lam e < N := fun e he => lamId_lt_ext _ (hca e he).2
  have step : ∀ m ∈ Finset.range N,
      ((if (stage ξ a k).vt (2 * m) = vid then cst (2 * m) else 0) +
        (if (stage ξ a k).vt (2 * m + 1) = vid then cst (2 * m + 1) else 0)) =
      ∑ e ∈ c, if m = lam e then
        ((if (stage ξ a k).vt (2 * m) = vid then (1 : ZMod 2) else 0) +
          (if (stage ξ a k).vt (2 * m + 1) = vid then 1 else 0)) else 0 := by
    intro m _
    have e1 : cst (2 * m) = ∑ e ∈ c, if m = lam e then 1 else 0 := by
      rw [hcst]; simp only [hlam]; congr 1; ext e; rw [show 2 * m / 2 = m by omega]
    have e2 : cst (2 * m + 1) = ∑ e ∈ c, if m = lam e then 1 else 0 := by
      rw [hcst]; simp only [hlam]; congr 1; ext e; rw [show (2 * m + 1) / 2 = m by omega]
    rw [e1, e2]
    by_cases h1 : (stage ξ a k).vt (2 * m) = vid <;>
      by_cases h2 : (stage ξ a k).vt (2 * m + 1) = vid
    · simp only [h1, h2, if_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp
    all_goals simp [h1, h2]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  have step2 : ∀ e ∈ c, (∑ m ∈ Finset.range N, if m = lam e then
        ((if (stage ξ a k).vt (2 * m) = vid then (1 : ZMod 2) else 0) +
          (if (stage ξ a k).vt (2 * m + 1) = vid then 1 else 0)) else 0) =
      ((if (stage ξ a k).vt (2 * lam e) = vid then (1 : ZMod 2) else 0) +
        (if (stage ξ a k).vt (2 * lam e + 1) = vid then 1 else 0)) := by
    intro e he
    rw [Finset.sum_ite_eq' (Finset.range N) (lam e)]
    rw [if_pos (Finset.mem_range.mpr (hlt e he))]
  rw [Finset.sum_congr rfl step2]
  have hvt : ∀ e ∈ c, ∀ b : Bool, (stage ξ a k).vt (2 * lam e + if b then 1 else 0) =
      endId (shiftSeq ξ a) (e - a).toNat b := fun e he b => vt_sideDart _ (hca e he).2 b
  by_cases hex : ∃ e0 ∈ c, ∃ b0 : Bool, (stage ξ a k).vt (2 * lam e0 + if b0 then 1 else 0) = vid
  · obtain ⟨e0, he0, b0, hb0⟩ := hex
    have hiff : ∀ e ∈ c, ∀ b : Bool, (stage ξ a k).vt (2 * lam e + if b then 1 else 0) = vid ↔
        Quot.mk (Glue ξ) (e, b) = Quot.mk (Glue ξ) (e0, b0) := by
      intro e he b
      rw [← hb0, hvt e0 he0 b0, hvt e he b]
      constructor
      · intro h
        exact Quot.sound ⟨a, by simp only [le_min_iff]; exact ⟨(hca e he).1, (hca e0 he0).1⟩, h⟩
      · intro h
        obtain ⟨i, hik, hei, hvt'⟩ := plane_dart_stage (hca e0 he0).1 (hca e0 he0).2
          (hint e0 he0 b0) h
        have hi : i = (e - a).toNat := by omega
        subst hi
        exact (hvt e he b).symm.trans hvt'
    refine Eq.trans (Finset.sum_congr rfl (fun e he => ?_)) (hc (Quot.mk (Glue ξ) (e0, b0)))
    have h1 := hiff e he false
    have h2 := hiff e he true
    simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h1 h2
    simp only [h1, h2]
  · push Not at hex
    refine Finset.sum_eq_zero (fun e he => ?_)
    have h1 := hex e he false
    have h2 := hex e he true
    simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h1 h2
    simp [h1, h2]

open Classical in
/-- Stage version of `plane_cut_exists`: all endpoints of the edges of `c ∪ E` are interior in the stage. -/
theorem stage_cut_exists (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (c E : Finset ℤ)
    (hca : ∀ e ∈ c ∪ E, a ≤ e ∧ (e - a).toNat ≤ k)
    (hint : ∀ e ∈ c ∪ E, ∀ σ : Bool,
      IntV (stage ξ a k) (endId (shiftSeq ξ a) (e - a).toNat σ))
    (hc : EvenAt ξ c) :
    ∃ G : ℤ → ZMod 2, ∀ e ∈ E, ∀ f g : ℤ, faceLeftOf ξ e = some f → faceRightOf ξ e = some g →
      G f + G g = if e ∈ c then 1 else 0 := by
  have hs := good_stage ξ a k
  set N := (stage ξ a k).E.length with hN
  set M := kmapCM (stage ξ a k) hs with hM
  let cst : ℕ → ZMod 2 := fun d =>
    ∑ e ∈ c, if d / 2 = lamId (shiftSeq ξ a) (e - a).toNat then 1 else 0
  let cstage : EdgeSpace M := Quotient.lift (fun D : Fin (2 * N) => cst D.1) (by
    intro D D' h
    rcases (CombinatorialMap.edgeInv_sameCycle_iff M D D').mp h with h1 | h1
    · rw [h1]
    · have : D'.1 = D.1 ^^^ 1 := by rw [h1]; rfl
      simp only [cst, this, xor1_div])
  have hcs : ∀ D : Fin (2 * N), cstage (edgeClass M D) = cst D.1 := fun D => rfl
  have hvb := stage_cycle_boundary ξ a k c (fun e he => hca e (Finset.mem_union_left _ he))
    (fun e he => hint e (Finset.mem_union_left _ he)) hc cst (fun d => rfl) cstage hcs
  obtain ⟨S, hS⟩ := planar_cycle_eq_faceBoundary M (kmap_isPlanar hs) cstage hvb
  let G : ℤ → ZMod 2 := fun j =>
    if h : ∃ D : Fin (2 * N), faceT ξ a k D.1 = some j then S (faceClass M h.choose) else 0
  have hG : ∀ (j : ℤ) (D : Fin (2 * N)), faceT ξ a k D.1 = some j → G j = S (faceClass M D) := by
    intro j D hD
    have h : ∃ D : Fin (2 * N), faceT ξ a k D.1 = some j := ⟨D, hD⟩
    simp only [G, dif_pos h]
    rw [faceClass_eq_of_faceT ξ a k h.choose_spec hD]
  refine ⟨G, fun e he f g hf hg => ?_⟩
  have heall : e ∈ c ∪ E := Finset.mem_union_right _ he
  obtain ⟨hae, hek⟩ := hca e heall
  set i := (e - a).toNat with hi
  have hlt : lamId (shiftSeq ξ a) i < N := lamId_lt_ext _ hek
  have hea : a + (i : ℤ) = e := by omega
  have hno : ∀ b : Bool, (2 * lamId (shiftSeq ξ a) i + if b then 1 else 0) ∉
      (stage ξ a k).outerCycle := fun b =>
    IntV.not_outer (hint e heall b) (vt_sideDart _ hek b)
  have hf' := faceSide_of_stage ξ a k i false hlt (hno false)
  have hg' := faceSide_of_stage ξ a k i true hlt (hno true)
  rw [hea] at hf' hg'
  have hf2 : faceT ξ a k (2 * lamId (shiftSeq ξ a) i) = some f := by
    have := hf'.symm.trans hf
    simpa using this
  have hg2 : faceT ξ a k (2 * lamId (shiftSeq ξ a) i + 1) = some g := by
    have := hg'.symm.trans hg
    simpa using this
  let D0 : Fin (2 * N) := ⟨2 * lamId (shiftSeq ξ a) i, by omega⟩
  let D1 : Fin (2 * N) := ⟨2 * lamId (shiftSeq ξ a) i + 1, by omega⟩
  have hD1 : M.edgeInv D0 = D1 := Fin.ext (by
    show D0.1 ^^^ 1 = _
    simp only [D0, D1, xor1_even])
  rw [hG f D0 hf2, hG g D1 hg2]
  have := faceBoundary_apply M S D0
  rw [hS, hD1] at this
  rw [← this, hcs]
  show (∑ e' ∈ c, if (2 * lamId (shiftSeq ξ a) i) / 2 =
      lamId (shiftSeq ξ a) (e' - a).toNat then (1 : ZMod 2) else 0) = _
  have : ∀ e' ∈ c, ((2 * lamId (shiftSeq ξ a) i) / 2 =
      lamId (shiftSeq ξ a) (e' - a).toNat) ↔ e = e' := by
    intro e' he'
    obtain ⟨hae', -⟩ := hca e' (Finset.mem_union_left _ he')
    rw [show 2 * lamId (shiftSeq ξ a) i / 2 = lamId (shiftSeq ξ a) i by omega]
    constructor
    · intro h
      have := lamId_inj _ h
      omega
    · intro h; rw [← h]
  rw [Finset.sum_congr rfl (fun e' he' => if_congr (this e' he') rfl rfl)]
  simp [Finset.sum_ite_eq]

/-- **Finite cycles of the plane bound face sets.** -/
theorem plane_cut_exists {ξ : ℤ → Step} (hV : VertexExh ξ) {c : Finset ℤ} (hc : EvenAt ξ c)
    (E : Finset ℤ) :
    ∃ G : ℤ → ZMod 2, ∀ e ∈ E, ∀ f g : ℤ, faceLeftOf ξ e = some f → faceRightOf ξ e = some g →
      G f + G g = if e ∈ c then 1 else 0 := by
  classical
  choose K₀ hK₀ using fun (t : ℤ) (σ : Bool) => VertexExh.large hV t σ
  set U := c ∪ E with hU
  set K : ℕ := U.sup (fun e => max (max (K₀ e false) (K₀ e true)) e.natAbs) with hK
  have hKe : ∀ e ∈ U, K₀ e false ≤ K ∧ K₀ e true ≤ K ∧ e.natAbs ≤ K := by
    intro e he
    have := Finset.le_sup (f := fun e => max (max (K₀ e false) (K₀ e true)) e.natAbs) he
    simp only [max_le_iff] at this
    omega
  refine stage_cut_exists ξ (-(K : ℤ)) (2 * K) c E (fun e he => ?_) (fun e he σ => ?_) hc
  · have := (hKe e he).2.2
    omega
  · have h := hK₀ e σ K (by cases σ <;> simp [(hKe e he).1, (hKe e he).2.1])
    simpa [sub_neg_eq_add] using h


end BipolarBusemann

end
