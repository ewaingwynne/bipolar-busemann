/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadRestrictFR
public import BipolarBusemann.Internal.Transport.RuleFace
public import BipolarBusemann.Internal.Infinite.OrbitVtx

/-!
# One KMSW step restricts to the previous map (packet G78b, deliverable 3, part 2)

For a reachable state `s` with `LL = []` and a step `t` of the quadrant (no new lower-left edges), the first
return of the rotation of `s.step t` to the old darts is the rotation of `s`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem leftNb_of_phi {S : KState} (h : Good S) {g d : ℕ} (hg : g < 2 * S.E.length)
    (hphi : S.phi? g = some d) : S.leftNb d = some (g ^^^ 1) := by
  have h1 := phi?_eq h ⟨g, hg⟩
  rw [hphi] at h1
  have hd : (phiOf h ⟨g, hg⟩).1 = d := (Option.some.inj h1).symm
  unfold leftNb
  rw [← hd, phiInv?_eq h (phiOf h ⟨g, hg⟩)]
  simp

theorem phi_of_leftNb {S : KState} (h : Good S) {d y : ℕ} (hd : d < 2 * S.E.length)
    (hl : S.leftNb d = some y) : y ^^^ 1 < 2 * S.E.length ∧ S.phi? (y ^^^ 1) = some d := by
  unfold leftNb at hl
  rw [phiInv?_eq h ⟨d, hd⟩] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  set g := (phiOf h)⁻¹ ⟨d, hd⟩ with hg
  have hy : y ^^^ 1 = g.1 := by rw [← hl, xor1_xor1]
  refine ⟨by rw [hy]; exact g.2, ?_⟩
  rw [hy]
  have := phi?_eq h g
  have e : phiOf h g = ⟨d, hd⟩ := by simp [hg]
  rw [e] at this
  exact this

theorem leftNb_lt {S : KState} (h : Good S) {d y : ℕ} (hd : d < 2 * S.E.length)
    (hl : S.leftNb d = some y) : y < 2 * S.E.length := by
  have := (phi_of_leftNb h hd hl).1
  have h2 := xor1_lt this
  rwa [xor1_xor1] at h2

theorem leftNb_stepEast_cons (s : KState) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') (x : ℕ) :
    s.stepEast.leftNb x = s.leftNb x := by
  unfold leftNb phiInv?
  rw [cycles_stepEast_cons s hUR]

/-- East step with empty upper-right boundary: explicit shape of the old and the new outer cycle. -/
theorem east_nil_shape {s : KState} (hs : Inv s) (hUR : s.UR = []) (hLL : s.LL = [])
    (hlr : s.LR ≠ []) :
    ∃ (X Z : List ℕ) (zl : ℕ), s.UL = X ++ [s.active] ∧ s.LR = Z ++ [zl] ∧
      s.outerCycle = X.map (2 * ·) ++ 2 * s.active :: (2 * zl + 1) :: Z.reverse.map (2 * · + 1) ∧
      s.stepEast.outerCycle = X.map (2 * ·) ++ 2 * s.active :: 2 * s.E.length ::
        (2 * s.E.length + 1) :: (2 * zl + 1) :: Z.reverse.map (2 * · + 1) := by
  obtain ⟨X, hX⟩ := rl_UL_split hs
  obtain ⟨Z, zl, hZ⟩ : ∃ Z zl, s.LR = Z ++ [zl] :=
    ⟨s.LR.dropLast, s.LR.getLast hlr, (List.dropLast_append_getLast hlr).symm⟩
  refine ⟨X, Z, zl, hX, hZ, ?_, ?_⟩
  · simp only [outerCycle, hUR, hLL, hZ, hX]
    simp [List.append_assoc]
  · have := cycles_stepEast_nil s hUR
    simp only [outerCycle, cycles] at this ⊢
    have h1 := (List.cons.inj this).1
    rw [hX, hZ, hLL] at h1
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_nil] at h1 ⊢
    rw [h1]

theorem step_restrict_east_nil {s : KState} (hs : Good s) (hUR : s.UR = []) (hLL : s.LL = []) :
    ∀ x, x < 2 * s.E.length → ∀ z, s.leftNb x = some z →
      z < 2 * s.E.length ∧ s.stepEast.FirstRet (2 * s.E.length) x z := by
  intro x hx z hz
  have hzlt := leftNb_lt hs hx hz
  refine ⟨hzlt, ?_⟩
  obtain ⟨hg0lt, hg0⟩ := phi_of_leftNb hs hx hz
  have hs' : Good s.stepEast := hs.step Step.east
  have hlr : s.LR ≠ [] := hs.inv.lrne
  obtain ⟨X, Z, zl, hX, hZ, hO, hO'⟩ := east_nil_shape hs.inv hUR hLL hlr
  have hzl : s.LR.getLast? = some zl := by rw [hZ]; simp
  obtain ⟨p1, p2, p3⟩ := rl_phi?_east_nil hs.inv hUR hzl
  have hEl : s.stepEast.E.length = s.E.length + 1 := by
    obtain ⟨hE, -⟩ := stepEast_nil_fields s hUR
    rw [hE]; simp
  have hnd := rl_nodup hs.inv
  have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
  have hnodO : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ hOc
  have hold : s.phi? (2 * s.active) = some (2 * zl + 1) := by
    rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]
  by_cases h1 : z ^^^ 1 = 2 * s.active
  · -- exceptional: the active dart
    have hx' : x = 2 * zl + 1 := by
      rw [h1, hold] at hg0; exact (Option.some.inj hg0).symm
    have hzz : z = 2 * s.active + 1 := by
      have := congrArg (· ^^^ 1) h1
      simp only [xor1_xor1] at this
      rw [this, xor1_even]
    have hact : s.active < s.E.length := by
      have := hs.inv.wf.lt s.active (by simp [hs.inv.wf.active_mem]); exact this
    have l1 : s.stepEast.leftNb x = some (2 * s.E.length) := by
      have := leftNb_of_phi hs' (g := 2 * s.E.length + 1) (d := x) (by omega) (by rw [hx']; exact p3)
      rwa [xor1_odd] at this
    have l2 : s.stepEast.leftNb (2 * s.E.length) = some z := by
      have := leftNb_of_phi hs' (g := 2 * s.active) (by omega) p1
      rwa [xor1_even, ← hzz] at this
    refine ⟨2, by omega, ?_, ?_⟩
    · simp [rotIter?, l1, l2]
    · intro j hj hj2 w hw
      have : j = 1 := by omega
      subst this
      simp [rotIter?, l1] at hw
      omega
  · by_cases h2 : s.outerCycle.getLast? = some (z ^^^ 1)
    · -- last dart of the outer cycle: `phi` is unchanged
      apply FirstRet.one
      have hphi : s.stepEast.phi? (z ^^^ 1) = some x := by
        have hnd' := rl_nodup hs'.inv
        have hOc' : s.stepEast.outerCycle ∈ s.stepEast.cycles := by simp [cycles]
        have hRl : ((2 * zl + 1) :: Z.reverse.map (2 * · + 1)) ≠ [] := by simp
        obtain ⟨R', gl, hRs⟩ : ∃ R' gl, ((2 * zl + 1) :: Z.reverse.map (2 * · + 1)) = R' ++ [gl] :=
          ⟨_, _, (List.dropLast_append_getLast hRl).symm⟩
        rw [hRs] at hO hO'
        have hge : z ^^^ 1 = gl := by
          rw [hO] at h2
          have e : (X.map (2 * ·) ++ 2 * s.active :: (R' ++ [gl])) =
              (X.map (2 * ·) ++ 2 * s.active :: R') ++ [gl] := by simp
          rw [e, List.getLast?_concat] at h2
          exact (Option.some.inj h2).symm
        rw [hge] at hg0 ⊢
        have hnd' : s.stepEast.cycles.flatten.Nodup := rl_nodup hs'.inv
        have hOc' : s.stepEast.outerCycle ∈ s.stepEast.cycles := by simp [cycles]
        have hnodO' : s.stepEast.outerCycle.Nodup := (List.nodup_flatten.mp hnd').1 _ hOc'
        have hmem : gl ∈ s.outerCycle := by rw [hO]; simp
        have hmem' : gl ∈ s.stepEast.outerCycle := by rw [hO']; simp
        rw [rl_phi?_of_mem hnd hOc hmem] at hg0
        rw [rl_phi?_of_mem hnd' hOc' hmem']
        rw [← hg0]
        congr 1
        cases X with
        | nil =>
          have h1' : s.outerCycle = (2 * s.active :: R') ++ [gl] := by rw [hO]; simp
          have h2' : s.stepEast.outerCycle = (2 * s.active :: 2 * s.E.length :: (2 * s.E.length + 1) :: R') ++ [gl] := by
            rw [hO']; simp
          rw [CycPart.rl_nxt_last hnodO' h2', CycPart.rl_nxt_last hnodO h1']
        | cons x0 X' =>
          have h1' : s.outerCycle = (2 * x0 :: (X'.map (2 * ·) ++ 2 * s.active :: R')) ++ [gl] := by
            rw [hO]; simp
          have h2' : s.stepEast.outerCycle = (2 * x0 :: (X'.map (2 * ·) ++ 2 * s.active ::
              2 * s.E.length :: (2 * s.E.length + 1) :: R')) ++ [gl] := by
            rw [hO']; simp
          rw [CycPart.rl_nxt_last hnodO' h2', CycPart.rl_nxt_last hnodO h1']
      have := leftNb_of_phi hs' (by omega) hphi
      rwa [xor1_xor1] at this
    · apply FirstRet.one
      have hphi : s.stepEast.phi? (z ^^^ 1) = some x := by
        rw [rl_phi?_stepEast_nil_old hs.inv hUR h1 h2 hg0lt]; exact hg0
      have := leftNb_of_phi hs' (by omega) hphi
      rwa [xor1_xor1] at this

/-- The new `UR` darts of a face step with `fm = 0`, forward. -/
def faceYf (N y : ℕ) : List ℕ := ((List.range y).map (fun i => N + 1 + i)).map (2 * ·)

/-- The new `UR` darts of a face step with `fm = 0`, reverse darts in reversed order. -/
def faceYr (N y : ℕ) : List ℕ := ((List.range y).map (fun i => N + 1 + i)).reverse.map (2 * · + 1)

theorem face_shape {s : KState} (hs : Inv s) (x y : ℕ) (hLL : s.LL = []) (hfm : fm s x = 0) :
    ∃ (P C0 : List ℕ), P = s.UL.take (fj s x) ∧ s.UL.drop (fj s x) = C0 ++ [s.active] ∧
      s.outerCycle = (P.map (2 * ·) ++ C0.map (2 * ·)) ++ 2 * s.active ::
        (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1)) ∧
      (s.stepFace x y).outerCycle = P.map (2 * ·) ++ (2 * s.E.length :: faceYf s.E.length y) ++
        (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1)) ∧
      faceCycle ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
          (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) =
        C0.map (2 * ·) ++ 2 * s.active :: (faceYr s.E.length y ++ [2 * s.E.length + 1]) := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  have hj : fj s x < s.UL.length := faceJ_lt x hk
  have hne : s.UL.drop (fj s x) ≠ [] := by
    intro h; have := List.drop_eq_nil_iff.mp h; omega
  obtain ⟨C0, hC0⟩ : ∃ C0, s.UL.drop (fj s x) = C0 ++ [s.active] := by
    refine ⟨(s.UL.drop (fj s x)).dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [← this]
    have hl := rl_drop_last hs hj
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at hl
    rw [Option.some.inj hl]
    simp [this]
  refine ⟨s.UL.take (fj s x), C0, rfl, hC0, ?_, ?_, ?_⟩
  · rw [outerCycle_split s (fj s x), hC0]
    simp [hLL, outerCycle]
  · rw [rl_stepFace_outer, hfm, hLL]
    simp [faceYf]
  · unfold faceCycle
    rw [hfm, hC0]
    simp [faceYr]

theorem faceYf_last (N y : ℕ) : ∃ Q, (2 * N :: faceYf N y) = Q ++ [2 * (N + y)] := by
  cases y with
  | zero => exact ⟨[], by simp [faceYf]⟩
  | succ y' =>
    refine ⟨2 * N :: faceYf N y', ?_⟩
    simp only [faceYf, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc]
    rw [show N + (y' + 1) = N + 1 + y' by omega]

theorem faceYr_head (N y : ℕ) : ∃ W, (faceYr N y ++ [2 * N + 1]) = (2 * (N + y) + 1) :: W := by
  cases y with
  | zero => exact ⟨[], by simp [faceYr]⟩
  | succ y' =>
    refine ⟨faceYr N y' ++ [2 * N + 1], ?_⟩
    simp only [faceYr, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc]
    congr 2
    omega

theorem step_restrict_face {s : KState} (hs : Good s) (x y : ℕ) (hLL : s.LL = []) (hfm : fm s x = 0) :
    ∀ x0, x0 < 2 * s.E.length → ∀ z, s.leftNb x0 = some z →
      z < 2 * s.E.length ∧ (s.stepFace x y).FirstRet (2 * s.E.length) x0 z := by
  intro x0 hx0 z hz
  have hzlt := leftNb_lt hs hx0 hz
  refine ⟨hzlt, ?_⟩
  obtain ⟨hg0lt, hg0⟩ := phi_of_leftNb hs hx0 hz
  have hs' : Good (s.stepFace x y) := hs.step (Step.face x y)
  obtain ⟨P, C0, hP, hC0, hO, hO', hF⟩ := face_shape hs.inv x y hLL hfm
  have hact : s.active < s.E.length := hs.inv.wf.lt s.active (by simp [hs.inv.wf.active_mem])
  have hlr : s.LR ≠ [] := hs.inv.lrne
  obtain ⟨r0, R1, hR⟩ : ∃ r0 R1, (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1)) = r0 :: R1 := by
    cases h : (s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1)) with
    | nil =>
      have h1 : s.UR = [] ∧ s.LR = [] := by simpa [List.append_eq_nil_iff] using h
      exact absurd h1.2 hlr
    | cons r0 R1 => exact ⟨r0, R1, rfl⟩
  rw [hR] at hO hO'
  have hnd := rl_nodup hs.inv
  have hnd' : (s.stepFace x y).cycles.flatten.Nodup := rl_nodup hs'.inv
  have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
  have hOc' : (s.stepFace x y).outerCycle ∈ (s.stepFace x y).cycles := by simp [cycles]
  have hnodO : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ hOc
  have hnodO' : (s.stepFace x y).outerCycle.Nodup := (List.nodup_flatten.mp hnd').1 _ hOc'
  set N := s.E.length with hN
  have hFc : faceCycle ((List.range (fm s x)).map (fun i => N + i) ++ s.UL.drop (fj s x),
      (N + fm s x) :: (List.range y).map (fun i => N + fm s x + 1 + i)) ∈
      (s.stepFace x y).cycles := by
    rw [cycles, stepFace_faces]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((List.range (fm s x)).map (fun i => N + i) ++
      s.UL.drop (fj s x), (N + fm s x) :: (List.range y).map (fun i => N + fm s x + 1 + i)),
      by simp [hN], rfl⟩)
  have hnodF := (List.nodup_flatten.mp hnd').1 _ hFc
  have hEl : (s.stepFace x y).E.length = N + (y + 1) := by
    rw [face_len, hfm]; omega
  have hold : s.phi? (2 * s.active) = some r0 := by
    rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]
  have L1 : (s.stepFace x y).phi? (2 * (N + y)) = some r0 := by
    obtain ⟨Q, hQ⟩ := faceYf_last N y
    have h2 : (s.stepFace x y).outerCycle = (P.map (2 * ·) ++ Q) ++ 2 * (N + y) :: r0 :: R1 := by
      rw [hO', hQ]; simp
    rw [rl_phi?_of_mem hnd' hOc' (by rw [h2]; simp), CycPart.rl_nxt_pair hnodO' h2]
  have L2 : (s.stepFace x y).phi? (2 * s.active) = some (2 * (N + y) + 1) := by
    obtain ⟨W, hW⟩ := faceYr_head N y
    rw [hW] at hF
    have hm : 2 * s.active ∈ faceCycle ((List.range (fm s x)).map (fun i => N + i) ++
        s.UL.drop (fj s x), (N + fm s x) :: (List.range y).map (fun i => N + fm s x + 1 + i)) := by
      rw [hF]; simp
    rw [rl_phi?_of_mem hnd' hFc hm, CycPart.rl_nxt_pair hnodF hF]
  have hlt1 : ∀ g, g < 2 * (N + y + 1) → g < 2 * (s.stepFace x y).E.length := fun g hg => by
    rw [hEl]; omega
  by_cases hA : z ^^^ 1 = 2 * s.active
  · have hx0r : x0 = r0 := by
      rw [hA, hold] at hg0; exact (Option.some.inj hg0).symm
    have hzz : z = 2 * s.active + 1 := by
      have := congrArg (· ^^^ 1) hA
      simp only [xor1_xor1] at this
      rw [this, xor1_even]
    have l1 : (s.stepFace x y).leftNb x0 = some (2 * (N + y) + 1) := by
      have := leftNb_of_phi hs' (g := 2 * (N + y)) (d := x0) (hlt1 _ (by omega)) (by rw [hx0r]; exact L1)
      rwa [xor1_even] at this
    have l2 : (s.stepFace x y).leftNb (2 * (N + y) + 1) = some z := by
      have := leftNb_of_phi hs' (g := 2 * s.active) (d := 2 * (N + y) + 1) (hlt1 _ (by omega)) L2
      rwa [xor1_even, ← hzz] at this
    refine ⟨2, by omega, ?_, ?_⟩
    · simp [rotIter?, l1, l2]
    · intro j hj hj2 w hw
      have : j = 1 := by omega
      subst this
      simp [rotIter?, l1] at hw
      omega
  by_cases hB : ∃ g, 0 < fj s x ∧ s.UL[fj s x - 1]? = some g ∧ z ^^^ 1 = 2 * g
  · obtain ⟨g, hj0, hg, hzg⟩ := hB
    have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.inv.wf.ne
    have hjl : fj s x < s.UL.length := faceJ_lt x hk
    obtain ⟨u, hu⟩ : ∃ u, s.UL[fj s x]? = some u := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨q1, q2⟩ := rl_stepFace_phi?_lastP hs.inv x y hj0 hg hu
    have q3 := rl_stepFace_phi?_lam1 hs.inv x y hfm hu
    rw [hfm] at q2 q3
    simp only [Nat.add_zero] at q2 q3
    have hx0u : x0 = 2 * u := by
      rw [hzg, q1] at hg0; exact (Option.some.inj hg0).symm
    have hzz : z = 2 * g + 1 := by
      have := congrArg (· ^^^ 1) hzg
      simp only [xor1_xor1] at this
      rw [this, xor1_even]
    have l1 : (s.stepFace x y).leftNb x0 = some (2 * N) := by
      have := leftNb_of_phi hs' (g := 2 * N + 1) (d := x0) (hlt1 _ (by omega)) (by rw [hx0u]; exact q3)
      rwa [xor1_odd] at this
    have l2 : (s.stepFace x y).leftNb (2 * N) = some z := by
      have := leftNb_of_phi hs' (g := 2 * g) (d := 2 * N) (by
        have := hs.inv.wf.lt g (by
          have hm : g ∈ s.UL := List.mem_of_getElem? hg
          simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hm)))
        rw [hEl]; omega) q2
      rwa [xor1_even, ← hzz] at this
    refine ⟨2, by omega, ?_, ?_⟩
    · simp [rotIter?, l1, l2]
    · intro j hj hj2 w hw
      have : j = 1 := by omega
      subst this
      simp [rotIter?, l1] at hw
      omega
  by_cases hC : s.outerCycle.getLast? = some (z ^^^ 1)
  · obtain ⟨R2, gl, hRs⟩ : ∃ R2 gl, r0 :: R1 = R2 ++ [gl] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil r0 R1)).symm⟩
    rw [hRs] at hO hO'
    have hge : z ^^^ 1 = gl := by
      rw [hO] at hC
      have e : (P.map (2 * ·) ++ C0.map (2 * ·)) ++ 2 * s.active :: (R2 ++ [gl]) =
          ((P.map (2 * ·) ++ C0.map (2 * ·)) ++ 2 * s.active :: R2) ++ [gl] := by simp
      rw [e, List.getLast?_concat] at hC
      exact (Option.some.inj hC).symm
    rw [hge] at hg0
    have hmem : gl ∈ s.outerCycle := by rw [hO]; simp
    have hmem' : gl ∈ (s.stepFace x y).outerCycle := by rw [hO']; simp
    rw [rl_phi?_of_mem hnd hOc hmem] at hg0
    have hg0' : CycPart.nxt s.outerCycle gl = x0 := Option.some.inj hg0
    have hgl : gl < 2 * N := by rw [← hge]; exact hg0lt
    have hz1 : z = gl ^^^ 1 := by rw [← hge, xor1_xor1]
    rcases hPcase : P with _ | ⟨p0, P'⟩
    · -- `j = 0`: the first dart of the outer cycle is the first consumed dart
      have hj0 : fj s x = 0 := by
        rw [hPcase] at hP
        rcases List.take_eq_nil_iff.mp hP.symm with h | h
        · exact h
        · exact absurd h hs.inv.wf.ne
      have hULeq : s.UL = C0 ++ [s.active] := by
        have := hC0; rw [hj0] at this; simpa using this
      obtain ⟨u, hu, hxu⟩ : ∃ u, s.UL[fj s x]? = some u ∧ x0 = 2 * u := by
        cases C0 with
        | nil =>
          refine ⟨s.active, by rw [hj0, hULeq]; simp, ?_⟩
          have h1 : s.outerCycle = (2 * s.active :: R2) ++ [gl] := by rw [hO, hPcase]; simp
          rw [← hg0', CycPart.rl_nxt_last hnodO h1]
        | cons c C0' =>
          refine ⟨c, by rw [hj0, hULeq]; simp, ?_⟩
          have h1 : s.outerCycle = (2 * c :: (C0'.map (2 * ·) ++ 2 * s.active :: R2)) ++ [gl] := by
            rw [hO, hPcase]; simp
          rw [← hg0', CycPart.rl_nxt_last hnodO h1]
      have q3 := rl_stepFace_phi?_lam1 hs.inv x y hfm hu
      rw [hfm] at q3
      simp only [Nat.add_zero] at q3
      have h2 : (s.stepFace x y).outerCycle = (2 * N :: (faceYf N y ++ R2)) ++ [gl] := by
        rw [hO', hPcase]; simp
      have q2 : (s.stepFace x y).phi? gl = some (2 * N) := by
        rw [rl_phi?_of_mem hnd' hOc' hmem', CycPart.rl_nxt_last hnodO' h2]
      have l1 : (s.stepFace x y).leftNb x0 = some (2 * N) := by
        have := leftNb_of_phi hs' (g := 2 * N + 1) (d := x0) (hlt1 _ (by omega)) (by rw [hxu]; exact q3)
        rwa [xor1_odd] at this
      have l2 : (s.stepFace x y).leftNb (2 * N) = some z := by
        have := leftNb_of_phi hs' (g := gl) (d := 2 * N) (by rw [hEl]; omega) q2
        rwa [← hz1] at this
      refine ⟨2, by omega, ?_, ?_⟩
      · simp [rotIter?, l1, l2]
      · intro j hj hj2 w hw
        have : j = 1 := by omega
        subst this
        simp [rotIter?, l1] at hw
        omega
    · apply FirstRet.one
      have h1 : s.outerCycle = (2 * p0 :: (P'.map (2 * ·) ++ C0.map (2 * ·) ++ 2 * s.active :: R2)) ++ [gl] := by
        rw [hO, hPcase]; simp
      have h2 : (s.stepFace x y).outerCycle =
          (2 * p0 :: (P'.map (2 * ·) ++ (2 * N :: faceYf N y) ++ R2)) ++ [gl] := by
        rw [hO', hPcase]; simp
      have hphi : (s.stepFace x y).phi? gl = some x0 := by
        rw [rl_phi?_of_mem hnd' hOc' hmem', CycPart.rl_nxt_last hnodO' h2, ← hg0',
          CycPart.rl_nxt_last hnodO h1]
      have := leftNb_of_phi hs' (by rw [hEl]; omega) hphi
      rwa [← hz1] at this
  · apply FirstRet.one
    have hphi : (s.stepFace x y).phi? (z ^^^ 1) = some x0 := by
      rw [rl_phi?_stepFace_old hs.inv x y (fun g hj hg hd => hB ⟨g, hj, hg, hd⟩) hA hC hg0lt]
      exact hg0
    have := leftNb_of_phi hs' (hlt1 _ (by omega)) hphi
    rwa [xor1_xor1] at this

/-- **One step restricts to the previous map**: for a reachable state `s` and a step `t` such that neither `s`
nor `s.step t` has lower-left edges, the first return of the rotation of `s.step t` to the old darts is the
rotation of `s`. -/
theorem step_restrict {s : KState} (hs : Good s) (t : Step) (hLL : s.LL = []) (hLL' : (s.step t).LL = []) :
    ∀ x, x < 2 * s.E.length → ∀ z, s.leftNb x = some z →
      z < 2 * s.E.length ∧ (s.step t).FirstRet (2 * s.E.length) x z := by
  cases t with
  | east =>
    by_cases hUR : s.UR = []
    · exact step_restrict_east_nil hs hUR hLL
    · obtain ⟨e, UR', hUR'⟩ := List.exists_cons_of_ne_nil hUR
      intro x hx z hz
      refine ⟨leftNb_lt hs hx hz, FirstRet.one ?_⟩
      show s.stepEast.leftNb x = some z
      rw [leftNb_stepEast_cons s hUR']; exact hz
  | face x y =>
    have hfm : fm s x = 0 := by
      have : (s.stepFace x y).LL = [] := hLL'
      rw [stepFace_LL] at this
      have := congrArg List.length this
      simp at this
      exact this.1
    exact step_restrict_face hs x y hLL hfm

end KState

end BipolarBusemann
