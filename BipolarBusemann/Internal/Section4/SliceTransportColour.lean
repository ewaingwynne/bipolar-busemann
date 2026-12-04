module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkSliceMap
public import BipolarBusemann.Internal.Section4.SliceOuterWalk

/-!
# Slice transport (packet TR), part 1: transport of a face colouring along a partial isomorphism of the side

The region of a slice is the set of faces of colour `1` of a colouring `hc` of the darts of a late stage
(`ae_slice_region_colour`), where `hc` obeys the stage-level rules `WalkCol.rotRule`/`flipRule` with a weight `cW`
supported on the darts of the slice (all of which lie in the side `D`).

* `colour_rot_ksub`, `colour_flip_ksub`: the same rules hold for the rotation of the *restriction* `A` to `D`
  (the intermediate stage darts are off `D`, so carry no weight).
* `colour_transport`: if `ι` is a radius-`R` partial isomorphism of two such restrictions, the weights correspond
  on the reach `R` and the colourings agree at one dart `y0` of the reach, then the colourings agree on the reach `R`
  (`hc (K.e x) = hc' (K'.e (ι x))`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Internal.LocalLimit.Ball

/-- the chain of stage rotations from a dart of the restriction to the next one carries the colour rule -/
theorem colour_chain {s : KState} (hs : Good s) {D : Set ℕ} {hc cW : ℕ → ZMod 2}
    (hrot : ∀ d : Fin (2 * s.E.length), hc ((kmapCM s hs).rot d).1 = hc d.1 + cW ((kmapCM s hs).rot d).1)
    (hzero : ∀ z < 2 * s.E.length, z / 2 ∉ D → cW z = 0) {d : ℕ} (hd : d < 2 * s.E.length) :
    ∀ i, 1 ≤ i → ∀ y, s.rotIter? i d = some y →
      (∀ j, 0 < j → j < i → ∀ z, s.rotIter? j d = some z → ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D)) →
      y < 2 * s.E.length ∧ hc y = hc d + cW y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro y hy _
    have h1 : s.leftNb d = some y := by simpa [KState.rotIter?] using hy
    have h2 := leftNb_eq_rot hs ⟨d, hd⟩
    rw [h1] at h2
    have : y = ((kmapCM s hs).rot ⟨d, hd⟩).1 := Option.some.inj h2
    subst this
    exact ⟨((kmapCM s hs).rot ⟨d, hd⟩).2, hrot ⟨d, hd⟩⟩
  | succ i hi ih =>
    intro y hy hmin
    have hy' : (s.rotIter? i d).bind s.leftNb = some y := hy
    obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hy'
    obtain ⟨hzl, hcz⟩ := ih z hz (fun j hj hji w hw => hmin j hj (by omega) w hw)
    have hzD : z / 2 ∉ D := fun h => hmin i (by omega) (by omega) z hz ⟨hzl, h⟩
    have h0 := hzero z hzl hzD
    have h2 := leftNb_eq_rot hs ⟨z, hzl⟩
    rw [hzy] at h2
    have : y = ((kmapCM s hs).rot ⟨z, hzl⟩).1 := Option.some.inj h2
    subst this
    refine ⟨((kmapCM s hs).rot ⟨z, hzl⟩).2, ?_⟩
    rw [hrot ⟨z, hzl⟩]
    simp only
    rw [hcz, h0, add_zero]

/-- **The colour rule for the rotation of the restriction.** -/
theorem colour_rot_ksub {s : KState} (hs : Good s) {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N}
    (K : KSub s D X ρ A) {hc cW : ℕ → ZMod 2}
    (hrot : ∀ d : Fin (2 * s.E.length), hc ((kmapCM s hs).rot d).1 = hc d.1 + cW ((kmapCM s hs).rot d).1)
    (hzero : ∀ z < 2 * s.E.length, z / 2 ∉ D → cW z = 0) (x : Fin N) :
    hc (K.e (A.rot x)).1 = hc (K.e x).1 + cW (K.e (A.rot x)).1 := by
  obtain ⟨m, hm, hr, hmin⟩ := K.rot x
  have := colour_chain hs hrot hzero (K.e x).2.1 m hm _ hr hmin
  exact this.2

/-- **The colour rule for the edge involution of the restriction.** -/
theorem colour_flip_ksub {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N}
    (K : KSub s D X ρ A) {hc cW : ℕ → ZMod 2}
    (hflip : ∀ d < 2 * s.E.length, hc (d ^^^ 1) = hc d + cW d) (x : Fin N) :
    hc (K.e (A.edgeInv x)).1 = hc (K.e x).1 + cW (K.e x).1 := by
  rw [K.edgeInv]
  exact hflip _ (K.e x).2.1

/-- **Transport of a colouring along a partial isomorphism of the restrictions.** -/
theorem colour_transport {s s' : KState} (hs : Good s) (hs' : Good s') {D D' X X' : Set ℕ} {ρ ρ' N N' : ℕ}
    {A : RFMap N} {A' : RFMap N'} (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A')
    {ι : Fin N → Fin N'} {R : ℕ} (hι : PartIso A A' R ι)
    {hc cW hc' cW' : ℕ → ZMod 2}
    (hrot : ∀ d : Fin (2 * s.E.length), hc ((kmapCM s hs).rot d).1 = hc d.1 + cW ((kmapCM s hs).rot d).1)
    (hflip : ∀ d < 2 * s.E.length, hc (d ^^^ 1) = hc d + cW d)
    (hzero : ∀ z < 2 * s.E.length, z / 2 ∉ D → cW z = 0)
    (hrot' : ∀ d : Fin (2 * s'.E.length), hc' ((kmapCM s' hs').rot d).1 = hc' d.1 + cW' ((kmapCM s' hs').rot d).1)
    (hflip' : ∀ d < 2 * s'.E.length, hc' (d ^^^ 1) = hc' d + cW' d)
    (hzero' : ∀ z < 2 * s'.E.length, z / 2 ∉ D' → cW' z = 0)
    (hW : ∀ x ∈ A.Reach R, cW (K.e x).1 = cW' (K'.e (ι x)).1)
    {y0 : Fin N} (hy0 : y0 ∈ A.Reach R) (hbase : hc (K.e y0).1 = hc' (K'.e (ι y0)).1) :
    ∀ x ∈ A.Reach R, hc (K.e x).1 = hc' (K'.e (ι x)).1 := by
  have hrotA := colour_rot_ksub hs K hrot hzero
  have hrotA' := colour_rot_ksub hs' K' hrot' hzero'
  have hflipA := colour_flip_ksub K hflip
  have hflipA' := colour_flip_ksub K' hflip'
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have h3 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  -- the defect `g x = hc x + hc' (ι x)` is constant along the rotation and the involution
  have hrotstep : ∀ x ∈ A.Reach R, hc (K.e (A.rot x)).1 + hc' (K'.e (ι (A.rot x))).1 =
      hc (K.e x).1 + hc' (K'.e (ι x)).1 := by
    intro x hx
    have hx' : A.rot x ∈ A.Reach R := (Reach_rot_iff A R x).1 hx
    rw [hrotA x, hι.rot x hx, hrotA' (ι x), ← hι.rot x hx, ← hW _ hx']
    linear_combination h2 (cW (K.e (A.rot x)).1)
  have hflipstep : ∀ x ∈ A.Reach R, hc (K.e (A.edgeInv x)).1 + hc' (K'.e (ι (A.edgeInv x))).1 =
      hc (K.e x).1 + hc' (K'.e (ι x)).1 := by
    intro x hx
    rw [hflipA x, hι.inv x hx, hflipA' (ι x), ← hW x hx]
    linear_combination h2 (cW (K.e x).1)
  have hcyc : ∀ x ∈ A.Reach R, ∀ y, A.rot.SameCycle x y →
      hc (K.e x).1 + hc' (K'.e (ι x)).1 = hc (K.e y).1 + hc' (K'.e (ι y)).1 := by
    intro x hxR y hxy
    obtain ⟨i, -, rfl⟩ := hxy.exists_pow_eq'
    clear hxy
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hrotstep _ (Reach_rot_pow A R hxR i), ih]
  have hR : ∀ j ≤ R, ∀ x ∈ A.Reach j,
      hc (K.e x).1 + hc' (K'.e (ι x)).1 = hc (K.e A.root).1 + hc' (K'.e (ι A.root)).1 := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      exact (hcyc A.root (root_mem_Reach A R) x hx).symm
    | succ j ih =>
      intro hj x hx
      rcases hx with hx | ⟨e, he, hcyc'⟩
      · exact ih (by omega) x hx
      · have hed : A.edgeInv e ∈ A.Reach R := Reach_mono A hj (mem_Reach_succ_self A he)
        have heR : e ∈ A.Reach R := Reach_mono A (by omega) he
        rw [← hcyc _ hed x hcyc', hflipstep e heR]
        exact ih (by omega) e he
  intro x hx
  have h1 := hR R le_rfl x hx
  have h0 := hR R le_rfl y0 hy0
  rw [hbase, h2] at h0
  rw [← h0] at h1
  exact h3 _ _ h1

end BipolarBusemann.Internal.Section4

end
