module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.Paths
public import BipolarBusemann.Internal.LocalLimit.Connector

/-!
# Lemma A.1: the explicit step lists (A.4) and phases 1, 2, 4, 5 of (A.5)

Let `P : PathNums` with `P.Supported W` (steps `A`, `B` of positive mass).

* `q0 W P = min (ν E) (ν A) (ν B) > 0` (`q0_pos`), and every letter of the lists below has mass
  `≥ q0` (`ABE`).
* **(A.4).**  `list4 P k = phase1 ++ (loop)^k ++ phase5` has length `m + k d`
  (`list4_length`), stays in `ℤ²_{≥1}` from `(1, r)` (`staysIn_list4`) and ends at `(ℓ, 1)`
  (`list4_end`); hence `q0 ^ (m + k d) ≤ P[(1,r) + S(m+kd) = (ℓ,1), τ > m+kd]`
  (`list4_prob`), in particular this is `> 0`.
* The loop (2) is a closed walk of length `d` (`loop_listSum`, `loop_length`) made of support
  steps, hence `stepPeriod W ∣ d` (`stepPeriod_dvd_d`).
* **(A.5), phases 1, 2, 4, 5.**  For `q : ℕ` (playing the role of `⌊n^α⌋`): `phase12 P q` goes
  from `(1, r)` to `z = (m/2+1+q m/4, m/2+1+q m/4)` (`zpt`) inside the cone, `phase45 P q` goes
  from `z` to `(ℓ,1)` inside the cone, together they take `m + q d` steps
  (`phase_lengths`) and have probability `≥ q0^(m+q d)` (`phase_prob`).  The distance from `z` to
  the boundary is at least `q m/4 ≥ 4 q` (`ball_zpt_subset`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

namespace PathNums

variable (P : PathNums)

/-- The steps `A` and `B` of the bundles have positive mass: `ω a₁ b₁ ≠ 0`, `ω a₂ b₂ ≠ 0`. -/
def Supported (W : Weights) : Prop := P.stepA ∈ stepSupport W ∧ P.stepB ∈ stepSupport W

/-- Satisfiability of `Supported`: from `nonDiag` (1.3) and mean zero (1.4). -/
theorem exists_pathNums (W : Weights) : ∃ P : PathNums, P.Supported W := by
  obtain ⟨xp, dp, xm, dm, hdp, hdm, hfp, hfm⟩ := exists_support_faces W
  refine ⟨⟨xp, dp, xm, dm, hdp, hdm⟩, ?_, ?_⟩
  · simpa [stepA, a₁, b₁] using hfp
  · simpa [stepB, a₂, b₂] using hfm

theorem supported_iff (W : Weights) :
    P.Supported W ↔ W.ω ⟨P.a₁, by simp [a₁]⟩ ⟨P.b₁, P.b₁_pos⟩ ≠ 0 ∧
      W.ω ⟨P.a₂, P.a₂_pos⟩ ⟨P.b₂, by simp [b₂]⟩ ≠ 0 := by
  unfold Supported stepA stepB
  rw [face_mem_stepSupport_iff, face_mem_stepSupport_iff]
  refine and_congr ?_ ?_ <;>
  · refine not_congr (Eq.congr ?_ rfl)
    congr 1

/-! ### The mass bound `q₀` -/

/-- `q₀ = min (ν E) (ν A) (ν B)`. -/
def q0 (W : Weights) : ℝ≥0∞ :=
  min (W.nuMass .east) (min (W.nuMass P.stepA) (W.nuMass P.stepB))

theorem q0_pos {W : Weights} (h : P.Supported W) : 0 < P.q0 W := by
  unfold q0
  refine lt_min (pos_iff_ne_zero.2 (east_mem_stepSupport W))
    (lt_min (pos_iff_ne_zero.2 h.1) (pos_iff_ne_zero.2 h.2))

theorem q0_le_east (W : Weights) : P.q0 W ≤ W.nuMass .east := min_le_left _ _
theorem q0_le_A (W : Weights) : P.q0 W ≤ W.nuMass P.stepA :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem q0_le_B (W : Weights) : P.q0 W ≤ W.nuMass P.stepB :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem q0_ne_top (W : Weights) : P.q0 W ≠ ⊤ :=
  ne_top_of_le_ne_top (Internal.Walk.c_ne_top W) (P.q0_le_east W)

/-- Every letter of the list is one of `E`, `A`, `B`. -/
def ABE (l : List Step) : Prop := ∀ s ∈ l, s = .east ∨ s = P.stepA ∨ s = P.stepB

theorem ABE.q0_le {P : PathNums} {W : Weights} {l : List Step} (h : P.ABE l) :
    ∀ s ∈ l, P.q0 W ≤ W.nuMass s := by
  intro s hs
  rcases h s hs with rfl | rfl | rfl
  · exact P.q0_le_east W
  · exact P.q0_le_A W
  · exact P.q0_le_B W

theorem ABE.append {P : PathNums} {u v : List Step} (hu : P.ABE u) (hv : P.ABE v) :
    P.ABE (u ++ v) := by
  intro s hs
  rcases List.mem_append.1 hs with h | h
  · exact hu s h
  · exact hv s h

theorem ABE_eastL (t : ℕ) : P.ABE (eastL t) := by
  intro s hs
  left
  exact List.eq_of_mem_replicate hs

theorem ABE_bundleA : P.ABE P.bundleA := by
  intro s hs
  rcases List.mem_append.1 hs with h | h
  · exact (P.ABE_eastL _) s h
  · right; left; simpa using h

theorem ABE_bundleB : P.ABE P.bundleB := by
  intro s hs
  rcases List.mem_cons.1 hs with h | h
  · right; right; exact h
  · exact (P.ABE_eastL _) s h

theorem ABE_flatten_replicate {b : List Step} (hb : P.ABE b) (t : ℕ) :
    P.ABE (List.replicate t b).flatten := by
  intro s hs
  obtain ⟨l, hl, hsl⟩ := List.mem_flatten.1 hs
  rw [List.eq_of_mem_replicate hl] at hsl
  exact hb s hsl

theorem length_flatten_replicate (t : ℕ) (b : List Step) :
    (List.replicate t b).flatten.length = t * b.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

/-! ### The loop (2) -/

theorem ABE_loop : P.ABE P.loop :=
  ((P.ABE_flatten_replicate P.ABE_bundleA _).append (P.ABE_eastL _)).append
    (P.ABE_flatten_replicate P.ABE_bundleB _)

theorem loop_length : P.loop.length = P.d := by
  simp only [loop, List.length_append, length_flatten_replicate, bundleA_length, bundleB_length,
    eastL_length, d]
  ring

theorem loop_listSum : listSum P.loop = 0 := by
  simp only [loop, listSum_append, listSum_repA, listSum_repB, listSum_eastL, a₁_sub_b₁,
    b₂_sub_a₂, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> simp <;> push_cast <;> ring

theorem loop_mem_support {W : Weights} (h : P.Supported W) : ∀ x ∈ P.loop, x ∈ stepSupport W := by
  intro s hs
  rcases P.ABE_loop s hs with rfl | rfl | rfl
  · exact east_mem_stepSupport W
  · exact h.1
  · exact h.2

/-- The `(2)`-loop is a closed walk of support steps of length `d`, so the period divides `d`. -/
theorem stepPeriod_dvd_d {W : Weights} (h : P.Supported W) : stepPeriod W ∣ P.d := by
  have := stepPeriod_dvd_of_closed W P.loop (P.loop_mem_support h) P.loop_listSum
  rwa [loop_length] at this

/-- The loop stays in the cone from every `(x, y)` with `x ≥ a₂`, `y ≥ b₁`. -/
theorem staysIn_loop {x y : ℤ} (hx : (P.a₂ : ℤ) ≤ x) (hy : (P.b₁ : ℤ) ≤ y) :
    StaysIn (x, y) P.loop := by
  have ha := P.a₂_pos
  have hb1 := P.b₁_pos
  set S : ℤ := ((2 * P.N * (P.b₂ - P.a₂) : ℕ) : ℤ) * P.da with hS
  have hSE : S = ((2 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) : ℕ) : ℤ) := by
    simp only [hS, a₁_sub_b₁, b₂_sub_a₂]; push_cast; ring
  have hA := P.staysIn_repA (x := x) (y := y) (2 * P.N * (P.b₂ - P.a₂)) (by omega) hy
  have p1 : ((x, y) : ℤ × ℤ) + listSum (List.replicate (2 * P.N * (P.b₂ - P.a₂)) P.bundleA).flatten
      = (x, y + S) := by
    rw [listSum_repA]; refine Prod.ext ?_ ?_ <;> simp [hS]
  have hy' : y + S ≥ 1 := by
    have : 0 ≤ S := by rw [hS]; positivity
    have := P.b₁_pos; omega
  have hE := staysIn_eastL (x := x) (y := y + S) (t := 2 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂))
    (by omega) (by rw [← hSE]; omega)
  have p2 : ((x, y) : ℤ × ℤ) + listSum
      ((List.replicate (2 * P.N * (P.b₂ - P.a₂)) P.bundleA).flatten ++
        eastL (2 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂))) = (x + S, y) := by
    rw [listSum_append, ← add_assoc, p1, listSum_eastL, ← hSE]
    refine Prod.ext ?_ ?_ <;> simp
  have hB := P.staysIn_repB (x := x + S) (y := y) (2 * P.N * (P.a₁ - P.b₁))
    (by
      have : ((2 * P.N * (P.a₁ - P.b₁) : ℕ) : ℤ) * P.db = S := by
        rw [hSE]; simp only [a₁_sub_b₁, b₂_sub_a₂]; push_cast; ring
      omega) (by omega)
  unfold loop
  refine StaysIn.append (StaysIn.append hA ?_) ?_
  · rw [p1]; exact hE
  · rw [p2]; exact hB

/-! ### (A.4) -/

/-- Phase 1 / phase 5 / phase (3): `m/2` consecutive `(1,-1)` steps. -/
def halfRun : List Step := eastL (P.m / 2)

theorem halfRun_eq : P.halfRun = eastL (2 * P.u) := by rw [halfRun, m_div_two]

/-- The explicit step list of (A.4): `m/2` east steps, `k` loops, `m/2` east steps. -/
def list4 (k : ℕ) : List Step := P.halfRun ++ (List.replicate k P.loop).flatten ++ P.halfRun

theorem list4_length (k : ℕ) : (P.list4 k).length = P.m + k * P.d := by
  simp only [list4, List.length_append, length_flatten_replicate, loop_length, halfRun,
    eastL_length]
  have := P.m_div_two; rw [m_eq] at *; omega

theorem ABE_list4 (k : ℕ) : P.ABE (P.list4 k) :=
  ((P.ABE_eastL _).append (P.ABE_flatten_replicate P.ABE_loop _)).append (P.ABE_eastL _)

/-- The start `(1, r)`. -/
def start : ℤ × ℤ := (1, (P.r : ℤ))
/-- The target `(ℓ, 1)`. -/
def target : ℤ × ℤ := ((P.ell : ℤ), 1)

/-- The point `(m/2 + 1, m/2 + 1)` reached after phase 1. -/
def z0 : ℤ × ℤ := (((2 * P.u + 1 : ℕ) : ℤ), ((2 * P.u + 1 : ℕ) : ℤ))

theorem start_add_halfRun : P.start + listSum P.halfRun = P.z0 := by
  unfold z0
  rw [halfRun_eq, listSum_eastL, start, r_eq]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem staysIn_list4 (k : ℕ) : StaysIn P.start (P.list4 k) := by
  have hu := P.b₁_le_u
  have hu2 := P.a₂_le_u
  have h1 : StaysIn P.start P.halfRun := by
    rw [halfRun_eq, start, r_eq]
    exact staysIn_eastL (by norm_num) (by push_cast; omega)
  have hz := start_add_halfRun P
  have h2 : StaysIn P.z0 (List.replicate k P.loop).flatten := by
    refine staysIn_flatten_replicate (by simp [z0, mem_coneK]) fun i _ => ?_
    rw [P.loop_listSum]; simp only [smul_zero, add_zero]
    exact P.staysIn_loop (x := ((2 * P.u + 1 : ℕ) : ℤ)) (y := ((2 * P.u + 1 : ℕ) : ℤ))
      (by push_cast; omega) (by push_cast; omega)
  have hz2 : P.start + listSum (P.halfRun ++ (List.replicate k P.loop).flatten) = P.z0 := by
    rw [listSum_append, ← add_assoc, hz, listSum_flatten_replicate, P.loop_listSum]; simp
  unfold list4
  refine StaysIn.append (StaysIn.append h1 (by rw [hz]; exact h2)) ?_
  rw [hz2, halfRun_eq]
  simp only [z0]
  exact staysIn_eastL (by push_cast; omega) (by push_cast; omega)

theorem list4_end (k : ℕ) : P.start + listSum (P.list4 k) = P.target := by
  have hz := start_add_halfRun P
  unfold list4
  rw [listSum_append, listSum_append, ← add_assoc, ← add_assoc, hz, listSum_flatten_replicate,
    P.loop_listSum, halfRun_eq, listSum_eastL, target, ell_eq, z0]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- **(A.4) as a probability statement:** for every `k`,
`P[(1,r) + S(m+kd) = (ℓ,1), τ > m+kd] ≥ q₀ ^ (m+kd)`. -/
theorem list4_prob {W : Weights} (k : ℕ) :
    P.q0 W ^ (P.m + k * P.d) ≤ W.lawN (pathEvent P.start (P.m + k * P.d) P.target) := by
  have := pow_le_lawN_pathEvent W (P.staysIn_list4 k) (P.list4_end k) (P.q0 W)
    (P.ABE_list4 k).q0_le
  rwa [list4_length] at this

theorem list4_prob_pos {W : Weights} (h : P.Supported W) (k : ℕ) :
    0 < W.lawN (pathEvent P.start (P.m + k * P.d) P.target) :=
  lt_of_lt_of_le (ENNReal.pow_pos (P.q0_pos h) _) (P.list4_prob k)

end PathNums

end BipolarBusemann.Internal.LocalLimit

end

end
