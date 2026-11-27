module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.PathsPhases

/-!
# Lemma A.1, (A.5): phases 1, 2, 4, 5

With `q` in place of `⌊n^α⌋` (and `P : PathNums` supported by `W`):

* `phase12 P q` (phases 1, 2: `m/2` east steps, `2N(b₂-a₂) q` bundles A, then
  `N(a₁-b₁)(b₂-a₂) q` east steps) goes from `(1, r)` to `zpt P q = (m/2+1+q m/4, m/2+1+q m/4)`
  (A.8) inside the cone (`staysIn_phase12`, `phase12_end`);
* `phase45 P q` (phases 4, 5: `N(a₁-b₁)(b₂-a₂) q` east steps, `2N(a₁-b₁) q` bundles B, `m/2` east
  steps) goes from `zpt P q` to `(ℓ, 1)` inside the cone (`staysIn_phase45`, `phase45_end`);
* lengths (A.7), (A.9) and `phase_length_total : |phase12| + |phase45| = m + q d`;
* `phase_prob` (`q0 ^ (m + q d) ≤ P`), `phase12_prob`, `phase45_prob`;
* `ball_zpt_subset`: the sup-norm ball of radius `q m/4 ≥ 4 q` around `zpt P q` lies in the cone;
* `staysIn_loop_zpt`, `mid_length`: the `k - q` loops of the middle phase start and end at `z`,
  and `i = n - m - q d = (k - q) d`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory BipolarBusemann.Infrastructure.Walk

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

namespace PathNums

variable (P : PathNums)

/-- Phase 2 (A.7): `2N(b₂-a₂) q` bundles A, then `N(a₁-b₁)(b₂-a₂) q` east steps. -/
def phase2 (q : ℕ) : List Step :=
  (List.replicate (2 * P.N * (P.b₂ - P.a₂) * q) P.bundleA).flatten ++
    eastL (P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) * q)

/-- Phase 4 (A.9): `N(a₁-b₁)(b₂-a₂) q` east steps, then `2N(a₁-b₁) q` bundles B. -/
def phase4 (q : ℕ) : List Step :=
  eastL (P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) * q) ++
    (List.replicate (2 * P.N * (P.a₁ - P.b₁) * q) P.bundleB).flatten

/-- Phases 1 and 2. -/
def phase12 (q : ℕ) : List Step := P.halfRun ++ P.phase2 q

/-- Phases 4 and 5. -/
def phase45 (q : ℕ) : List Step := P.phase4 q ++ P.halfRun

/-- The landing point `z = (m/2 + 1 + q m/4, m/2 + 1 + q m/4)` of (A.8). -/
def zpt (q : ℕ) : ℤ × ℤ :=
  (((P.m / 2 + 1 + q * (P.m / 4) : ℕ) : ℤ), ((P.m / 2 + 1 + q * (P.m / 4) : ℕ) : ℤ))

theorem zpt_eq (q : ℕ) : P.zpt q = (((2 * P.u + 1 + q * P.u : ℕ) : ℤ),
    ((2 * P.u + 1 + q * P.u : ℕ) : ℤ)) := by
  simp only [zpt, m_div_two, m_div_four]

theorem zpt_zero : P.zpt 0 = P.z0 := by simp [zpt_eq, z0]

theorem quarter_eq (q : ℕ) : P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) * q = P.u * q := by
  simp only [a₁_sub_b₁, b₂_sub_a₂, u]

theorem nA_eq (q : ℕ) : 2 * P.N * (P.b₂ - P.a₂) * q * P.da = 2 * (P.u * q) := by
  simp only [b₂_sub_a₂, u]; ring

theorem nB_eq (q : ℕ) : 2 * P.N * (P.a₁ - P.b₁) * q * P.db = 2 * (P.u * q) := by
  simp only [a₁_sub_b₁, u]; ring

theorem ABE_phase12 (q : ℕ) : P.ABE (P.phase12 q) :=
  (P.ABE_eastL _).append ((P.ABE_flatten_replicate P.ABE_bundleA _).append (P.ABE_eastL _))

theorem ABE_phase45 (q : ℕ) : P.ABE (P.phase45 q) :=
  ((P.ABE_eastL _).append (P.ABE_flatten_replicate P.ABE_bundleB _)).append (P.ABE_eastL _)

/-! ### Landing and cone containment -/

theorem nA_eq_int (q : ℕ) :
    ((2 * P.N * (P.b₂ - P.a₂) * q : ℕ) : ℤ) * P.da = 2 * ((P.u * q : ℕ) : ℤ) := by
  exact_mod_cast P.nA_eq q

theorem nB_eq_int (q : ℕ) :
    ((2 * P.N * (P.a₁ - P.b₁) * q : ℕ) : ℤ) * P.db = 2 * ((P.u * q : ℕ) : ℤ) := by
  exact_mod_cast P.nB_eq q

theorem staysIn_phase12 (q : ℕ) : StaysIn P.start (P.phase12 q) := by
  have hu := P.b₁_le_u
  have hz := start_add_halfRun P
  have h1 : StaysIn P.start P.halfRun := by
    rw [halfRun_eq, start, r_eq]
    exact staysIn_eastL (by norm_num) (by push_cast; omega)
  have hA := P.staysIn_repA (x := ((2 * P.u + 1 : ℕ) : ℤ)) (y := ((2 * P.u + 1 : ℕ) : ℤ))
    (2 * P.N * (P.b₂ - P.a₂) * q) (by push_cast; omega) (by push_cast; omega)
  have p1 : P.z0 + listSum (List.replicate (2 * P.N * (P.b₂ - P.a₂) * q) P.bundleA).flatten =
      (((2 * P.u + 1 : ℕ) : ℤ), ((2 * P.u + 1 : ℕ) : ℤ) + 2 * ((P.u * q : ℕ) : ℤ)) := by
    rw [listSum_repA, z0, P.nA_eq_int q]
    simp only [Prod.mk_add_mk, add_zero]
  have hq0 : (0 : ℤ) ≤ ((P.u * q : ℕ) : ℤ) := Int.natCast_nonneg _
  have hE := staysIn_eastL (x := ((2 * P.u + 1 : ℕ) : ℤ))
    (y := ((2 * P.u + 1 : ℕ) : ℤ) + 2 * ((P.u * q : ℕ) : ℤ)) (t := P.u * q)
    (by push_cast; omega) (by omega)
  unfold phase12 phase2
  refine StaysIn.append h1 (StaysIn.append ?_ ?_)
  · rw [hz]; exact hA
  · rw [hz, p1, quarter_eq]; exact hE

theorem phase12_end (q : ℕ) : P.start + listSum (P.phase12 q) = P.zpt q := by
  have hz := start_add_halfRun P
  unfold phase12 phase2
  rw [listSum_append, ← add_assoc, hz, listSum_append, ← add_assoc, listSum_repA, quarter_eq,
    listSum_eastL, zpt_eq, z0, P.nA_eq_int q]
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem staysIn_phase45 (q : ℕ) : StaysIn (P.zpt q) (P.phase45 q) := by
  have hu := P.a₂_le_u
  have hq0 : (0 : ℤ) ≤ ((P.u * q : ℕ) : ℤ) := Int.natCast_nonneg _
  have hq1 : (0 : ℤ) ≤ (q : ℤ) * P.u := by positivity
  have hE : StaysIn (P.zpt q) (eastL (P.u * q)) := by
    rw [zpt_eq]
    exact staysIn_eastL (t := P.u * q) (by push_cast; omega) (by push_cast; nlinarith)
  have p1 : P.zpt q + listSum (eastL (P.u * q)) =
      (((2 * P.u + 1 : ℕ) : ℤ) + 2 * ((P.u * q : ℕ) : ℤ), ((2 * P.u + 1 : ℕ) : ℤ)) := by
    rw [listSum_eastL, zpt_eq]
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    push_cast
    constructor <;> nlinarith
  have hB := P.staysIn_repB (x := ((2 * P.u + 1 : ℕ) : ℤ) + 2 * ((P.u * q : ℕ) : ℤ))
    (y := ((2 * P.u + 1 : ℕ) : ℤ)) (2 * P.N * (P.a₁ - P.b₁) * q)
    (by rw [P.nB_eq_int q]; omega) (by push_cast; omega)
  have p2 : P.zpt q + listSum (P.phase4 q) = P.z0 := by
    unfold phase4
    rw [listSum_append, ← add_assoc, quarter_eq, p1, listSum_repB, z0, P.nB_eq_int q]
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  unfold phase45 phase4
  rw [quarter_eq]
  refine StaysIn.append (StaysIn.append hE ?_) ?_
  · rw [p1]; exact hB
  · have := p2
    unfold phase4 at this
    rw [quarter_eq] at this
    rw [this, halfRun_eq]
    simp only [z0]
    exact staysIn_eastL (by push_cast; omega) (by push_cast; omega)

theorem phase45_end (q : ℕ) : P.zpt q + listSum (P.phase45 q) = P.target := by
  unfold phase45 phase4
  rw [listSum_append, ← add_assoc, listSum_append, ← add_assoc, quarter_eq, listSum_eastL,
    listSum_repB, halfRun_eq, listSum_eastL, zpt_eq, target, ell_eq, P.nB_eq_int q]
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-! ### Lengths -/

theorem halfRun_length : P.halfRun.length = P.m / 2 := by simp [halfRun, eastL_length]

/-- (A.7): phase 2 takes `q (2N b₁(b₂-a₂) + N(a₁-b₁)(b₂-a₂))` steps. -/
theorem phase2_length (q : ℕ) :
    (P.phase2 q).length = q * (2 * P.N * P.b₁ * (P.b₂ - P.a₂) +
      P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂)) := by
  simp only [phase2, List.length_append, length_flatten_replicate, bundleA_length, eastL_length]
  ring

/-- (A.9): phase 4 takes `q (N(a₁-b₁)(b₂-a₂) + 2N a₂(a₁-b₁))` steps. -/
theorem phase4_length (q : ℕ) :
    (P.phase4 q).length = q * (P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) +
      2 * P.N * P.a₂ * (P.a₁ - P.b₁)) := by
  simp only [phase4, List.length_append, length_flatten_replicate, bundleB_length, eastL_length]
  ring

theorem phase_length_total (q : ℕ) :
    (P.phase12 q).length + (P.phase45 q).length = P.m + q * P.d := by
  simp only [phase12, phase45, List.length_append, halfRun_length, phase2_length, phase4_length,
    d_eq]
  have h1 := P.m_div_two
  have h2 : P.m = 4 * P.u := P.m_eq
  simp only [a₁_sub_b₁, b₂_sub_a₂, u] at *
  nlinarith

/-- The middle phase gets `i = n - m - q d = (k - q) d` steps when `n = m + k d`. -/
theorem mid_length (k q : ℕ) :
    (P.m + k * P.d) - P.m - q * P.d = (k - q) * P.d := by
  rw [Nat.add_sub_cancel_left, ← Nat.sub_mul]

/-! ### The list of phases 1, 2, 4, 5 and its probability -/

/-- Phases 1, 2, 4, 5 concatenated (the middle phase 3 omitted). -/
def phases (q : ℕ) : List Step := P.phase12 q ++ P.phase45 q

theorem staysIn_phases (q : ℕ) : StaysIn P.start (P.phases q) := by
  unfold phases
  refine StaysIn.append (P.staysIn_phase12 q) ?_
  rw [P.phase12_end]
  exact P.staysIn_phase45 q

theorem phases_end (q : ℕ) : P.start + listSum (P.phases q) = P.target := by
  unfold phases
  rw [listSum_append, ← add_assoc, P.phase12_end, P.phase45_end]

theorem phases_length (q : ℕ) : (P.phases q).length = P.m + q * P.d := by
  rw [phases, List.length_append, P.phase_length_total]

/-- Phases 1 and 2 have probability `≥ q₀ ^ length`. -/
theorem phase12_prob {W : Weights} (q : ℕ) :
    P.q0 W ^ (P.phase12 q).length ≤
      W.lawN (pathEvent P.start (P.phase12 q).length (P.zpt q)) :=
  pow_le_lawN_pathEvent W (P.staysIn_phase12 q) (P.phase12_end q) (P.q0 W)
    (P.ABE_phase12 q).q0_le

/-- Phases 4 and 5 (from `z`) have probability `≥ q₀ ^ length`. -/
theorem phase45_prob {W : Weights} (q : ℕ) :
    P.q0 W ^ (P.phase45 q).length ≤
      W.lawN (pathEvent (P.zpt q) (P.phase45 q).length P.target) :=
  pow_le_lawN_pathEvent W (P.staysIn_phase45 q) (P.phase45_end q) (P.q0 W)
    (P.ABE_phase45 q).q0_le

/-- **Probability of phases 1, 2, 4, 5** (with an empty middle phase): `≥ q₀ ^ (m + q d)`. -/
theorem phase_prob {W : Weights} (q : ℕ) :
    P.q0 W ^ (P.m + q * P.d) ≤ W.lawN (pathEvent P.start (P.m + q * P.d) P.target) := by
  have := pow_le_lawN_pathEvent W (P.staysIn_phases q) (P.phases_end q) (P.q0 W)
    (((P.ABE_phase12 q).append (P.ABE_phase45 q)).q0_le)
  rwa [phases_length] at this

/-! ### Distance to the boundary and the middle loops -/

theorem four_mul_le (q : ℕ) : 4 * q ≤ q * (P.m / 4) := by
  rw [m_div_four]
  have := P.four_le_u
  nlinarith

/-- The distance from `z` to the boundary of the cone is at least `q m/4`. -/
theorem sub_le_zpt_coords (q : ℕ) :
    1 ≤ (P.zpt q).1 - ((q * (P.m / 4) : ℕ) : ℤ) ∧
      1 ≤ (P.zpt q).2 - ((q * (P.m / 4) : ℕ) : ℤ) := by
  rw [zpt_eq, m_div_four]
  dsimp only
  push_cast
  constructor <;> nlinarith

theorem ball_zpt_subset (q : ℕ) {p : ℤ × ℤ}
    (hp : dist p (P.zpt q) ≤ ((q * (P.m / 4) : ℕ) : ℝ)) : p ∈ coneK := by
  obtain ⟨h1, h2⟩ := P.sub_le_zpt_coords q
  rw [Prod.dist_eq, max_le_iff, Int.dist_eq, Int.dist_eq, abs_le, abs_le] at hp
  obtain ⟨⟨a1, _⟩, ⟨a2, _⟩⟩ := hp
  generalize q * (P.m / 4) = R at *
  have c1 : (((P.zpt q).1 - (R : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) := by
    push_cast; linarith
  have c2 : (((P.zpt q).2 - (R : ℤ) : ℤ) : ℝ) ≤ (p.2 : ℝ) := by
    push_cast; linarith
  have d1 := Int.cast_le.1 c1
  have d2 := Int.cast_le.1 c2
  exact ⟨by omega, by omega⟩

/-- The `t` loops of the middle phase start from `z` and stay in the cone; they return to `z`. -/
theorem staysIn_loops_zpt (q t : ℕ) :
    StaysIn (P.zpt q) (List.replicate t P.loop).flatten ∧
      P.zpt q + listSum (List.replicate t P.loop).flatten = P.zpt q := by
  refine ⟨?_, by rw [listSum_flatten_replicate, P.loop_listSum]; simp⟩
  have hu := P.b₁_le_u
  have hu2 := P.a₂_le_u
  have hq1 : (0 : ℤ) ≤ (q : ℤ) * P.u := by positivity
  refine staysIn_flatten_replicate (by rw [zpt_eq]; simp only [mem_coneK]; push_cast; omega)
    fun i _ => ?_
  rw [P.loop_listSum]; simp only [smul_zero, add_zero]
  rw [zpt_eq]
  exact P.staysIn_loop (by push_cast; omega) (by push_cast; omega)

/-- Phases 1, 2 at time `0` and phases 4, 5 at time `|phase12| + i` (after a middle phase of
`i` steps) have joint probability `≥ q₀ ^ (m + q d)`. -/
theorem phases_gap_prob {W : Weights} (q i : ℕ) :
    P.q0 W ^ (P.m + q * P.d) ≤
      W.lawN (fixedCyl (P.phase12 q) ∩ fixedCylAt ((P.phase12 q).length + i) (P.phase45 q)) := by
  have h12 := (P.ABE_phase12 q).q0_le (W := W)
  have h45 := (P.ABE_phase45 q).q0_le (W := W)
  have := pow_length_mul_le_fixedCyl_inter W.nu .east (P.q0 W) (P.phase12 q) (P.phase45 q)
    (s := (P.phase12 q).length + i) (Nat.le_add_right _ _)
    (fun x hx => by rw [Internal.Walk.nu_singleton]; exact h12 x hx)
    (fun x hx => by rw [Internal.Walk.nu_singleton]; exact h45 x hx)
  rwa [P.phase_length_total] at this

end PathNums

end BipolarBusemann.Internal.LocalLimit

end

end
