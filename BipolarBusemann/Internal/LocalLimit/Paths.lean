module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.PathsBasic
public import BipolarBusemann.Internal.LocalLimit.ConnectorSupport

/-!
# The constants (A.6) and the bundles of Lemma A.1

`PathNums` packages the four numbers behind `a₁ > b₁ ≥ 1` and `b₂ > a₂ ≥ 1`:
`β₁ = b₁ - 1`, `da = a₁ - b₁ ≥ 1`, `α₂ = a₂ - 1`, `db = b₂ - a₂ ≥ 1`
(so `a₁ = β₁ + da + 1`, `b₁ = β₁ + 1`, `a₂ = α₂ + 1`, `b₂ = α₂ + db + 1`).
`PathNums.Supported W` says that the steps `A = face (b₁-1) (a₁-1)`, `B = face (b₂-1) (a₂-1)`
have positive mass, i.e. `ω a₁ b₁ ≠ 0` and `ω a₂ b₂ ≠ 0`; `exists_pathNums` is the satisfiability
lemma (it comes from `nonDiag` and mean zero through `exists_support_faces`).

With `N = 2 max{a₁,b₁,a₂,b₂}`, `m = 4N(a₁-b₁)(b₂-a₂)`, `ℓ = r = m + 1` and
`d = 2N b₁(b₂-a₂) + 2N(a₁-b₁)(b₂-a₂) + 2N a₂(a₁-b₁)` (A.6) we define the step lists

* `bundleA = (b₁-1)·E ++ [A]` (displacement `(0, a₁-b₁)`), `bundleB = B :: (a₂-1)·E`
  (displacement `(a₂-b₂, 0)`),
* `loop` = the `d` steps of the repeated strategy (2), which is a closed walk.

All "stay in the cone `ℤ²_{≥1}`" statements for single bundles, repeated bundles and the loop
are proved here (`staysIn_bundleA`, `staysIn_repA`, `staysIn_bundleB`, `staysIn_repB`,
`staysIn_loop`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.LocalLimit

open BipolarBusemann

/-- The four numbers behind the constants of (A.6). -/
structure PathNums where
  /-- `b₁ - 1`. -/
  β₁ : ℕ
  /-- `a₁ - b₁`. -/
  da : ℕ
  /-- `a₂ - 1`. -/
  α₂ : ℕ
  /-- `b₂ - a₂`. -/
  db : ℕ
  da_pos : 1 ≤ da
  db_pos : 1 ≤ db

namespace PathNums

variable (P : PathNums)

/-- `a₁`. -/
def a₁ : ℕ := P.β₁ + P.da + 1
/-- `b₁ ≥ 1`. -/
def b₁ : ℕ := P.β₁ + 1
/-- `a₂ ≥ 1`. -/
def a₂ : ℕ := P.α₂ + 1
/-- `b₂`. -/
def b₂ : ℕ := P.α₂ + P.db + 1

theorem b₁_pos : 1 ≤ P.b₁ := by simp [b₁]
theorem a₂_pos : 1 ≤ P.a₂ := by simp [a₂]
theorem b₁_lt_a₁ : P.b₁ < P.a₁ := by have := P.da_pos; unfold a₁ b₁; omega
theorem a₂_lt_b₂ : P.a₂ < P.b₂ := by have := P.db_pos; unfold a₂ b₂; omega
theorem a₁_sub_b₁ : P.a₁ - P.b₁ = P.da := by unfold a₁ b₁; omega
theorem b₂_sub_a₂ : P.b₂ - P.a₂ = P.db := by unfold a₂ b₂; omega

/-- `N = 2 max{a₁, b₁, a₂, b₂}`. -/
def N : ℕ := 2 * max (max P.a₁ P.b₁) (max P.a₂ P.b₂)

/-- `m = 4N(a₁-b₁)(b₂-a₂)` (A.6). -/
def m : ℕ := 4 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂)

/-- `ℓ = m + 1` (A.6). -/
def ell : ℕ := P.m + 1

/-- `r = m + 1` (A.6). -/
def r : ℕ := P.m + 1

/-- `d = 2N b₁(b₂-a₂) + 2N(a₁-b₁)(b₂-a₂) + 2N a₂(a₁-b₁)` (A.6). -/
def d : ℕ := 2 * P.N * P.b₁ * (P.b₂ - P.a₂) + 2 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂) +
  2 * P.N * P.a₂ * (P.a₁ - P.b₁)

/-- The quarter `N(a₁-b₁)(b₂-a₂) = m/4`. -/
def u : ℕ := P.N * P.da * P.db

theorem m_eq : P.m = 4 * P.u := by
  simp only [m, u, a₁_sub_b₁, b₂_sub_a₂]; ring

theorem m_div_four : P.m / 4 = P.u := by rw [m_eq]; omega

theorem m_div_two : P.m / 2 = 2 * P.u := by rw [m_eq]; omega

theorem d_eq : P.d = 2 * P.N * P.b₁ * P.db + 2 * P.u + 2 * P.N * P.a₂ * P.da := by
  simp only [d, u, a₁_sub_b₁, b₂_sub_a₂]; ring

theorem ell_eq : P.ell = 4 * P.u + 1 := by simp [ell, m_eq]
theorem r_eq : P.r = 4 * P.u + 1 := by simp [r, m_eq]

theorem a₁_le_N : P.a₁ ≤ P.N := by
  simp only [N]; have := le_max_left (max P.a₁ P.b₁) (max P.a₂ P.b₂)
  have := le_max_left P.a₁ P.b₁; omega
theorem b₁_le_N : P.b₁ ≤ P.N := by
  simp only [N]; have := le_max_left (max P.a₁ P.b₁) (max P.a₂ P.b₂)
  have := le_max_right P.a₁ P.b₁; omega
theorem a₂_le_N : P.a₂ ≤ P.N := by
  simp only [N]; have := le_max_right (max P.a₁ P.b₁) (max P.a₂ P.b₂)
  have := le_max_left P.a₂ P.b₂; omega
theorem b₂_le_N : P.b₂ ≤ P.N := by
  simp only [N]; have := le_max_right (max P.a₁ P.b₁) (max P.a₂ P.b₂)
  have := le_max_right P.a₂ P.b₂; omega

theorem N_le_u : P.N ≤ P.u := by
  have h1 := P.da_pos
  have h2 := P.db_pos
  calc P.N = P.N * 1 * 1 := by ring
    _ ≤ P.N * P.da * P.db := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

theorem four_le_N : 4 ≤ P.N := by
  have := P.b₁_lt_a₁
  have := P.b₁_pos
  have := P.a₁_le_N
  simp only [N]
  have h := le_max_left (max P.a₁ P.b₁) (max P.a₂ P.b₂)
  have h2 := le_max_left P.a₁ P.b₁
  omega

theorem b₁_le_u : P.b₁ ≤ P.u := (P.b₁_le_N).trans P.N_le_u
theorem a₂_le_u : P.a₂ ≤ P.u := (P.a₂_le_N).trans P.N_le_u
theorem four_le_u : 4 ≤ P.u := P.four_le_N.trans P.N_le_u
theorem sixteen_le_m : 16 ≤ P.m := by rw [m_eq]; have := P.four_le_u; omega

/-! ### The steps and the bundles -/

/-- The step `A = face (b₁-1) (a₁-1)`, vector `(-b₁+1, a₁-1)`. -/
def stepA : Step := .face (P.b₁ - 1) (P.a₁ - 1)
/-- The step `B = face (b₂-1) (a₂-1)`, vector `(-b₂+1, a₂-1)`. -/
def stepB : Step := .face (P.b₂ - 1) (P.a₂ - 1)

theorem vec_east : Step.east.vec = (1, -1) := rfl
theorem vec_stepA : P.stepA.vec = (-(P.β₁ : ℤ), ((P.β₁ + P.da : ℕ) : ℤ)) := by
  simp [stepA, Step.vec, a₁, b₁]
theorem vec_stepB : P.stepB.vec = (-((P.α₂ + P.db : ℕ) : ℤ), (P.α₂ : ℤ)) := by
  simp [stepB, Step.vec, a₂, b₂]

/-- `t` consecutive `(1,-1)` steps. -/
def eastL (t : ℕ) : List Step := List.replicate t .east

/-- Bundle A: `(b₁-1)` east steps followed by `A`; displacement `(0, a₁-b₁)`. -/
def bundleA : List Step := eastL (P.b₁ - 1) ++ [P.stepA]
/-- Bundle B: `B` followed by `(a₂-1)` east steps; displacement `(a₂-b₂, 0)`. -/
def bundleB : List Step := P.stepB :: eastL (P.a₂ - 1)

/-- The `d` steps of strategy (2): `2N(b₂-a₂)` bundles A, `2N(a₁-b₁)(b₂-a₂)` east steps,
`2N(a₁-b₁)` bundles B. -/
def loop : List Step :=
  (List.replicate (2 * P.N * (P.b₂ - P.a₂)) P.bundleA).flatten ++
    eastL (2 * P.N * (P.a₁ - P.b₁) * (P.b₂ - P.a₂)) ++
    (List.replicate (2 * P.N * (P.a₁ - P.b₁)) P.bundleB).flatten

/-! #### east runs -/

theorem partSum_eastL {t j : ℕ} (hj : j ≤ t) : partSum (eastL t) j = ((j : ℤ), -(j : ℤ)) := by
  simp [partSum, eastL, List.take_replicate, min_eq_left hj, List.map_replicate,
    List.sum_replicate, Step.vec]

theorem listSum_eastL (t : ℕ) : listSum (eastL t) = ((t : ℤ), -(t : ℤ)) := by
  rw [← partSum_length_eq_listSum, eastL, List.length_replicate]
  exact partSum_eastL (by simp)

theorem eastL_length (t : ℕ) : (eastL t).length = t := by simp [eastL]

theorem staysIn_eastL {x y : ℤ} {t : ℕ} (hx : 1 ≤ x) (hy : (t : ℤ) + 1 ≤ y) :
    StaysIn (x, y) (eastL t) := by
  intro j hj
  rw [eastL_length] at hj
  rw [partSum_eastL hj]
  simp only [Prod.mk_add_mk, mem_coneK]
  have : (j : ℤ) ≤ t := by exact_mod_cast hj
  omega

theorem staysIn_singleton {p : ℤ × ℤ} {s : Step} (hp : p ∈ coneK) (hq : p + s.vec ∈ coneK) :
    StaysIn p [s] := by
  intro j hj
  simp only [List.length_singleton] at hj
  interval_cases j
  · simpa [partSum_zero_eq] using hp
  · simpa [partSum, listSum] using hq

/-! #### bundle A -/

theorem listSum_bundleA :
    listSum P.bundleA = (0, (P.da : ℤ)) := by
  have h : P.b₁ - 1 = P.β₁ := by simp [b₁]
  simp only [bundleA, listSum_append, listSum_eastL, h, listSum_singleton, vec_stepA,
    Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> simp

theorem bundleA_length : P.bundleA.length = P.b₁ := by
  have h : P.b₁ - 1 = P.β₁ := by simp [b₁]
  simp [bundleA, eastL_length, b₁]

theorem staysIn_bundleA {x y : ℤ} (hx : 1 ≤ x) (hy : (P.b₁ : ℤ) ≤ y) :
    StaysIn (x, y) P.bundleA := by
  have h : P.b₁ - 1 = P.β₁ := by simp [b₁]
  have hb : (P.b₁ : ℤ) = P.β₁ + 1 := by simp [b₁]
  unfold bundleA
  refine StaysIn.append (staysIn_eastL hx (by rw [h]; omega)) ?_
  rw [listSum_eastL, h]
  refine staysIn_singleton ?_ ?_
  · simp only [Prod.mk_add_mk, mem_coneK]; omega
  · rw [vec_stepA]; simp only [Prod.mk_add_mk, mem_coneK]; push_cast; omega

/-- `t` bundles A from `(x, y)`, `y ≥ b₁`, stay in the cone and end at `(x, y + t(a₁-b₁))`. -/
theorem staysIn_repA {x y : ℤ} (t : ℕ) (hx : 1 ≤ x) (hy : (P.b₁ : ℤ) ≤ y) :
    StaysIn (x, y) (List.replicate t P.bundleA).flatten := by
  refine staysIn_flatten_replicate (by simp [mem_coneK]; have := P.b₁_pos; omega) fun i _ => ?_
  rw [listSum_bundleA]
  have : ((x, y) : ℤ × ℤ) + i • ((0 : ℤ), (P.da : ℤ)) = (x, y + i * P.da) := by
    ext <;> simp
  rw [this]
  have h0 := Int.natCast_nonneg (i * P.da)
  push_cast at h0
  exact P.staysIn_bundleA hx (by nlinarith)

theorem listSum_repA (t : ℕ) :
    listSum (List.replicate t P.bundleA).flatten = (0, (t : ℤ) * P.da) := by
  rw [listSum_flatten_replicate, listSum_bundleA]
  ext <;> simp

/-! #### bundle B -/

theorem listSum_bundleB : listSum P.bundleB = (-(P.db : ℤ), 0) := by
  have h : P.a₂ - 1 = P.α₂ := by simp [a₂]
  simp only [bundleB, listSum_cons, listSum_eastL, h, vec_stepB, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> simp

theorem bundleB_length : P.bundleB.length = P.a₂ := by
  have h : P.a₂ - 1 = P.α₂ := by simp [a₂]
  simp [bundleB, eastL_length, a₂]

theorem staysIn_bundleB {x y : ℤ} (hx : (P.b₂ : ℤ) ≤ x) (hy : 1 ≤ y) :
    StaysIn (x, y) P.bundleB := by
  have h : P.a₂ - 1 = P.α₂ := by simp [a₂]
  have hb : (P.b₂ : ℤ) = P.α₂ + P.db + 1 := by simp [b₂]
  unfold bundleB
  have : [P.stepB] ++ eastL (P.a₂ - 1) = P.stepB :: eastL (P.a₂ - 1) := rfl
  rw [← this]
  refine StaysIn.append ?_ ?_
  · refine staysIn_singleton ?_ ?_
    · simp only [mem_coneK]; have := P.a₂_pos; omega
    · rw [vec_stepB]; simp only [Prod.mk_add_mk, mem_coneK]; push_cast; omega
  · rw [h]
    have : ((x, y) : ℤ × ℤ) + listSum [P.stepB] = (x - (P.α₂ + P.db : ℕ), y + P.α₂) := by
      simp only [listSum_singleton, vec_stepB, Prod.mk_add_mk]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [this]
    exact staysIn_eastL (by push_cast; omega) (by omega)

/-- `t` bundles B from `(x, y)`, `x ≥ t(b₂-a₂) + a₂`, stay in the cone. -/
theorem staysIn_repB {x y : ℤ} (t : ℕ) (hx : (t : ℤ) * P.db + P.a₂ ≤ x) (hy : 1 ≤ y) :
    StaysIn (x, y) (List.replicate t P.bundleB).flatten := by
  have ha := P.a₂_pos
  refine staysIn_flatten_replicate (by simp [mem_coneK]; constructor <;> push_cast <;> nlinarith)
    fun i hi => ?_
  rw [listSum_bundleB]
  have : ((x, y) : ℤ × ℤ) + i • (-(P.db : ℤ), (0 : ℤ)) = (x - i * P.db, y) := by
    ext <;> simp <;> ring
  rw [this]
  refine P.staysIn_bundleB ?_ hy
  have hb : (P.b₂ : ℤ) = P.a₂ + P.db := by simp [b₂, a₂]; ring
  have : (i : ℤ) + 1 ≤ t := by exact_mod_cast hi
  nlinarith [P.db_pos]

theorem listSum_repB (t : ℕ) :
    listSum (List.replicate t P.bundleB).flatten = (-((t : ℤ) * P.db), 0) := by
  rw [listSum_flatten_replicate, listSum_bundleB]
  ext <;> simp

end PathNums

end BipolarBusemann.Internal.LocalLimit

end

end
