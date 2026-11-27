module

public import Mathlib
public import BipolarBusemann.Frozen.Local.RFMapOn
public import BipolarBusemann.Frozen.Walk.Step

/-!
# The local walk-recovery rules R1, R2, R3 on a flag-free rooted rotation system (packet LL-T1)

Conventions (`review/plans/local-limit-design.md` §4.2): darts of an edge are exchanged by `edgeInv`; the
orientation is read from `tail` (forward darts), the root is the forward dart of `λ_n`; `phi d = rot⁻¹ (edgeInv d)`
is the next dart on the face on the left of `d`, and `rot⁻¹` is the clockwise neighbour at the origin.  The rules
read `rot`, `edgeInv`, `tail` and `root` only: no flags `missing`, no times.
-/

@[expose] public section

namespace BipolarBusemann

namespace Rule

open Classical in
/-- The first index `i ≥ 1` with `P i` (junk value `0` if there is none). -/
noncomputable def firstIdx (P : ℕ → Prop) : ℕ :=
  if h : ∃ i, 0 < i ∧ P i then Nat.find h else 0

theorem firstIdx_eq {P : ℕ → Prop} {i : ℕ} (h0 : 0 < i) (hi : P i)
    (hlt : ∀ j, 0 < j → j < i → ¬ P j) : firstIdx P = i := by
  classical
  have hex : ∃ i, 0 < i ∧ P i := ⟨i, h0, hi⟩
  unfold firstIdx
  rw [dif_pos hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨h0, hi⟩
  · by_contra hcon
    have := Nat.find_spec hex
    exact hlt _ this.1 (by omega) this.2

end Rule

namespace RFMapOn

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The face permutation `phi = rot⁻¹ ∘ edgeInv`: the next dart on the face on the left of `d`. -/
def phiPerm (A : RFMapOn D) : Equiv.Perm D := A.rot⁻¹ * A.edgeInv

theorem phiPerm_apply (A : RFMapOn D) (d : D) : A.phiPerm d = A.rot⁻¹ (A.edgeInv d) := rfl

end RFMapOn

namespace Rule

variable {D : Type} [Fintype D] [DecidableEq D]

open Classical in
/-- **R1.**  `east` iff the clockwise neighbour `phi (2e+1)` of the root `2e` is a reverse dart; otherwise the
face step `(-x, y)` where the face of `2e+1` has `y+1` reverse and `x+1` forward darts. -/
noncomputable def step (A : RFMapOn D) : Option Step :=
  if A.tail A.root = false then none
  else if A.tail (A.phiPerm (A.edgeInv A.root)) = false then some Step.east
  else
    let p := A.edgeInv A.root
    let nf := (Finset.univ.filter (fun d => A.phiPerm.SameCycle p d ∧ A.tail d = true)).card
    let nb := (Finset.univ.filter (fun d => A.phiPerm.SameCycle p d ∧ A.tail d = false)).card
    if nf = 0 ∨ nb = 0 then none else some (Step.face (nf - 1) (nb - 1))

/-- **R2.**  The root of the predecessor edge.  East: the first incoming dart met going counterclockwise
from the root.  Face step: the last forward dart of the face of `2e+1`. -/
noncomputable def pred (A : RFMapOn D) : Option D :=
  match step A with
  | some Step.east =>
      some (A.edgeInv ((⇑A.rot)^[firstIdx (fun i => A.tail ((⇑A.rot)^[i] A.root) = false)] A.root))
  | some (Step.face _ _) =>
      some ((⇑A.phiPerm)^[firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i] (A.edgeInv A.root)) = false) - 1]
        (A.edgeInv A.root))
  | none => none

/-- **R3.**  The root of the successor edge.  If `phi (2e)` is a reverse dart: the edge of the last reverse
dart of the run following `2e`.  Otherwise: the rightmost outgoing dart at the head (the last forward dart met
going clockwise from `2e+1`). -/
noncomputable def succ (A : RFMapOn D) : Option D :=
  if A.tail A.root = false then none
  else if A.tail (A.phiPerm A.root) = false then
    some (A.edgeInv ((⇑A.phiPerm)^[firstIdx (fun i => A.tail ((⇑A.phiPerm)^[i + 1] A.root) = true)] A.root))
  else
    some ((⇑A.rot⁻¹)^[firstIdx (fun i => A.tail ((⇑A.rot⁻¹)^[i] (A.edgeInv A.root)) = false) - 1]
      (A.edgeInv A.root))

end Rule

end BipolarBusemann

end
