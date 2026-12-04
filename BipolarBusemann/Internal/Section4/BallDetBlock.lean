module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructFinal
public import BipolarBusemann.Internal.Section4.RigidTkNext

/-!
# `BallDet`, G2 at stage level: first returns along the block of an old dart (packet BALLDET-F)

For `T = stageN ζ n`, `S = stageN ζ (n + j)` and an old dart `d` with block `B` (`IsBlock T S d B`: the new-only
darts that the rotation of `S` inserts between `d` and its old successor `y₀ = T.leftNb d`), the rotation orbit of
`S` from `d` is `d, B[0], …, B[|B|-1], y₀`.  Hence, for every edge set `E`, the first return of the rotation of `S`
to the darts of `E` (`StageNext S E`) is read along this list:

* `stageNext_of_orbit`: the general statement along a rotation orbit;
* `IsBlock.next_first`, `IsBlock.next_old`: from the old dart `d`: the first `E`-dart of the block, or the old
  successor if the block has no `E`-dart;
* `IsBlock.next_in`, `IsBlock.next_exit`: from a dart of the block: the next `E`-dart of the block, or the old
  successor.

These are the rotation clauses (`hnext` of `restrPartIso_of_dartMap`) of the restriction of `S` to
`E = Old ∪ New'` at an attaching corner: old darts, then the first-return block of the piece.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- **First return along a rotation orbit.** -/
theorem stageNext_of_orbit {S : KState} (hS : Good S) {E : Set ℕ} {d : ℕ} (hd : d < 2 * S.E.length)
    {a b ya yb : ℕ} (hab : a < b) (ha : S.rotIter? a d = some ya) (hb : S.rotIter? b d = some yb)
    (hE : yb / 2 ∈ E)
    (hmin : ∀ c, a < c → c < b → ∀ z, S.rotIter? c d = some z → z / 2 ∉ E) :
    StageNext S E ya yb := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have hb' : S.rotIter? m ya = some yb := by
    rw [rotIter_add, ha] at hb
    simpa using hb
  refine ⟨m, by omega, hb', (Internal.Quadrant.rotIter_vt hS (a + m) d hd yb hb).1, hE, ?_⟩
  intro i hi him z hz hzE
  refine hmin (a + i) (by omega) (by omega) z ?_ hzE.2
  rw [rotIter_add, ha]
  simpa using hz

/-- From the old dart: the first `E`-dart of its block. -/
theorem IsBlock.next_first {T S : KState} (hS : Good S) {E : Set ℕ} {d : ℕ} (hd : d < 2 * S.E.length)
    {B : List ℕ} (h : IsBlock T S d B) {i : ℕ} (hi : i < B.length) (hE : B[i] / 2 ∈ E)
    (hmin : ∀ c (hc : c < i), B[c]'(by omega) / 2 ∉ E) : StageNext S E d B[i] := by
  refine stageNext_of_orbit hS hd (a := 0) (b := i + 1) (by omega) rfl (h.1 i hi).1 hE ?_
  intro c hc0 hci z hz
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have := (h.1 c' (by omega)).1
  rw [this] at hz
  rw [← Option.some.inj hz]
  exact hmin c' (by omega)

/-- From the old dart: its old successor, if the block has no `E`-dart. -/
theorem IsBlock.next_old {T S : KState} (hS : Good S) {E : Set ℕ} {d y₀ : ℕ} (hd : d < 2 * S.E.length)
    {B : List ℕ} (h : IsBlock T S d B) (hy : T.leftNb d = some y₀) (hE : y₀ / 2 ∈ E)
    (hmin : ∀ c (hc : c < B.length), B[c] / 2 ∉ E) : StageNext S E d y₀ := by
  refine stageNext_of_orbit hS hd (a := 0) (b := B.length + 1) (by omega) rfl (h.2.trans hy) hE ?_
  intro c hc0 hci z hz
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have := (h.1 c' (by omega)).1
  rw [this] at hz
  rw [← Option.some.inj hz]
  exact hmin c' (by omega)

/-- From a dart of the block: the next `E`-dart of the block. -/
theorem IsBlock.next_in {T S : KState} (hS : Good S) {E : Set ℕ} {d : ℕ} (hd : d < 2 * S.E.length)
    {B : List ℕ} (h : IsBlock T S d B) {i i' : ℕ} (hii : i < i') (hi' : i' < B.length) (hE : B[i'] / 2 ∈ E)
    (hmin : ∀ c (_ : i < c) (hc : c < i'), B[c]'(by omega) / 2 ∉ E) :
    StageNext S E (B[i]'(by omega)) B[i'] := by
  refine stageNext_of_orbit hS hd (a := i + 1) (b := i' + 1) (by omega) (h.1 i (by omega)).1
    (h.1 i' hi').1 hE ?_
  intro c hc0 hci z hz
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have := (h.1 c' (by omega)).1
  rw [this] at hz
  rw [← Option.some.inj hz]
  exact hmin c' (by omega) (by omega)

/-- From a dart of the block: the old successor of the corner, if no later dart of the block is an `E`-dart. -/
theorem IsBlock.next_exit {T S : KState} (hS : Good S) {E : Set ℕ} {d y₀ : ℕ} (hd : d < 2 * S.E.length)
    {B : List ℕ} (h : IsBlock T S d B) (hy : T.leftNb d = some y₀) (hE : y₀ / 2 ∈ E) {i : ℕ}
    (hi : i < B.length) (hmin : ∀ c (_ : i < c) (hc : c < B.length), B[c] / 2 ∉ E) :
    StageNext S E B[i] y₀ := by
  refine stageNext_of_orbit hS hd (a := i + 1) (b := B.length + 1) (by omega) (h.1 i hi).1
    (h.2.trans hy) hE ?_
  intro c hc0 hci z hz
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have := (h.1 c' (by omega)).1
  rw [this] at hz
  rw [← Option.some.inj hz]
  exact hmin c' (by omega) (by omega)

end KState

end BipolarBusemann

end
