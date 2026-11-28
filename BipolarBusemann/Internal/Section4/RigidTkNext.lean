module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkBasic
public import BipolarBusemann.Internal.Quadrant.BeadRestrictFR

/-!
# Rigidity toolkit (packet RigidTk), part 2: the stable first return `SideNext`

* `SideNext ζ D d y`: the stable first return to `D`-darts (the rotation of the infinite side map).
* `StageNext s D d y`: the same at one stage (`SideNext ζ D d y` is `∀ᶠ k, StageNext (stageN ζ k) D d y`).
* `stageNext_restrict`: at one stage, the first return to `D' ⊆ D` of the chain of first returns to `D`.
* `sideNext_restrict`: the late-stage version.  **Statement change.**  The probed form asked for a path
  `path` independent of `k` with `SideNext ζ D (path i) (path (i+1))`; that needs the intermediate first
  returns to `D` to stabilise, which does not follow from the stabilisation of the first return to `D'`
  (new `D \ D'` darts may keep being inserted at the same corner).  The provable form has the path chosen
  after the stage.
-/

@[expose] public section

namespace BipolarBusemann

/-- the first return of the stage rotation to the darts of `D` from `d` is `y` -/
def StageNext (s : KState) (D : Set ℕ) (d y : ℕ) : Prop :=
  ∃ m, 0 < m ∧ s.rotIter? m d = some y ∧
    y < 2 * s.E.length ∧ y / 2 ∈ D ∧
    ∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z →
      ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D)

/-- the stable first return of the stage rotation to the darts of `D` (the rotation of the infinite side map) -/
def SideNext (ζ : ℕ → Step) (D : Set ℕ) (d y : ℕ) : Prop :=
  ∀ᶠ k in Filter.atTop, ∃ m, 0 < m ∧ (stageN ζ k).rotIter? m d = some y ∧
    y < 2 * (stageN ζ k).E.length ∧ y / 2 ∈ D ∧
    ∀ j, 0 < j → j < m → ∀ z, (stageN ζ k).rotIter? j d = some z →
      ¬ (z < 2 * (stageN ζ k).E.length ∧ z / 2 ∈ D)

theorem sideNext_iff (ζ : ℕ → Step) (D : Set ℕ) (d y : ℕ) :
    SideNext ζ D d y ↔ ∀ᶠ k in Filter.atTop, StageNext (stageN ζ k) D d y := Iff.rfl

/-- the chain of first returns to `D` from `d` reaches the first return to `D' ⊆ D` -/
theorem stageNext_chain {s : KState} {D D' : Set ℕ} (h : D' ⊆ D) :
    ∀ (m d y : ℕ), 0 < m → s.rotIter? m d = some y → y < 2 * s.E.length → y / 2 ∈ D' →
      (∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D')) →
      ∃ n : ℕ, ∃ path : ℕ → ℕ, 0 < n ∧ path 0 = d ∧ path n = y ∧
        (∀ i < n, StageNext s D (path i) (path (i + 1))) ∧
        ∀ i, 0 < i → i < n → path i / 2 ∉ D' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d y hm hy hyl hyD hmin
    classical
    have hex : ∃ j, 0 < j ∧ ∃ z, s.rotIter? j d = some z ∧ z < 2 * s.E.length ∧ z / 2 ∈ D :=
      ⟨m, hm, y, hy, hyl, h hyD⟩
    let j0 := Nat.find hex
    obtain ⟨hj0, z0, hz0, hz0l, hz0D⟩ := Nat.find_spec hex
    have hj0m : j0 ≤ m := Nat.find_min' hex ⟨hm, y, hy, hyl, h hyD⟩
    have hnext : StageNext s D d z0 := by
      refine ⟨j0, hj0, hz0, hz0l, hz0D, ?_⟩
      intro j hj hjj z hz hzD
      exact Nat.find_min hex hjj ⟨hj, z, hz, hzD.1, hzD.2⟩
    by_cases hjm : j0 = m
    · have : z0 = y := by
        have h1 : s.rotIter? j0 d = some z0 := hz0
        rw [hjm, hy] at h1
        exact (Option.some.inj h1).symm
      refine ⟨1, fun i => if i = 0 then d else y, Nat.one_pos, by simp, by simp, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [← this] using hnext
      · intro i hi hi1; omega
    · have hjlt : j0 < m := lt_of_le_of_ne hj0m hjm
      have hz0D' : z0 / 2 ∉ D' := fun hD' => hmin j0 hj0 hjlt z0 hz0 ⟨hz0l, hD'⟩
      have hrest : s.rotIter? (m - j0) z0 = some y := by
        have := KState.rotIter_add s j0 (m - j0) d
        rw [Nat.add_sub_cancel' hj0m, hy, hz0] at this
        simpa using this.symm
      obtain ⟨n, path, hn, hp0, hpn, hstep, hmid⟩ := ih (m - j0) (by omega) z0 y (by omega) hrest hyl hyD
        (by
          intro j hj hjj z hz
          apply hmin (j0 + j) (by omega) (by omega) z
          rw [KState.rotIter_add, hz0]
          simpa using hz)
      refine ⟨n + 1, fun i => if i = 0 then d else path (i - 1), by omega, by simp, by simpa using hpn, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa [hp0] using hnext
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          simpa using hstep i' (by omega)
      · intro i hi hin
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        by_cases hi' : i' = 0
        · subst hi'; rw [hp0]; exact hz0D'
        · exact hmid i' (by omega) (by omega)

/-- **Restriction of the first return (one stage).**  The first return to `D' ⊆ D` from `d` is the end of
the chain of first returns to `D`. -/
theorem stageNext_restrict {s : KState} {D D' : Set ℕ} (h : D' ⊆ D) {d y : ℕ}
    (hy : StageNext s D' d y) :
    ∃ n : ℕ, ∃ path : ℕ → ℕ, 0 < n ∧ path 0 = d ∧ path n = y ∧
      (∀ i < n, StageNext s D (path i) (path (i + 1))) ∧
      ∀ i, 0 < i → i < n → path i / 2 ∉ D' := by
  obtain ⟨m, hm, hr, hyl, hyD, hmin⟩ := hy
  exact stageNext_chain h m d y hm hr hyl hyD hmin

/-- **Restriction of the first return (late stages).**  If the stable first return to `D'` from `d` is `y`
and `D' ⊆ D`, then at every late stage the first return to `D'` is the end of a chain of first returns to `D`
with no intermediate `D'`-dart.  (Statement change w.r.t. the probe: the chain is chosen after the stage;
see the module docstring.) -/
theorem sideNext_restrict {ζ : ℕ → Step} {D D' : Set ℕ} (h : D' ⊆ D) {d y : ℕ} (_hd : d / 2 ∈ D')
    (hy : SideNext ζ D' d y) : ∀ᶠ k in Filter.atTop, ∃ n : ℕ, ∃ path : ℕ → ℕ, 0 < n ∧ path 0 = d ∧ path n = y ∧
      (∀ i < n, StageNext (stageN ζ k) D (path i) (path (i + 1))) ∧
      ∀ i, 0 < i → i < n → path i / 2 ∉ D' :=
  hy.mono fun _ hk => stageNext_restrict h hk

end BipolarBusemann

end
