/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadFaceShape
public import BipolarBusemann.Internal.KMSW.KMap

/-!
# The face id of a dart in a reachable state (packet G78c, deliverable 3, part 3)

For a reachable state, the `phi`-cycles are pairwise disjoint (the external cycle and the recorded faces), so
`faceIdOfDart s d` is the id `lam` of the unique recorded face containing `d`, if there is one.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem mem_faceCycle {rl : List ℕ × List ℕ} {d : ℕ} :
    d ∈ KState.faceCycle rl ↔ (∃ a ∈ rl.1, d = 2 * a) ∨ (∃ b ∈ rl.2, d = 2 * b + 1) := by
  simp only [KState.faceCycle, List.mem_append, List.mem_map, List.mem_reverse]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

theorem faceCycle_mem_cycles {s : KState} {rl : List ℕ × List ℕ} (h : rl ∈ s.faces) :
    KState.faceCycle rl ∈ s.cycles := by
  simp only [KState.cycles, List.mem_cons, List.mem_map]
  exact Or.inr ⟨rl, h, rfl⟩

theorem faceCycle_lt {s : KState} (hs : Good s) {rl : List ℕ × List ℕ} (h : rl ∈ s.faces) {d : ℕ}
    (hd : d ∈ KState.faceCycle rl) : d < 2 * s.E.length :=
  CycPart.lt_of_cyc hs.perm (faceCycle_mem_cycles h) hd

theorem faceCycle_not_outer {s : KState} (hs : Good s) {rl : List ℕ × List ℕ} (h : rl ∈ s.faces) {d : ℕ}
    (hd : d ∈ KState.faceCycle rl) : d ∉ s.outerCycle := by
  intro ho
  have hnd := hs.perm.nodup_iff.mpr List.nodup_range
  simp only [KState.cycles, List.flatten_cons] at hnd
  have hdis := (List.nodup_append.mp hnd).2.2
  have : d ∈ (s.faces.map KState.faceCycle).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨rl, h, rfl⟩, hd⟩
  exact hdis d ho d this rfl

theorem faceCycle_getLast? {rl : List ℕ × List ℕ} {lam : ℕ} {T : List ℕ} (h : rl.2 = lam :: T) :
    (KState.faceCycle rl).getLast? = some (2 * lam + 1) := by
  unfold KState.faceCycle
  rw [h]
  simp [List.getLast?_append, List.reverse_cons]

theorem faceCycle_inj_lam {rl rl' : List ℕ × List ℕ} {lam lam' : ℕ} {T T' : List ℕ} (h : rl.2 = lam :: T)
    (h' : rl'.2 = lam' :: T') (hc : KState.faceCycle rl = KState.faceCycle rl') : lam = lam' := by
  have h1 := faceCycle_getLast? h
  have h2 := faceCycle_getLast? h'
  rw [hc, h2] at h1
  have := Option.some.inj h1
  omega

theorem faceCycle_eq_of_mem {s : KState} (hs : Good s) {rl rl' : List ℕ × List ℕ} (h : rl ∈ s.faces)
    (h' : rl' ∈ s.faces) {d : ℕ} (hd : d ∈ KState.faceCycle rl) (hd' : d ∈ KState.faceCycle rl') :
    KState.faceCycle rl = KState.faceCycle rl' :=
  CycPart.cyc_unique (hs.perm.nodup_iff.mpr List.nodup_range) (faceCycle_mem_cycles h)
    (faceCycle_mem_cycles h') hd hd'

/-- The id of a dart on a recorded face is the id `lam` of that face. -/
theorem faceIdOfDart_eq {s : KState} (hs : Good s) (hsh : FacesShape s) {rl : List ℕ × List ℕ}
    (h : rl ∈ s.faces) {lam : ℕ} {T : List ℕ} (hl : rl.2 = lam :: T) {d : ℕ}
    (hd : d ∈ KState.faceCycle rl) : faceIdOfDart s d = some lam := by
  have hsome : (s.faces.find? fun rl => decide (d ∈ KState.faceCycle rl)).isSome :=
    List.find?_isSome.mpr ⟨rl, h, by simpa using hd⟩
  obtain ⟨rl', hrl'⟩ := Option.isSome_iff_exists.mp hsome
  have hm := List.mem_of_find?_eq_some hrl'
  have hp := List.find?_some hrl'
  have hd' : d ∈ KState.faceCycle rl' := by simpa using hp
  obtain ⟨lam', T', hl', -⟩ := hsh rl' hm
  have hc := faceCycle_eq_of_mem hs h hm hd hd'
  have := faceCycle_inj_lam hl hl' hc
  unfold faceIdOfDart
  rw [hrl']
  simp [hl', this]

/-- A recorded face id of a dart comes from a recorded face containing the dart. -/
theorem faceIdOfDart_spec {s : KState} {d f : ℕ} (h : faceIdOfDart s d = some f) :
    ∃ rl ∈ s.faces, d ∈ KState.faceCycle rl ∧ rl.2.head? = some f := by
  unfold faceIdOfDart at h
  cases hfind : s.faces.find? (fun rl => decide (d ∈ KState.faceCycle rl)) with
  | none => rw [hfind] at h; simp at h
  | some rl' =>
    rw [hfind] at h
    exact ⟨rl', List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, by simpa using h⟩

end KState

end BipolarBusemann
