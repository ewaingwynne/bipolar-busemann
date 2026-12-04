module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeodSector

/-!
# Rigidity core (packet RIGID-CORE), round 2, geodesic part 3: the closed side is closed off the geodesic

`side_vertex_closed`: at a frozen vertex `v` of a stage that carries no dart of an edge of the path `P`, if
one dart at `v` belongs to the closed side `SideEdgesHalf ζ P side`, then every dart at `v` does.  (The faces
around `v` are joined across edges off `P`; the external corner, if `v` is a boundary vertex, cuts the cyclic
sequence of wedges only once: `sector_free` applied to the full turn around `v`.)

This is the local input of the distance exchange (a directed path of `M_{0,∞}` can leave the closed side of
`P_m` only at a vertex of `P_m`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- **The closed side is closed at the vertices off the path.** -/
theorem side_vertex_closed {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {K v : ℕ} {P : Set ℕ}
    {side : Bool} (hfz : p41Fz (stageN ζ K) v)
    (hP : ∀ E, E < 2 * (stageN ζ K).E.length → (stageN ζ K).vt E = v → E / 2 ∉ P)
    {d0 : ℕ} (hd0 : d0 < 2 * (stageN ζ K).E.length) (hv0 : (stageN ζ K).vt d0 = v)
    (hD0 : d0 / 2 ∈ SideEdgesHalf ζ P side) :
    ∀ E, E < 2 * (stageN ζ K).E.length → (stageN ζ K).vt E = v → E / 2 ∈ SideEdgesHalf ζ P side := by
  have hs := good_stageN ζ K
  set S : Set ℕ := (if side then LeftFacesHalf ζ P else RightFacesHalf ζ P) with hS
  have hadj : ∀ f f', f ∈ S → (FaceAdjHalf ζ P f f' ∨ FaceAdjHalf ζ P f' f) → f' ∈ S := by
    intro f f' hf h
    rw [hS] at hf ⊢
    cases side
    · exact rc_rightFaces_of_adj hf h
    · exact rc_leftFaces_of_adj hf h
  have hU := outer_unique_of_frozen hR hfz
  set R := (kmapCM (stageN ζ K) hs).rot with hRd
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨d0, hd0⟩ with hA
  -- a recorded face of `S` next to `d0`
  obtain ⟨f, hfS, hside⟩ : ∃ f ∈ S, faceSideHalf ζ (d0 / 2) false = some f ∨
      faceSideHalf ζ (d0 / 2) true = some f := by
    rcases hD0 with h | h
    · exact absurd h (hP d0 hd0 hv0)
    · exact h
  have hx : ∃ x, (x = d0 ∨ x = d0 ^^^ 1) ∧
      faceSideHalf ζ (x / 2) (decide (x % 2 = 1)) = some f := by
    rcases Nat.even_or_odd' d0 with ⟨c, hc | hc⟩
    · have e1 : ¬ (2 * c % 2 = 1) := by omega
      have e2 : (2 * c + 1) % 2 = 1 := by omega
      rcases hside with h | h
      · exact ⟨d0, Or.inl rfl, by rw [hc] at h ⊢; simpa [e1] using h⟩
      · refine ⟨d0 ^^^ 1, Or.inr rfl, ?_⟩
        rw [xor1_div]
        rw [hc] at h ⊢
        rw [xor1_even]
        simpa [e2] using h
    · have e1 : ¬ (2 * c % 2 = 1) := by omega
      have e2 : (2 * c + 1) % 2 = 1 := by omega
      rcases hside with h | h
      · refine ⟨d0 ^^^ 1, Or.inr rfl, ?_⟩
        rw [xor1_div]
        rw [hc] at h ⊢
        rw [xor1_odd]
        simpa [e1] using h
      · exact ⟨d0, Or.inl rfl, by rw [hc] at h ⊢; simpa [e2] using h⟩
  obtain ⟨x, hx0, hxf⟩ := hx
  have hxlt : x < 2 * (stageN ζ K).E.length := by
    rcases hx0 with rfl | rfl
    · exact hd0
    · exact xor1_lt hd0
  have hxend : (stageN ζ K).vt x = v ∨ (stageN ζ K).en x = v := by
    rcases hx0 with rfl | rfl
    · exact Or.inl hv0
    · exact Or.inr ((en_xor_one_eq_vt _ _).trans hv0)
  have hxno : x ∉ (stageN ζ K).outerCycle := by
    intro ho
    obtain ⟨hodd, hnone⟩ := outer_frozen_odd hfz ho hxend
    simp only [hodd, decide_true] at hxf
    rw [hnone] at hxf
    exact absurd hxf (by simp)
  obtain ⟨f'', hf''⟩ := faceId_of_not_outer hxlt hxno
  have hff : f'' = f := Option.some.inj ((sliceFaceSide_of_stage_dart hf'').symm.trans hxf)
  subst hff
  have hxP : x / 2 ∉ P := by
    rcases hx0 with rfl | rfl
    · exact hP _ hd0 hv0
    · rw [xor1_div]; exact hP _ hd0 hv0
  have hseed1 : ∀ g, faceIdOfDart (stageN ζ K) x = some g → g ∈ S := by
    intro g hg
    rw [hf''] at hg
    rw [← Option.some.inj hg]; exact hfS
  have hseed2 : ∀ g, faceIdOfDart (stageN ζ K) (x ^^^ 1) = some g → g ∈ S :=
    fun g hg => hadj _ _ hfS (adj_of_darts hf'' hg hxP)
  have hseedA : ∀ g, faceIdOfDart (stageN ζ K) A.1 = some g → g ∈ S := by
    rcases hx0 with rfl | rfl
    · exact hseed1
    · intro g hg
      refine hseed2 g ?_
      rw [xor1_xor1]; exact hg
  have hseedT : ∀ g, faceIdOfDart (stageN ζ K) (A.1 ^^^ 1) = some g → g ∈ S := by
    rcases hx0 with rfl | rfl
    · exact hseed2
    · exact hseed1
  obtain ⟨n, hn0, hnA, hmin⟩ := exists_min_pow R (Equiv.Perm.SameCycle.refl R A)
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = v := fun j => (vt_rot_pow hs A j).trans hv0
  have hsides := sector_free hadj hfz hU A A hv0 hnA hmin
    (fun j _ _ => hP _ ((R ^ j) A).2 (hvj j)) hseedA hseedT
  have hper : ∀ k, (R ^ (n * k)) A = A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n * (k + 1) = n + n * k by ring, pow_add, Equiv.Perm.mul_apply, ih, hnA]
  intro E hE hvE
  obtain ⟨i, hi⟩ := ((hs.vt_eq_iff (x := A) (y := ⟨E, hE⟩)).1 (hv0.trans hvE.symm)).exists_nat_pow_eq
  have hi' : (R ^ (i % n)) A = ⟨E, hE⟩ := by
    have h1 : (R ^ i) A = (R ^ (i % n)) ((R ^ (n * (i / n))) A) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; exact (Nat.mod_add_div i n).symm
    rw [← hi, h1, hper]
  have hjn : i % n < n := Nat.mod_lt _ hn0
  rcases Nat.eq_zero_or_pos (i % n) with h0 | hpos
  · rw [h0] at hi'
    have : E = d0 := by
      have := congrArg Fin.val hi'
      simpa using this.symm
    rw [this]; exact hD0
  · have hEeq : ((R ^ (i % n)) A).1 = E := congrArg Fin.val hi'
    have hsd := hsides (i % n) hpos hjn
    rw [hEeq] at hsd
    by_cases ho : E ∈ (stageN ζ K).outerCycle
    · obtain ⟨hodd, -⟩ := outer_frozen_odd hfz ho (Or.inl hvE)
      have hno' : (E ^^^ 1) ∉ (stageN ζ K).outerCycle := by
        intro ho'
        obtain ⟨hodd', -⟩ := outer_frozen_odd hfz ho' (Or.inr ((en_xor_one_eq_vt _ _).trans hvE))
        rcases Nat.even_or_odd' E with ⟨c, rfl | rfl⟩
        · omega
        · rw [xor1_odd] at hodd'; omega
      obtain ⟨g, hg⟩ := faceId_of_not_outer (xor1_lt hE) hno'
      have h1 := sliceFaceSide_of_stage_dart hg
      rw [xor1_div] at h1
      have hgS := hsd _ _ h1
      refine Or.inr ⟨g, hgS, ?_⟩
      cases hb : decide ((E ^^^ 1) % 2 = 1)
      · rw [hb] at h1; exact Or.inl h1
      · rw [hb] at h1; exact Or.inr h1
    · obtain ⟨g, hg⟩ := faceId_of_not_outer hE ho
      have h1 := sliceFaceSide_of_stage_dart hg
      have hgS := hsd _ _ h1
      refine Or.inr ⟨g, hgS, ?_⟩
      cases hb : decide (E % 2 = 1)
      · rw [hb] at h1; exact Or.inl h1
      · rw [hb] at h1; exact Or.inr h1

end BipolarBusemann.Internal.Section4

end
