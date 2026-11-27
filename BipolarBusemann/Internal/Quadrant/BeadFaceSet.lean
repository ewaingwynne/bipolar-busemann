/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadFacePersist
public import BipolarBusemann.Internal.Quadrant.BeadLinkIdx
public import BipolarBusemann.Frozen.Infinite.SideEdgesHalf

/-!
# The face set of the first bead (packet G78c, deliverable 4)

Let `m + 1` be an `A ∩ B` time and `P = UL_m ∪ LR_m` (the edges of the two boundary paths of the bead).  Then
`SideEdgesHalf ζ P true = {e | e < m + 1}`: the closed left side of the boundary path consists of exactly the
edges of the stage `m`.

The inclusion `⊆` uses that dual adjacency from an inner face of the stage `m` never leaves the faces of the
stage `m` (face persistence).  For `⊇`, every inner face of the stage `m` is reached by induction on its id: the
face created at a step glues along an edge `a` (of its right boundary); either `a ∈ LR_m` (the face is a seed),
or the other side of `a` is an inner face with a smaller id.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

section

variable {ζ : ℕ → Step} {m : ℕ}

theorem outer_mem_of_nil {s : KState} (hUR : s.UR = []) (hLL : s.LL = []) {d : ℕ} :
    d ∈ s.outerCycle ↔ (∃ a ∈ s.UL, d = 2 * a) ∨ (∃ a ∈ s.LR, d = 2 * a + 1) := by
  simp only [KState.outerCycle, hUR, hLL, List.map_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_reverse, List.reverse_nil]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr ⟨a, ha, h.symm⟩
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr ⟨a, ha, h.symm⟩

theorem exists_face_of_not_outer {s : KState} (hs : KState.Good s) {d : ℕ} (hd : d < 2 * s.E.length)
    (ho : d ∉ s.outerCycle) : ∃ rl ∈ s.faces, d ∈ KState.faceCycle rl := by
  obtain ⟨l, hl, hdl⟩ := CycPart.exists_cyc hs.perm hd
  simp only [KState.cycles, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨rl, hrl, rfl⟩
  · exact absurd hdl ho
  · exact ⟨rl, hrl, hdl⟩

/-- The ids of the recorded faces of the stage `m`. -/
def StageFace (ζ : ℕ → Step) (m f : ℕ) : Prop :=
  ∃ rl ∈ (stageN ζ m).faces, ∃ T, rl.2 = f :: T

theorem stageFace_lt (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) {f : ℕ}
    (h : StageFace ζ m f) : f < m + 1 := by
  obtain ⟨rl, hrl, T, hT⟩ := h
  obtain ⟨lam, T', h1, -, -, -, h5⟩ := KState.facesShape_stageN ζ m rl hrl
  rw [hT] at h1
  have := (List.cons.inj h1).1
  rw [E_length_at_cut hL hA] at h5
  omega

theorem stageFace_of_faceId {f d : ℕ} (h : faceIdOfDart (stageN ζ m) d = some f) : StageFace ζ m f := by
  obtain ⟨rl, hrl, -, hhd⟩ := KState.faceIdOfDart_spec h
  refine ⟨rl, hrl, rl.2.tail, ?_⟩
  cases h2 : rl.2 with
  | nil => rw [h2] at hhd; simp at hhd
  | cons a T => rw [h2] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
  {P : Set ℕ} (hP : ∀ e, e ∈ P ↔ e ∈ (stageN ζ m).UL ∨ e ∈ (stageN ζ m).LR)

include hL hA hB hP

theorem leftFaces_stageFace {f : ℕ} (hf : f ∈ LeftFacesHalf ζ P) : StageFace ζ m f := by
  obtain ⟨e, he, f₀, hf₀, hr⟩ := hf
  have hw := (KState.good_stageN ζ m).inv.wf
  have hE := E_length_at_cut hL hA
  have hem : e < m + 1 := by
    rcases (hP e).mp he with h | h
    · have := hw.lt e (by simp [h]); omega
    · have := hw.lt e (by simp [h]); omega
  rw [faceSide_old hL hA hB hem] at hf₀
  have h0 : StageFace ζ m f₀ := stageFace_of_faceId (by simpa using hf₀)
  induction hr with
  | refl => exact h0
  | tail _ hstep ih =>
    rename_i b c
    rcases hstep with ⟨e', -, hb, hc⟩ | ⟨e', -, hc, hb⟩
    · have he' : e' < m + 1 := by
        by_contra hlt
        have := faceSide_new hL hA hB (by omega) false hb
        have := stageFace_lt hL hA ih
        omega
      rw [faceSide_old hL hA hB he'] at hc
      exact stageFace_of_faceId (by simpa using hc)
    · have he' : e' < m + 1 := by
        by_contra hlt
        have := faceSide_new hL hA hB (by omega) true hb
        have := stageFace_lt hL hA ih
        omega
      rw [faceSide_old hL hA hB he'] at hc
      exact stageFace_of_faceId (by simpa using hc)

theorem stageFace_leftFaces {n : ℕ} (hn : StageFace ζ m n) : n ∈ LeftFacesHalf ζ P := by
  have hs := KState.good_stageN ζ m
  have hsh := KState.facesShape_stageN ζ m
  have hw := hs.inv.wf
  obtain ⟨-, hUR, hLL, -⟩ := lemma_3_8_second hL hA
  have hE := E_length_at_cut hL hA
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨rl, hrl, T, hT⟩ := hn
    obtain ⟨n, T', h1, h2, h3, h4, h5⟩ := hsh rl hrl
    rw [hT] at h1
    obtain ⟨rfl, -⟩ := List.cons.inj h1
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h3
    have han := h4 a ha
    have hcyc : 2 * a ∈ KState.faceCycle rl := KState.mem_faceCycle.mpr (Or.inl ⟨a, ha, rfl⟩)
    have hfid := KState.faceIdOfDart_eq hs hsh hrl hT hcyc
    have ha2 : a < m + 1 := by omega
    have hside : faceSideHalf ζ a false = some n := by
      rw [faceSide_old hL hA hB ha2]; simpa using hfid
    by_cases haLR : a ∈ (stageN ζ m).LR
    · exact ⟨a, (hP a).mpr (Or.inr haLR), n, hside, Relation.ReflTransGen.refl⟩
    · have haUL : a ∉ (stageN ζ m).UL := by
        intro hu
        exact KState.faceCycle_not_outer hs hrl hcyc
          ((outer_mem_of_nil hUR hLL).mpr (Or.inl ⟨a, hu, rfl⟩))
      have hno : 2 * a + 1 ∉ (stageN ζ m).outerCycle := by
        rw [outer_mem_of_nil hUR hLL]
        rintro (⟨a', -, h⟩ | ⟨a', ha', h⟩)
        · omega
        · exact haLR (by have : a = a' := by omega
                         rw [this]; exact ha')
      obtain ⟨rj, hrj, hcj⟩ := exists_face_of_not_outer hs (by omega) hno
      obtain ⟨lj, Tj, hj1, hj2, -, -, -⟩ := hsh rj hrj
      have hfj := KState.faceIdOfDart_eq hs hsh hrj hj1 hcj
      have haj : a ∈ rj.2 := by
        rcases KState.mem_faceCycle.mp hcj with ⟨a', -, h⟩ | ⟨b, hb, h⟩
        · omega
        · have : a = b := by omega
          rw [this]; exact hb
      have hlj : lj < n := by
        rw [hj1] at haj
        rcases List.mem_cons.mp haj with h | h
        · omega
        · have := hj2 a h; omega
      obtain ⟨e0, he0, f₀, hf₀, hr⟩ := ih lj hlj ⟨rj, hrj, Tj, hj1⟩
      refine ⟨e0, he0, f₀, hf₀, Relation.ReflTransGen.tail hr (Or.inr ⟨a, ?_, hside, ?_⟩)⟩
      · rw [hP]; rintro (h | h)
        · exact haUL h
        · exact haLR h
      · rw [faceSide_old hL hA hB ha2]; simpa using hfj

theorem sideEdges_eq_lt : SideEdgesHalf ζ P true = {e | e < m + 1} := by
  have hs := KState.good_stageN ζ m
  have hsh := KState.facesShape_stageN ζ m
  have hw := hs.inv.wf
  obtain ⟨-, hUR, hLL, -⟩ := lemma_3_8_second hL hA
  have hE := E_length_at_cut hL hA
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (he | ⟨f, hf, h⟩)
    · rcases (hP e).mp he with h | h
      · have := hw.lt e (by simp [h]); omega
      · have := hw.lt e (by simp [h]); omega
    · simp only [ite_true] at hf
      have hsf := leftFaces_stageFace hL hA hB hP hf
      have hlt := stageFace_lt hL hA hsf
      by_contra hne
      rcases h with h | h
      · have := faceSide_new hL hA hB (by omega) false h; omega
      · have := faceSide_new hL hA hB (by omega) true h; omega
  · intro he
    by_cases heP : e ∈ P
    · exact Or.inl heP
    · right
      have haUL : e ∉ (stageN ζ m).UL := fun h => heP ((hP e).mpr (Or.inl h))
      have hno : 2 * e ∉ (stageN ζ m).outerCycle := by
        rw [outer_mem_of_nil hUR hLL]
        rintro (⟨a', ha', h⟩ | ⟨a', -, h⟩)
        · exact haUL (by have : e = a' := by omega
                         rw [this]; exact ha')
        · omega
      obtain ⟨rl, hrl, hc⟩ := exists_face_of_not_outer hs (by omega) hno
      obtain ⟨lam, T, h1, -⟩ := hsh rl hrl
      have hfid := KState.faceIdOfDart_eq hs hsh hrl h1 hc
      refine ⟨lam, ?_, Or.inl ?_⟩
      · exact stageFace_leftFaces hL hA hB hP ⟨rl, hrl, T, h1⟩
      · rw [faceSide_old hL hA hB he]; simpa using hfid

end

end BipolarBusemann.Internal.Quadrant

end
