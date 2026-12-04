module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructBlock
public import BipolarBusemann.Internal.Section4.PlaneRotAe

/-!
# Old and new darts cover the later stage (packet G-ST, cover)

`Cover T s S π`: every edge of `S` is an edge of `T` ("old") or the image under `π` of an edge of `s` ("new").
`embV_run_cover`: along the run `s = stageN (shiftN n ζ) j`, `S = stageN ζ (n + j)`, the embedding `EmbV` can be chosen with
`Cover`.  The new edges created by a step are read off the lists `UL` and the last face, which `Emb` relates.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open BipolarBusemann.Infrastructure.Walk

/-- every edge of `S` is old (an edge of `T`) or the image of an edge of `s` -/
def Cover (T s S : KState) (π : ℕ → ℕ) : Prop :=
  ∀ e < S.E.length, e < T.E.length ∨ ∃ w < s.E.length, π w = e

theorem Cover.init {T : KState} (π : ℕ → ℕ) : Cover T KState.init T π := fun e he => Or.inl he

theorem emb_last_face {s S : KState} {π ψ : ℕ → ℕ} (h : Emb s S π ψ) {A B : List (List ℕ × List ℕ)}
    {rl rl' : List ℕ × List ℕ} (hs : s.faces = A ++ [rl]) (hS : S.faces = B ++ [rl']) :
    rl' = mapFace π rl := by
  obtain ⟨F, hF⟩ := h.faces
  rw [hs, hS] at hF
  have : B ++ [rl'] = (F ++ A.map (mapFace π)) ++ [mapFace π rl] := by
    rw [hF]; simp [List.append_assoc]
  have := (List.append_inj' this rfl).2
  simpa using this

theorem Cover.step {T s S : KState} {π π' ψ' : ℕ → ℕ} (hs : Good s) (hS : Good S) (t : Step)
    (hC : Cover T s S π) (h' : Emb (s.step t) (S.step t) π' ψ') (hold : ∀ e < s.E.length, π' e = π e) :
    Cover T (s.step t) (S.step t) π' := by
  have hsle := step_E_length_le s hs.inv t
  have hSle := step_E_length_le S hS.inv t
  intro e he
  by_cases hold' : e < S.E.length
  · rcases hC e hold' with h1 | ⟨w, hw, hwe⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, by omega, by rw [hold w hw]; exact hwe⟩
  · right
    have hw' := (hs.step t).inv.wf
    cases t with
    | east =>
      have hUL := h'.ul
      obtain ⟨P, hP⟩ := hUL
      cases hUR : S.UR with
      | cons e0 R =>
        exfalso
        have := (stepEast_cons_edge hS.inv.wf hUR).2.2.1
        have h2 : (S.step Step.east).E.length = S.E.length := this
        omega
      | nil =>
        obtain ⟨hE, hUL2, -⟩ := stepEast_nil_fields S hUR
        have hlen : S.stepEast.E.length = S.E.length + 1 := by rw [hE]; simp
        have h3 : (S.step Step.east).E.length = S.E.length + 1 := hlen
        have he' : e = S.E.length := by omega
        have hne : (s.step Step.east).UL ≠ [] := hw'.ne
        have hSUL : (S.step Step.east).UL = S.UL ++ [S.E.length] := hUL2
        rw [hSUL] at hP
        have hl := congrArg List.getLast? hP
        rw [List.getLast?_concat, List.getLast?_append, List.getLast?_map,
          List.getLast?_eq_getLast_of_ne_nil hne] at hl
        simp at hl
        refine ⟨(s.step Step.east).UL.getLast hne, hw'.lt _ (by simp), ?_⟩
        rw [he']; exact hl.symm
    | face x y =>
      have hf := stepFace_faces S x y
      have hf2 := stepFace_faces s x y
      have hrl := emb_last_face h' hf2 hf
      have hlenE : (S.step (Step.face x y)).E.length = S.E.length + fm S x + 1 + y := face_len S x y
      have hmem : e ∈ ((List.range (fm S x)).map (fun i => S.E.length + i) ++ S.UL.drop (fj S x)) ++
          ((S.E.length + fm S x) :: (List.range y).map (fun i => S.E.length + fm S x + 1 + i)) := by
        have h3 : e < S.E.length + fm S x + 1 + y := by rw [← hlenE]; exact he
        rcases Nat.lt_or_ge e (S.E.length + fm S x) with h4 | h4
        · apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_map.mpr ⟨e - S.E.length, List.mem_range.mpr (by omega), by omega⟩
        · apply List.mem_append_right
          rcases Nat.eq_or_lt_of_le h4 with h5 | h5
          · rw [← h5]; exact List.mem_cons_self ..
          · apply List.mem_cons_of_mem
            exact List.mem_map.mpr ⟨e - S.E.length - fm S x - 1, List.mem_range.mpr (by omega), by omega⟩
      have hmem' := hmem
      change e ∈ (((List.range (fm S x)).map (fun i => S.E.length + i) ++ S.UL.drop (fj S x),
        (S.E.length + fm S x) :: (List.range y).map (fun i => S.E.length + fm S x + 1 + i)) :
          List ℕ × List ℕ).1 ++ (((List.range (fm S x)).map (fun i => S.E.length + i) ++
            S.UL.drop (fj S x), (S.E.length + fm S x) ::
              (List.range y).map (fun i => S.E.length + fm S x + 1 + i)) : List ℕ × List ℕ).2 at hmem'
      rw [hrl] at hmem'
      have hrlmem : ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
          (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) ∈
          (s.step (Step.face x y)).faces := by
        change _ ∈ (s.stepFace x y).faces
        rw [stepFace_faces]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have hfl := hw'.face_lt hrlmem
      change e ∈ (List.map π' ((List.range (fm s x)).map (fun i => s.E.length + i) ++
          s.UL.drop (fj s x))) ++ List.map π' ((s.E.length + fm s x) ::
            (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) at hmem'
      rcases List.mem_append.mp hmem' with h1 | h1
      · obtain ⟨w, hw, hwe⟩ := List.mem_map.mp h1
        exact ⟨w, hfl w (List.mem_append_left _ hw), hwe⟩
      · obtain ⟨w, hw, hwe⟩ := List.mem_map.mp h1
        exact ⟨w, hfl w (List.mem_append_right _ hw), hwe⟩

theorem pD_inj_of_einj {s : KState} {π : ℕ → ℕ}
    (hinj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e') {a b : ℕ}
    (ha : a < 2 * s.E.length) (hb : b < 2 * s.E.length) (h : pD π a = pD π b) : a = b := by
  have h2 := pD_mod π a
  have h3 := pD_mod π b
  have h4 : π (a / 2) = π (b / 2) := by rw [← pD_div π a, ← pD_div π b, h]
  have h5 := hinj _ _ (by omega) (by omega) h4
  rw [h] at h2
  omega

/-- the embedding of the whole run `s = stageN (shiftN n ζ) j ⊆ S = stageN ζ (n + j)` with the cover property -/
theorem embV_run_cover (ζ : ℕ → Step) (n : ℕ) :
    ∀ j, ∃ π ψ : ℕ → ℕ, EmbV (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ψ ∧
      Cover (stageN ζ n) (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π := by
  intro j
  induction j with
  | zero => exact ⟨_, _, EmbV.init (good_stageN ζ n), Cover.init _⟩
  | succ j ih =>
    obtain ⟨π, ψ, hE, hC⟩ := ih
    have hs := good_stageN (shiftN n ζ) j
    have hS := good_stageN ζ (n + j)
    obtain ⟨π', ψ', hE', hold⟩ := EmbV.step hs hS hE (shiftN n ζ j)
    have e1 : stageN ζ (n + (j + 1)) = (stageN ζ (n + j)).step (shiftN n ζ j) := rfl
    refine ⟨π', ψ', ?_, ?_⟩
    · rw [e1]; exact hE'
    · rw [e1]; exact Cover.step hs hS _ hC hE'.emb hold

end KState

end BipolarBusemann

end
