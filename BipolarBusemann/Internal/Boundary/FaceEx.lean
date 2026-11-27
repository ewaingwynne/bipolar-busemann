module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.FaceExTransport

/-!
# Lemma 2.13, submap: faces exist under `VertexExh` (packet IN5, FS-ex)

On `VertexExh ξ`, every edge `λ_t` has a face on its left and a face on its right
(`faceLeftOf ξ t` and `faceRightOf ξ t` are `some`).  More generally, `faceSidePlane_nonouter`:
if the dart of `λ_t` is off the outer cycle in some stage, the face exists and is read off that stage.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Ball

/-- A dart off the outer cycle of a stage has a face time in that stage. -/
theorem faceT_isSome_of_nonouter (ξ : ℤ → Step) (a : ℤ) (N : ℕ) {d : ℕ}
    (hdlt : d < 2 * (stage ξ a N).E.length) (hno : d ∉ (stage ξ a N).outerCycle) :
    ∃ j : ℕ, j ≤ N ∧ faceT ξ a N d = some (a + (j : ℤ)) := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart (good_stage ξ a N) hdlt hno
  obtain ⟨j, hjN, hF⟩ := faces_time (shiftSeq ξ a) N rl hrl
  have hid : faceIdOfDart (stage ξ a N) d = some (lamId (shiftSeq ξ a) j) :=
    faceIdOfDart_of_face (good_stage ξ a N) (facesShape_stageN _ _) hrl hdl hF.2.2.1
  refine ⟨j, hjN, ?_⟩
  unfold faceT
  rw [hid, Option.bind_some, edgeTime_lamId (shiftSeq ξ a) hjN]
  rfl

/-- FS-ex: on `VertexExh ξ`, both faces of every edge exist. -/
theorem faceSide_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (t : ℤ) (σ : Bool) :
    ∃ j : ℤ, faceSidePlane ξ t σ = some j := by
  obtain ⟨a₀, k₀, h1, h2, h3⟩ := hV t σ
  set i := (t - a₀).toNat with hi
  have hik : i ≤ k₀ := by omega
  have hti : t = a₀ + (i : ℤ) := by omega
  have hvt := vt_sideDart (shiftSeq ξ a₀) hik σ
  have hno : 2 * lamId (shiftSeq ξ a₀) i + (if σ then 1 else 0) ∉ (stage ξ a₀ k₀).outerCycle := by
    apply IntV.not_outer h3
    exact hvt
  have hlt : lamId (shiftSeq ξ a₀) i < (stage ξ a₀ k₀).E.length := lamId_lt_ext _ hik
  have hdlt : 2 * lamId (shiftSeq ξ a₀) i + (if σ then 1 else 0) < 2 * (stage ξ a₀ k₀).E.length := by
    split_ifs <;> omega
  obtain ⟨j, -, hj⟩ := faceT_isSome_of_nonouter ξ a₀ k₀ hdlt hno
  refine ⟨a₀ + (j : ℤ), ?_⟩
  rw [hti, faceSide_of_stage ξ a₀ k₀ i σ hlt hno, hj]

theorem faceLeftOf_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (t : ℤ) : ∃ j, faceLeftOf ξ t = some j :=
  faceSide_exists hV t false

theorem faceRightOf_exists {ξ : ℤ → Step} (hV : VertexExh ξ) (t : ℤ) : ∃ j, faceRightOf ξ t = some j :=
  faceSide_exists hV t true

end BipolarBusemann

end
