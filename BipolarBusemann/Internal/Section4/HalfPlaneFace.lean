module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneVertex
public import BipolarBusemann.Internal.Boundary.TDStage
public import BipolarBusemann.Internal.Transport.RuleR1
public import BipolarBusemann.Internal.Boundary.TD
public import BipolarBusemann.Internal.Boundary.TimesEmb
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Frozen.Infinite.faceSideHalf
public import BipolarBusemann.Frozen.Infinite.faceSidePlane

/-!
# Half-plane dictionary: the faces, at the level of stages (packet BH1)

For `ζ' (δ + n) = ζ n` and every `K`, the face on a side of the edge `λ_k` of the stage `m_{n,n+K}` is the
face of `m_{a,n+K}` (`a = n - δ`) on the same side whenever the latter is created at a time `> n`
(`faceIdx_embed`).  The time of a face is its `faceIdx` (the index of its new active edge).
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

/-- The dart of the edge `λ_k`: forward for `σ = false`, backward for `σ = true`. -/
def lamDart (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : ℕ := 2 * lamId ζ k + if σ then 1 else 0

theorem lamDart_mem_faceCycle {rl : List ℕ × List ℕ} {e : ℕ} {σ : Bool} :
    2 * e + (if σ then 1 else 0) ∈ faceCycle rl ↔
      (σ = false ∧ e ∈ rl.1) ∨ (σ = true ∧ e ∈ rl.2) := by
  rw [mem_faceCycle]
  cases σ
  · simp only [Bool.false_eq_true, if_false, add_zero, false_and, or_false, true_and]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
      · have : e = a := by omega
        rwa [this]
      · omega
    · intro h; exact Or.inl ⟨e, h, rfl⟩
  · simp only [ite_true, Bool.true_eq_false, false_and, false_or, true_and]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
      · omega
      · have : e = b := by omega
        rwa [this]
    · intro h; exact Or.inr ⟨e, h, rfl⟩

theorem face_fwd {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {K k i : ℕ} (hk : k ≤ K)
    (σ : Bool) (h : faceIdx ζ K (lamDart ζ k σ) = some i) :
    faceIdx ζ' (δ + K) (lamDart ζ' (δ + k) σ) = some (δ + i) := by
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run δ hζ K
  obtain ⟨rl, hrl, hd, hiK, hF⟩ := faceIdx_spec h
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π rl ∈ (stageN ζ' (δ + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  obtain ⟨T, hT⟩ : ∃ T, rl.2 = lamId ζ i :: T := by
    have := hF.2.2.1
    cases h2 : rl.2 with
    | nil => rw [h2] at this; simp at this
    | cons a T =>
      rw [h2] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨T, by rw [this]⟩
  have hπk := hlam k hk
  have hd' : lamDart ζ' (δ + k) σ ∈ faceCycle (mapFace π rl) := by
    unfold lamDart at hd ⊢
    rw [← hπk]
    rw [lamDart_mem_faceCycle] at hd ⊢
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, List.mem_map.mpr ⟨_, h2, rfl⟩⟩
    · exact Or.inr ⟨h1, List.mem_map.mpr ⟨_, h2, rfl⟩⟩
  have hid : faceIdOfDart (stageN ζ' (δ + K)) (lamDart ζ' (δ + k) σ) = some (lamId ζ' (δ + i)) := by
    rw [← hlam i hiK]
    exact faceIdOfDart_eq hS (facesShape_stageN ζ' (δ + K)) hrl'
      (lam := π (lamId ζ i)) (T := T.map π) (by simp [mapFace, hT]) hd'
  unfold faceIdx
  rw [hid]
  simp only [Option.bind_some]
  exact edgeTime_lamId ζ' (by omega)

theorem face_bwd {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {K k j' : ℕ} (hk : k ≤ K)
    (σ : Bool) (hδ : δ < j') (h : faceIdx ζ' (δ + K) (lamDart ζ' (δ + k) σ) = some j') :
    faceIdx ζ K (lamDart ζ k σ) = some (j' - δ) := by
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run δ hζ K
  obtain ⟨rl'', hrl'', hd'', hjK, hF''⟩ := faceIdx_spec h
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  obtain ⟨hj1, ⟨x, y, hxy⟩, hhead'', -, -⟩ := hF''
  obtain ⟨i, rfl⟩ : ∃ i, j' = δ + i := ⟨j' - δ, by omega⟩
  have hiK : i ≤ K := by omega
  have hi1 : 1 ≤ i := by omega
  have hzi : ζ (i - 1) = Step.face x y := by
    rw [← hζ (i - 1)]
    have : δ + (i - 1) = δ + i - 1 := by omega
    rw [this]; exact hxy
  obtain ⟨rl, hrl, hhead, -, -, -⟩ := rl_faceAt_stageN ζ hzi K (by omega)
  have hi' : i - 1 + 1 = i := by omega
  rw [hi'] at hhead
  obtain ⟨T, hT⟩ : ∃ T, rl.2 = lamId ζ i :: T := by
    cases h2 : rl.2 with
    | nil => rw [h2] at hhead; simp at hhead
    | cons a T =>
      rw [h2] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨T, by rw [hhead]⟩
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π rl ∈ (stageN ζ' (δ + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have hπi := hlam i hiK
  obtain ⟨T'', hT''⟩ : ∃ T, rl''.2 = lamId ζ' (δ + i) :: T := by
    cases h2 : rl''.2 with
    | nil => rw [h2] at hhead''; simp at hhead''
    | cons a T =>
      rw [h2] at hhead''
      simp only [List.head?_cons, Option.some.injEq] at hhead''
      exact ⟨T, by rw [hhead'']⟩
  have hT' : (mapFace π rl).2 = lamId ζ' (δ + i) :: T.map π := by
    rw [← hπi]; simp [mapFace, hT]
  -- the two faces have the same cycle
  have hc : faceCycle rl'' = faceCycle (mapFace π rl) := by
    have e1 := faceCycle_getLast? hT''
    have e2 := faceCycle_getLast? hT'
    exact faceCycle_eq_of_mem hS hrl'' hrl' (List.mem_of_getLast? e1) (List.mem_of_getLast? e2)
  rw [hc] at hd''
  -- the dart lies on the face of the smaller stage
  have hd : lamDart ζ k σ ∈ faceCycle rl := by
    unfold lamDart at hd'' ⊢
    rw [lamDart_mem_faceCycle] at hd'' ⊢
    have hwf := hs.inv.wf
    have hlt := hwf.face_lt hrl
    have hlamk := KState.lamId_lt ζ k
    have hlamk' : lamId ζ k < (stageN ζ K).E.length :=
      lt_of_lt_of_le hlamk (KState.stageN_E_mono ζ hk)
    rcases hd'' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha, haπ⟩ := List.mem_map.mp h2
      have : a = lamId ζ k := hV.einj a _ (hlt a (by simp [ha])) hlamk' (by rw [haπ, hlam k hk])
      exact Or.inl ⟨h1, this ▸ ha⟩
    · obtain ⟨a, ha, haπ⟩ := List.mem_map.mp h2
      have : a = lamId ζ k := hV.einj a _ (hlt a (by simp [ha])) hlamk' (by rw [haπ, hlam k hk])
      exact Or.inr ⟨h1, this ▸ ha⟩
  have hid : faceIdOfDart (stageN ζ K) (lamDart ζ k σ) = some (lamId ζ i) :=
    faceIdOfDart_eq hs (facesShape_stageN ζ K) hrl hT hd
  unfold faceIdx
  rw [hid]
  simp only [Option.bind_some]
  rw [edgeTime_lamId ζ hiK]
  congr 1
  omega

theorem faceSideHalf_to_plane (ξ : ℤ → Step) (n : ℤ) (k : ℕ) (right : Bool) {f : ℕ}
    (hL : faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right = some f) :
    ∃ i : ℕ, 1 ≤ i ∧ f = lamId (shiftSeq ξ n) i ∧ faceSidePlane ξ (n + k) right = some (n + i) := by
  have hev : ∀ᶠ K in atTop, faceIdOfDart (stageN (shiftSeq ξ n) K)
      (lamDart (shiftSeq ξ n) k right) = some f := eventually_of_evLim_eq_some hL
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp hev
  set K0 := max K1 k with hK0
  have h0 := hK1 K0 (le_max_left _ _)
  obtain ⟨rl, hrl, hdl, hhd⟩ := faceIdOfDart_spec h0
  obtain ⟨i, hiK, hi1, -, hhead, -, -⟩ := faces_time (shiftSeq ξ n) K0 rl hrl
  have hfi : f = lamId (shiftSeq ξ n) i := by
    rw [hhd] at hhead; exact Option.some.inj hhead
  refine ⟨i, hi1, hfi, ?_⟩
  rw [faceSidePlane_eq]
  apply evLimBot_of_eventually
  filter_upwards [eventually_le_atBot n] with a ha
  rw [if_pos (by omega)]
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨(n - a).toNat + K0, fun K' hK' => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, K' = (n - a).toNat + K := ⟨K' - (n - a).toNat, by omega⟩
  have hK : K0 ≤ K := by omega
  have hkK : k ≤ K := le_trans (le_max_right _ _) hK
  have hid := hK1 K (le_trans (le_max_left _ _) hK)
  have hfx : faceIdx (shiftSeq ξ n) K (lamDart (shiftSeq ξ n) k right) = some i := by
    unfold faceIdx
    rw [hid, hfi]
    simp only [Option.bind_some]
    exact edgeTime_lamId _ (le_trans hiK hK)
  have hf2 := face_fwd (ζ := shiftSeq ξ n) (ζ' := shiftSeq ξ a) (n - a).toNat
    (fun m => shiftSeq_shift ξ ha m) hkK right hfx
  rw [faceT_eq]
  have hsd : sideDart ξ a (n + k) right = lamDart (shiftSeq ξ a) ((n - a).toNat + k) right := by
    unfold sideDart lamDart
    congr 3
    omega
  rw [hsd, hf2]
  show (some (a + (((n - a).toNat + i : ℕ) : ℤ)) : Option ℤ) = some (n + (i : ℤ))
  congr 1
  omega

theorem faceSidePlane_to_half (ξ : ℤ → Step) (n : ℤ) (k : ℕ) (right : Bool) {j : ℤ}
    (hP : faceSidePlane ξ (n + k) right = some j) (hnj : n < j) :
    faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right =
      some (lamId (shiftSeq ξ n) (j - n).toNat) := by
  have hev := faceSide_eventually hP
  obtain ⟨a, ⟨hat, hK⟩, han⟩ := (hev.and (eventually_le_atBot n)).exists
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp hK
  unfold faceSideHalf
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨max K1 k, fun K hK' => ?_⟩
  have hkK : k ≤ K := le_trans (le_max_right _ _) hK'
  have h1 := hK1 ((n - a).toNat + K) (by have := le_max_left K1 k; omega)
  rw [faceT_eq] at h1
  have hsd : sideDart ξ a (n + k) right = lamDart (shiftSeq ξ a) ((n - a).toNat + k) right := by
    unfold sideDart lamDart
    congr 3
    omega
  rw [hsd] at h1
  obtain ⟨j', hj', hj'a⟩ : ∃ j' : ℕ, faceIdx (shiftSeq ξ a) ((n - a).toNat + K)
      (lamDart (shiftSeq ξ a) ((n - a).toNat + k) right) = some j' ∧ a + (j' : ℤ) = j := by
    cases hq : faceIdx (shiftSeq ξ a) ((n - a).toNat + K)
        (lamDart (shiftSeq ξ a) ((n - a).toNat + k) right) with
    | none => rw [hq] at h1; simp at h1
    | some j' =>
      rw [hq] at h1
      exact ⟨j', rfl, Option.some.inj h1⟩
  have hδ : (n - a).toNat < j' := by omega
  have h2 := face_bwd (ζ := shiftSeq ξ n) (ζ' := shiftSeq ξ a) (n - a).toNat
    (fun m => shiftSeq_shift ξ han m) hkK right hδ hj'
  unfold faceIdx at h2
  obtain ⟨f', hf', hf'2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨-, hlam⟩ := edgeTime_some _ hf'2
  have hjn : j' - (n - a).toNat = (j - n).toNat := by omega
  rw [hjn] at hlam
  show faceIdOfDart (stageN (shiftSeq ξ n) K) (lamDart (shiftSeq ξ n) k right) = _
  rw [hf', hlam]

/-- **The face dictionary.**  The face on a side of the edge `λ_k` of the half-plane map `M_{n,∞}` is the face
of the plane on the same side of `λ_{n+k}` if the latter is created at a time `> n`, with the
shifted index, and it is the external face of `M_{n,∞}` otherwise. -/
theorem faceSideHalf_eq_plane (ξ : ℤ → Step) (n : ℤ) (k : ℕ) (right : Bool) :
    faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right =
      (faceSidePlane ξ (n + k) right).bind fun j =>
        if n < j then some (lamId (shiftSeq ξ n) (j - n).toNat) else none := by
  cases hL : faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right with
  | none =>
    cases hP : faceSidePlane ξ (n + k) right with
    | none => simp
    | some j =>
      by_cases hnj : n < j
      · have := faceSidePlane_to_half ξ n k right hP hnj
        rw [hL] at this
        simp at this
      · simp [hnj]
  | some f =>
    obtain ⟨i, hi1, hfi, hP⟩ := faceSideHalf_to_plane ξ n k right hL
    rw [hP]
    have : n < n + (i : ℤ) := by omega
    simp only [Option.bind_some, this, ite_true]
    rw [hfi]
    congr 2
    omega

end BipolarBusemann

end
