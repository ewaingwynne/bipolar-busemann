module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2SFinal

/-!
# `h1`: stubs of `M_{n,∞}` at an arbitrary time (packet H1, east-time tools)

`BallDetH2RUL.stub_image` (west times) uses that the upper-left lists of `stageN ζ₀ (n+m)` and `stageN ζ' m` have the
same length.  At an east time `n = τ_k = η_k` this fails: `T.UL` is a long list and the stubs of `M_{n,∞}` (the edges
of `β_n^L`) are sent by the stage embedding to the **old upper-left edges of `T`** consumed by the face steps.

* `stub_image_east`: the image of an edge of the left list of a face step `t` of `ζ'` is on the left list of the face
  step `n + t` of `Z = ζ₀`, and not in the image of the upper-left list of `ζ'` (so it is a new stub or an old
  upper-left edge of `T`); no hypothesis on `T`.
* `stub_prime_east`: such a stub is in the closed left side of `β_n`, and its image is an edge of `PrimeEdges ξ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

/-- **A lower-left stub of `M_{n,∞}` is sent into the left list of the corresponding face of `M_{0,∞}`** (any
`n`, in particular at an east time, where the stub is sent to an old upper-left edge of `T`): the image of an edge of
the left list of the face step `t` of `ζ'` is on the left list of the face step `n + t` of `Z`, and not in the part of
the upper-left list that is the image of the upper-left list of `ζ'`. -/
theorem stub_image_east {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ' t') = lamId Z (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN ζ' t) (stageN Z (n + t)) πt ψt ∧
        ∀ e < (stageN ζ' t).E.length, π e = πt e)
    {t x y e : ℕ} (hz : ζ' t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN ζ' t).E.length ≤ e) (h2 : e < (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x) :
    π e ∈ (newFace (stageN Z (n + t)) x y).1 ∧
      π e ∉ (stageN ζ' t).UL.map π := by
  have hS := good_stageN Z (n + K)
  have hz' : Z (n + t) = Step.face x y := by rw [hζ]; exact hz
  have hc := face_cycle_west hζ hV hlam hz ht
  have hd : 2 * π e ∈ KState.faceCycle (newFace (stageN Z (n + t)) x y) := by
    rw [← hc, mem_faceCycle]
    refine Or.inl ⟨π e, ?_, rfl⟩
    have hemem : e ∈ (newFace (stageN ζ' t) x y).1 := by
      simp only [newFace, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨e - (stageN ζ' t).E.length, by omega, by omega⟩
    exact List.mem_map.mpr ⟨e, hemem, rfl⟩
  rw [mem_faceCycle] at hd
  have hmem : π e ∈ (newFace (stageN Z (n + t)) x y).1 := by
    rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · have : a = π e := by omega
      exact this ▸ ha
    · omega
  refine ⟨hmem, fun hUL => ?_⟩
  obtain ⟨e'', he'', hee⟩ := List.mem_map.1 hUL
  have hlt'' : e'' < (stageN ζ' t).E.length := (good_stageN ζ' t).inv.wf.ul_lt _ he''
  have hlt : e < (stageN ζ' K).E.length := by
    have := lamId_lt_ext ζ' (show t + 1 ≤ K by omega)
    have hl : lamId ζ' (t + 1) = (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x := lamId_face hz
    omega
  have : π e'' = π e := hee
  have := hV.einj e'' e (lt_of_lt_of_le hlt'' (stageN_E_mono ζ' (by omega))) hlt this
  omega

variable {ξ : ℤ → Step} {n : ℕ}

/-- **Every stub of `M_{n,∞}` is in the closed left side of `β_n` and its image is an edge of `M̂'`**, at every time
`n` (at an east time the image is an old upper-left edge of `T`). -/
theorem stub_prime_east (hc : CmpCtx ξ n)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN (shiftSeq ξ (n : ℤ)) t) (stageN (shiftSeq ξ 0) (n + t)) πt ψt ∧
        ∀ e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length, π e = πt e)
    {t x y e : ℕ} (hz : shiftSeq ξ (n : ℤ) t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN (shiftSeq ξ (n : ℤ)) t).E.length ≤ e)
    (h2 : e < (stageN (shiftSeq ξ (n : ℤ)) t).E.length + KState.fm (stageN (shiftSeq ξ (n : ℤ)) t) x) :
    e ∈ SideEdgesHalf (shiftSeq ξ (n : ℤ)) (betaEdgesHalf (shiftSeq ξ (n : ℤ))) true ∧
    π e ∈ PrimeEdges ξ n := by
  have hζ := shiftSeq_west (ξ := ξ) n
  have hz' : shiftSeq ξ 0 (n + t) = Step.face x y := by rw [hζ]; exact hz
  obtain ⟨hmem, -⟩ := stub_image_east hζ hV hlam hcoh hz ht h1 h2
  have hfmpos : 0 < fm (stageN (shiftSeq ξ (n : ℤ)) t) x := by omega
  have hB := hB_of_cmp hc
  have hf := stub_face_left hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ hB hUL hz hfmpos
  refine ⟨?_, ?_⟩
  · rw [mem_sideEdgesHalf_true]
    exact Or.inr ⟨_, hf, Or.inl (stub_faceSide_false _ hz h1 h2)⟩
  · have := faceSide_newFace (shiftSeq ξ 0) hz' (right := false) (e := π e) (by simpa using hmem)
    exact ⟨_, ⟨t + 1, hf, rfl⟩, false, this⟩

end BipolarBusemann.Internal.Section4

end
