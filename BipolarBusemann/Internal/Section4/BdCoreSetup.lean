module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneDictBeta

/-!
# N1 setup (packet BD-CORE): the plane stage in which the vertex is interior

For `v = endId (shiftSeq ξ m) i σ` and a plane selection `planeLim f ξ (m + i) σ = some t` with `m ≤ t`
(`f` the leftmost or rightmost selector), every large half-plane stage `s = stageN (shiftSeq ξ m) K` embeds
in a plane stage `S` (of an earlier start) in which the image of `v` is an interior vertex, and the
selector of `S` at the image of `v` is the image of the edge `λ_{t-m}` of `s`.  Facts about darts at `v`
which are not on the outer cycle of `s` follow from the interiority in `S` (`bd_even_not_outer`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The data of the plane stage in which the vertex `endId ζ i σ` is interior, for a plane selection of time `t`. -/
theorem bd_plane_setup {ξ : ℤ → Step} (hV : VertexExh ξ) {f : KState → ℕ → Option ℕ} (hf : SelFn f)
    {m : ℤ} {i : ℕ} {σ : Bool} {t : ℤ} (hp : planeLim f ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    ∃ (ζ' : ℕ → Step) (δ K0 : ℕ), ∀ K, K0 ≤ K → i ≤ K ∧ ∃ π ψ : ℕ → ℕ,
      EmbV (stageN (shiftSeq ξ m) K) (stageN ζ' (δ + K)) π ψ ∧
      endId (shiftSeq ξ m) i σ < (stageN (shiftSeq ξ m) K).nv ∧
      IntV (stageN ζ' (δ + K)) (ψ (endId (shiftSeq ξ m) i σ)) ∧
      ∃ j, j ≤ K ∧ (j : ℤ) = t - m ∧
        f (stageN ζ' (δ + K)) (ψ (endId (shiftSeq ξ m) i σ)) = some (π (lamId (shiftSeq ξ m) j)) := by
  classical
  obtain ⟨A, B, hAB⟩ := exists_int_point hV (m + (i : ℤ)) σ
  set ζ := shiftSeq ξ m with hζdef
  set a : ℤ := min A m with hadef
  have ha : a ≤ m := min_le_right _ _
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (m - a).toNat with hδdef
  have hδ : ((δ : ℕ) : ℤ) = m - a := Int.toNat_of_nonneg (by omega)
  refine ⟨ζ', δ, max i (B - m).toNat, fun K hK => ?_⟩
  have hKi : i ≤ K := le_trans (le_max_left _ _) hK
  have hKB : B - m ≤ (K : ℤ) := by
    have : (B - m).toNat ≤ K := le_trans (le_max_right _ _) hK
    have h2 : B - m ≤ ((B - m).toNat : ℤ) := Int.self_le_toNat _
    omega
  refine ⟨hKi, ?_⟩
  have hζ : ∀ n, ζ' (δ + n) = ζ n := fun n => shiftSeq_shift ξ ha n
  have hint : IntV (stage ξ a (δ + K)) (endId (shiftSeq ξ a) ((m + (i : ℤ)) - a).toNat σ) :=
    hAB a (δ + K) (min_le_left _ _) (by push_cast; omega)
  have hidx : ((m + (i : ℤ)) - a).toNat = δ + i := by omega
  rw [hidx] at hint
  have hpl := planeLim_eq_of_interior f hf ξ (m + (i : ℤ)) σ (a₀ := a) (k₀ := δ + K) (by omega)
    (by omega) (by rw [hidx]; exact hint)
  rw [hp] at hpl
  unfold selTime at hpl
  rw [hidx] at hpl
  obtain ⟨eS, hS1, hS2⟩ := Option.bind_eq_some_iff.mp hpl.symm
  obtain ⟨iS, hiSK, hiSl, htS⟩ := planeEdgeTime_eq_some (ξ := ξ) (a := a) (k := δ + K) (e := eS)
    (t := t) hS2
  obtain ⟨π, ψ, hV', hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') δ hζ K
  obtain ⟨hend, hendlt⟩ := endId_embV hV' hlam hKi σ
  have hiSδ : δ ≤ iS := by omega
  obtain ⟨j, rfl⟩ : ∃ j, iS = δ + j := ⟨iS - δ, by omega⟩
  have hjK : j ≤ K := by omega
  refine ⟨π, ψ, hV', hendlt, ?_, j, hjK, by omega, ?_⟩
  · have : IntV (stageN ζ' (δ + K)) (endId ζ' (δ + i) σ) := hint
    rw [← hend]; exact this
  · rw [← hend, hlam j hjK, hiSl]; exact hS1

/-- A present-or-not even dart at a vertex whose image is interior in the larger stage is not on the outer
cycle of the smaller stage. -/
theorem bd_even_not_outer {s S : KState} {π ψ : ℕ → ℕ} (hV : EmbV s S π ψ) {v d : ℕ}
    (hIv : IntV S (ψ v)) (hd : d < 2 * s.E.length) (hev : d % 2 = 0) (hvd : s.vt d = v) :
    d ∉ s.outerCycle := by
  intro ho
  have hvt := vt_pD hV.emb.loc hd
  rw [hvd] at hvt
  rcases mem_outerCycle_iff.1 ho with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, _, h⟩ | ⟨a, _, h⟩
  · obtain ⟨P, hP⟩ := hV.emb.ul
    have hmem : π a ∈ S.UL := by
      rw [hP]; exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    have hout : pD π (2 * a) ∈ S.outerCycle := by
      rw [pD_fwd]; exact mem_outerCycle_iff.2 (Or.inl ⟨π a, hmem, rfl⟩)
    exact hIv _ hout hvt
  · obtain ⟨Q, hQ⟩ := hV.emb.ur
    have hmem : π a ∈ S.UR := by
      rw [hQ]; exact List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    have hout : pD π (2 * a) ∈ S.outerCycle := by
      rw [pD_fwd]; exact mem_outerCycle_iff.2 (Or.inr (Or.inl ⟨π a, hmem, rfl⟩))
    exact hIv _ hout hvt
  · omega
  · omega

/-- The dart map is injective on the darts of `s`. -/
theorem bd_pD_inj {s S : KState} {π ψ : ℕ → ℕ} (hV : EmbV s S π ψ) {x y : ℕ}
    (hx : x < 2 * s.E.length) (hy : y < 2 * s.E.length) (h : pD π x = pD π y) : x = y := by
  have h1 := pD_mod π x
  have h2 := pD_mod π y
  have h3 := pD_div π x
  have h4 := pD_div π y
  rw [h] at h1 h3
  have := hV.einj (x / 2) (y / 2) (by omega) (by omega) (by rw [← h3, ← h4])
  omega

/-- The face permutation preserves the outer cycle. -/
theorem bd_phi_outer {s : KState} (hs : Good s) {x d : ℕ} (hx : x ∈ s.outerCycle)
    (h : s.phi? x = some d) : d ∈ s.outerCycle := by
  have hlt : x < 2 * s.E.length := CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles s) hx
  have h1 := phi?_eq hs ⟨x, hlt⟩
  rw [h] at h1
  have : d = (phiOf hs ⟨x, hlt⟩).1 := Option.some.inj h1
  rw [this]
  exact CycPart.phiPerm_mem hs.perm (outerCycle_mem_cycles s) ⟨x, hlt⟩ hx

end BipolarBusemann.Internal.Section4

end
