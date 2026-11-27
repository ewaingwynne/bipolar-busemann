module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Frozen.Infinite.edgeTime
public import BipolarBusemann.Frozen.Infinite.evLim
public import BipolarBusemann.Frozen.Infinite.evLimBot
public import BipolarBusemann.Frozen.Infinite.planeLim
public import BipolarBusemann.Frozen.Infinite.leftOutPlane
public import BipolarBusemann.Frozen.Infinite.rightOutPlane

/-!
# (M1) and (M2): leftmost and rightmost outgoing edges at interior vertices (packet LL-B1)

`selTime f ξ a k j σ` is the time of the edge selected by `f` (`KState.leftOut` or `KState.rightOut`) at the
endpoint `(j, σ)`, seen in the stage `m_{a,a+k}`; it is the term inside the double limit `planeLim`.
(M1): it does not depend on `k ≥ k₀` once the vertex is off the outer cycle of the stage `k₀`.
(M2): it does not depend on the start `a' ≤ a` once `a + k₀ ≤ a' + k`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

open KState

/-- The time of the edge selected by `f` at the endpoint `(j, σ)` in the stage `m_{a,a+k}`. -/
def selTime (f : KState → ℕ → Option ℕ) (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (j : ℤ) (σ : Bool) :
    Option ℤ :=
  (f (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ)).bind fun e =>
    (edgeTime (shiftSeq ξ a) k e).map fun i => a + (i : ℤ)

/-- `f` is the leftmost or the rightmost outgoing edge selector. -/
def SelFn (f : KState → ℕ → Option ℕ) : Prop := f = KState.leftOut ∨ f = KState.rightOut

theorem planeLim_eq_evLimBot (f : KState → ℕ → Option ℕ) (ξ : ℤ → Step) (j : ℤ) (σ : Bool) :
    planeLim f ξ j σ = evLimBot fun a => if a ≤ j then evLim (fun k => selTime f ξ a k j σ) else none :=
  rfl

theorem pickE_some {l : List ℕ} {e : ℕ} (h : pickE l = some e) : ∃ d ∈ l, e = d / 2 := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · simp [pickE] at h
  · simp only [pickE, Option.some.injEq] at h
    exact ⟨d, by simp, h.symm⟩
  · simp [pickE] at h

theorem sel_present {f : KState → ℕ → Option ℕ} (hf : SelFn f) {s : KState} {v e : ℕ}
    (h : f s v = some e) : e < s.E.length ∧ (s.edge e).missing = false := by
  have key : ∀ P : KState → ℕ → Bool, pickE ((s.outDarts v).filter (P s)) = some e →
      e < s.E.length ∧ (s.edge e).missing = false := by
    intro P hP
    obtain ⟨d, hd, rfl⟩ := pickE_some hP
    rw [List.mem_filter] at hd
    obtain ⟨hlt, hp, _⟩ := mem_outDarts.mp hd.1
    exact ⟨by omega, ((presentFwd_iff hlt).mp hp).2⟩
  rcases hf with rfl | rfl
  · exact key (fun T d => T.isLeftOut d) h
  · exact key (fun T d => T.isRightOut d) h

theorem Loc.sel_eq {f : KState → ℕ → Option ℕ} (hf : SelFn f) {s S : KState} {π ψ : ℕ → ℕ}
    (hs : Good s) (hS : Good S) (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v)
    (hd0 : d0 < 2 * s.E.length) (h0 : s.vt d0 = v) : f S (ψ v) = (f s v).map π := by
  rcases hf with rfl | rfl
  · exact Loc.leftOut_eq hs hS h hinj hv hd0 h0
  · exact Loc.rightOut_eq hs hS h hinj hv hd0 h0

theorem edgeTime_lamId (ζ : ℕ → Step) {i k : ℕ} (h : i ≤ k) : edgeTime ζ k (lamId ζ i) = some i := by
  unfold edgeTime
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, by simp; omega, by simp, ?_⟩
  intro j hj
  simp only [List.getElem_range, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  exact lamId_ne_of_lt ζ hj

theorem edgeTime_some (ζ : ℕ → Step) {k e i : ℕ} (h : edgeTime ζ k e = some i) :
    i ≤ k ∧ lamId ζ i = e := by
  unfold edgeTime at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [List.mem_range] at h2
  exact ⟨by omega, by simpa using h1⟩

theorem edgeTime_mono (ζ : ℕ → Step) {k k' e i : ℕ} (h : edgeTime ζ k e = some i) (hk : k ≤ k') :
    edgeTime ζ k' e = some i := by
  obtain ⟨hi, rfl⟩ := edgeTime_some ζ h
  exact edgeTime_lamId ζ (hi.trans hk)

theorem edgeTime_present (ζ : ℕ → Step) (k : ℕ) {e : ℕ} (he : e < (stageN ζ k).E.length)
    (hm : ((stageN ζ k).edge e).missing = false) : ∃ i ≤ k, edgeTime ζ k e = some i := by
  obtain ⟨i, hi, rfl⟩ := present_is_lam ζ k e he hm
  exact ⟨i, hi, edgeTime_lamId ζ hi⟩

theorem endId_dart (ζ : ℕ → Step) {t k : ℕ} (h : t ≤ k) (σ : Bool) :
    ∃ d, d < 2 * (stageN ζ k).E.length ∧ (stageN ζ k).vt d = endId ζ t σ := by
  have hlt := lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ h)
  rw [endId_eq_edge_ends ζ h σ]
  cases σ
  · exact ⟨2 * lamId ζ t, by omega, by simp [vt_fwd]⟩
  · exact ⟨2 * lamId ζ t + 1, by omega, by simp [vt_bwd]⟩

theorem injPres_run {ζ ζ' : ℕ → Step} {δ n : ℕ} {π : ℕ → ℕ}
    (hlam : ∀ t ≤ n, π (lamId ζ t) = lamId ζ' (δ + t)) : InjPres (stageN ζ n) π := by
  intro e e' he he' hm hm' heq
  obtain ⟨i, hi, rfl⟩ := present_is_lam ζ n e he hm
  obtain ⟨i', hi', rfl⟩ := present_is_lam ζ n e' he' hm'
  rw [hlam i hi, hlam i' hi'] at heq
  have := lamId_inj ζ' heq
  congr 1
  omega

/-- **(M1) core.**  Once a vertex is off the outer cycle, it stays so and its selected outgoing edge does
not change. -/
theorem sel_stable {f : KState → ℕ → Option ℕ} (hf : SelFn f) (ζ : ℕ → Step) {k k' : ℕ}
    (hk : k ≤ k') {d0 : ℕ} (hd0 : d0 < 2 * (stageN ζ k).E.length)
    (hv : IntV (stageN ζ k) ((stageN ζ k).vt d0)) :
    IntV (stageN ζ k') ((stageN ζ k).vt d0) ∧
      f (stageN ζ k') ((stageN ζ k).vt d0) = f (stageN ζ k) ((stageN ζ k).vt d0) := by
  induction k', hk using Nat.le_induction with
  | base => exact ⟨hv, rfl⟩
  | succ k' hk ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := good_stageN ζ k'
    have hS : Good ((stageN ζ k').step (ζ k')) := good_stageN ζ (k' + 1)
    have hd0' : d0 < 2 * (stageN ζ k').E.length := by
      have := stageN_E_mono ζ hk; omega
    have h0 : (stageN ζ k').vt d0 = (stageN ζ k).vt d0 := vt_stageN ζ hk hd0
    have hloc := Loc.step hs (ζ k')
    refine ⟨?_, ?_⟩
    · exact Loc.intV hs hS hloc ih1 hd0' h0
    · have := Loc.sel_eq hf hs hS hloc (fun e e' _ _ _ _ h => h) ih1 hd0' h0
      show f ((stageN ζ k').step (ζ k')) _ = _
      rw [show (stageN ζ k).vt d0 = id ((stageN ζ k).vt d0) from rfl, this, ih2]
      simp

theorem selTime_mono (f : KState → ℕ → Option ℕ) (hf : SelFn f) (ξ : ℤ → Step) (a : ℤ) (j : ℤ)
    (σ : Bool) {k k' : ℕ} (hk : k ≤ k') (htk : (j - a).toNat ≤ k)
    (hint : IntV (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ)) :
    selTime f ξ a k' j σ = selTime f ξ a k j σ := by
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a) htk σ
  have hint' : IntV (stageN (shiftSeq ξ a) k) ((stageN (shiftSeq ξ a) k).vt d0) := by
    rw [hvt]; exact hint
  obtain ⟨_, hfe⟩ := sel_stable hf (shiftSeq ξ a) hk hd0 hint'
  rw [hvt] at hfe
  unfold selTime
  show ((f (stageN (shiftSeq ξ a) k') _).bind _) = ((f (stageN (shiftSeq ξ a) k) _).bind _)
  rw [hfe]
  cases hfk : f (stageN (shiftSeq ξ a) k) (endId (shiftSeq ξ a) (j - a).toNat σ) with
  | none => rfl
  | some e =>
    obtain ⟨he, hm⟩ := sel_present hf hfk
    obtain ⟨i, _, hi⟩ := edgeTime_present (shiftSeq ξ a) k he hm
    simp only [Option.bind_some, hi, edgeTime_mono _ hi hk]

theorem shiftSeq_add_toNat (ξ : ℤ → Step) {a a' : ℤ} (h : a' ≤ a) (n : ℕ) :
    a' + (((a - a').toNat + n : ℕ) : ℤ) = a + (n : ℤ) := by
  omega

/-- **(M2).**  The selected outgoing edge time at an interior vertex does not depend on the start. -/
theorem selTime_embed (f : KState → ℕ → Option ℕ) (hf : SelFn f) (ξ : ℤ → Step) {a a' : ℤ}
    (h : a' ≤ a) (j : ℤ) (hj : a ≤ j) (σ : Bool) {k k' : ℕ} (htk : (j - a).toNat ≤ k)
    (hint : IntV (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ))
    (hk' : k + (a - a').toNat ≤ k') :
    selTime f ξ a' k' j σ = selTime f ξ a k j σ := by
  set δ := (a - a').toNat with hδ
  have hζ : ∀ n, shiftSeq ξ a' (δ + n) = shiftSeq ξ a n := fun n => shiftSeq_shift ξ h n
  obtain ⟨π, ψ, hE, hlam, hend⟩ := embed_run (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ hζ k
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a) htk σ
  have hs := good_stageN (shiftSeq ξ a) k
  have hS := good_stageN (shiftSeq ξ a') (δ + k)
  have hint' : IntV (stageN (shiftSeq ξ a) k) ((stageN (shiftSeq ξ a) k).vt d0) := by
    rw [hvt]; exact hint
  have hloc := hE.loc
  have hinj := injPres_run (ζ' := shiftSeq ξ a') (δ := δ) hlam
  have e1 : (j - a').toNat = δ + (j - a).toNat := by omega
  have hid : endId (shiftSeq ξ a') (j - a').toNat σ = ψ (endId (shiftSeq ξ a) (j - a).toNat σ) := by
    rw [e1]; exact hend _ htk σ
  have hsel := Loc.sel_eq hf hs hS hloc hinj hint' hd0 rfl
  rw [hvt] at hsel
  -- interiority and stability on the larger start
  have hlt0 : pD π d0 < 2 * (stageN (shiftSeq ξ a') (δ + k)).E.length := pD_lt hE.lt hd0
  have hvS : (stageN (shiftSeq ξ a') (δ + k)).vt (pD π d0) =
      endId (shiftSeq ξ a') (j - a').toNat σ := by
    rw [vt_pD hloc hd0, hid, hvt]
  have hintS : IntV (stageN (shiftSeq ξ a') (δ + k)) (endId (shiftSeq ξ a') (j - a').toNat σ) := by
    have := Loc.intV hs hS hloc hint' hd0 rfl
    rw [hvt] at this
    rw [hid]; exact this
  have hmono := selTime_mono f hf ξ a' j σ (k := δ + k) (k' := k') (by omega) (by omega) hintS
  rw [hmono]
  -- compare the two selections
  unfold selTime
  show ((f (stageN (shiftSeq ξ a') (δ + k)) _).bind _) = ((f (stageN (shiftSeq ξ a) k) _).bind _)
  rw [hid, hsel]
  cases hfk : f (stageN (shiftSeq ξ a) k) (endId (shiftSeq ξ a) (j - a).toNat σ) with
  | none => rfl
  | some e =>
    obtain ⟨he, hm⟩ := sel_present hf hfk
    obtain ⟨i, hik, rfl⟩ := present_is_lam (shiftSeq ξ a) k e he hm
    simp only [Option.map_some, Option.bind_some, hlam i hik, edgeTime_lamId _ hik,
      edgeTime_lamId _ (show δ + i ≤ δ + k by omega)]
    simp
    omega

end BipolarBusemann

end
