module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasPast
public import BipolarBusemann.Internal.Boundary.BetaRMain
public import BipolarBusemann.Internal.Boundary.TimesEmb
public import BipolarBusemann.Internal.Boundary.SelRStep
public import BipolarBusemann.Internal.Boundary.SelLStep

/-!
# HREG-S2, part 2: the stage-level data `stD`, `stX`, `stρ` and the stage `UR` stack (S2c)

The stage-level data of the past stage `m_{a,0} = stage η a (-a).toNat`, depending on the stage only:

* `stSel s v`: the rightmost incoming edge at `v` among those whose right face is recorded in `s`;
* `stRightIn s n v`: the edge ids of the rightmost in-path to the vertex `v`, followed inside `s` with `stSel`;
* `stP s`: the rightmost in-path to the head of the active edge together with the stubs `UR`;
* `stRightFaces s P`: the recorded faces on the right of `P` (closure under adjacency across edges off `P`);
* `stD s`: `stP s` and the edges bordering a face of `stRightFaces s (stP s)`; `stX s = stP s`;
  `stρ s`: the first stub of `UR`.

`ae_stage_UR` (S2c): the `k`-th stub of `UR (m_{a,0})` is the edge that becomes `β̄_0^R(k+1)`, for all
sufficiently negative `a` (from `betaR_ur`).  `ae_stage_root`: the root dart `2 * stρ` is the tail dart of
`λ_{τ̄}` whenever `rightOutPlane η 0 true = some τ̄`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Internal.Section4 Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- The stage selector of the path: the rightmost incoming edge at `v` among the present incoming edges whose
right face is recorded in `s` (an incoming dart on the outer cycle is not selected). -/
def stSel (s : KState) (v : ℕ) : Option ℕ :=
  pickE (((s.inDarts v).filter s.isRightIn).filter fun d => (faceIdOfDart s d).isSome)

/-- Edge ids of the rightmost in-path to the vertex `v`, followed in the state `s` for at most `n` steps,
as long as the right face of the selected edge is recorded. -/
def stRightIn (s : KState) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => match stSel s v with
      | none => []
      | some e => e :: stRightIn s n (s.edge e).tail

/-- The stage path: the rightmost in-path to the head of the active edge, and the stubs `UR`. -/
def stP (s : KState) : Set ℕ :=
  {e | e ∈ stRightIn s s.E.length (s.edge s.active).head} ∪ {e | e ∈ s.UR}

/-- Adjacency of recorded faces of `s` across an edge off `P`. -/
def stFaceAdj (s : KState) (P : Set ℕ) (f f' : ℕ) : Prop :=
  ∃ e, e < s.E.length ∧ e ∉ P ∧ faceIdOfDart s (2 * e) = some f ∧ faceIdOfDart s (2 * e + 1) = some f'

/-- The recorded faces of `s` on the right of `P`. -/
def stRightFaces (s : KState) (P : Set ℕ) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f0, faceIdOfDart s (2 * e + 1) = some f0 ∧
    Relation.ReflTransGen (fun x y => stFaceAdj s P x y ∨ stFaceAdj s P y x) f0 f}

/-- The stage region: the stage path and the edges bordering a recorded face on its right. -/
def stD (s : KState) : Set ℕ :=
  stP s ∪ {e | e < s.E.length ∧ ∃ f ∈ stRightFaces s (stP s),
    faceIdOfDart s (2 * e) = some f ∨ faceIdOfDart s (2 * e + 1) = some f}

/-- The flagged edges of the stage region: the stage path. -/
def stX (s : KState) : Set ℕ := stP s

/-- The root edge of the stage region: the first stub of `UR`. -/
def stρ (s : KState) : ℕ := s.UR.headD 0

/-- The selected edge is present, enters `v`, is rightmost and has a recorded right face. -/
theorem stSel_spec {s : KState} {v e : ℕ} (h : stSel s v = some e) :
    e < s.E.length ∧ (s.edge e).missing = false ∧ (s.edge e).head = v ∧
      s.isRightIn (2 * e + 1) = true ∧ (faceIdOfDart s (2 * e + 1)).isSome = true := by
  obtain ⟨d, hd, rfl⟩ := pickE_some h
  obtain ⟨hd1, hface⟩ := List.mem_filter.1 hd
  obtain ⟨hin, hri⟩ := List.mem_filter.1 hd1
  obtain ⟨hlt, hp, hv⟩ := mem_inDarts.1 hin
  obtain ⟨hodd, hpres⟩ := (presentBwd_iff hlt).1 hp
  have e1 : 2 * (d / 2) + 1 = d := by omega
  rw [e1]
  refine ⟨by omega, hpres, ?_, hri, hface⟩
  rw [← hv]
  unfold KState.vt
  simp [hodd]

/-- The rightmost incoming edge is selected when its right face is recorded. -/
theorem stSel_of_rightIn {s : KState} {v e : ℕ} (h : s.rightIn v = some e)
    (hf : (faceIdOfDart s (2 * e + 1)).isSome = true) : stSel s v = some e := by
  have h' : pickE ((s.inDarts v).filter s.isRightIn) = some e := h
  unfold stSel
  generalize hL : (s.inDarts v).filter s.isRightIn = L at h'
  rcases L with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · simp [pickE] at h'
  · simp only [pickE, Option.some.injEq] at h'
    have hmem : d ∈ (s.inDarts v).filter s.isRightIn := by rw [hL]; simp
    obtain ⟨hin, -⟩ := List.mem_filter.1 hmem
    obtain ⟨hlt, hp, -⟩ := mem_inDarts.1 hin
    obtain ⟨hodd, -⟩ := (presentBwd_iff hlt).1 hp
    have e1 : 2 * e + 1 = d := by omega
    rw [e1] at hf
    simp [hf, pickE, h']
  · simp [pickE] at h'

theorem mem_stD_of_mem_UR {s : KState} {e : ℕ} (he : e ∈ s.UR) : e ∈ stD s := Or.inl (Or.inr he)

theorem mem_stX_of_mem_UR {s : KState} {e : ℕ} (he : e ∈ s.UR) : e ∈ stX s := Or.inr he

/-- **S2c** for one sequence: the `k`-th stub of the past stage becomes `β̄_0^R(k+1)`. -/
theorem stage_UR_betaR {η : ℤ → Step} (hO : OscZ η) (k : ℕ) : ∀ᶠ a in atBot,
    ∃ e, (stage η a (-a).toNat).UR[k]? = some e ∧
      evLim (fun k' => planeEdgeTime η a k' e) = betaR η 0 (Nat.succPNat k) := by
  obtain ⟨t, ht, hev⟩ := betaR_ur η hO 0 k
  filter_upwards [hev] with a ha
  unfold urT at ha
  obtain ⟨e, he, hee⟩ := Option.bind_eq_some_iff.mp ha
  have h0 : (0 - a).toNat = (-a).toNat := by rw [zero_sub]
  rw [h0] at he
  refine ⟨e, he, ?_⟩
  rw [hee]
  exact ht.symm

/-- **S2c.** -/
theorem ae_stage_UR (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ k : ℕ, ∀ᶠ a in atBot,
    ∃ e, (stage η a (-a).toNat).UR[k]? = some e ∧
      evLim (fun k' => planeEdgeTime η a k' e) = betaR η 0 (Nat.succPNat k) := by
  filter_upwards [ae_oscZ W] with η hO k
  exact stage_UR_betaR hO k

/-- An id whose eventual plane time is `t` is the id of `λ_t`. -/
theorem lamId_of_evLim_planeEdgeTime {η : ℤ → Step} {a t : ℤ} {e : ℕ}
    (h : evLim (fun k' => planeEdgeTime η a k' e) = some t) :
    a ≤ t ∧ lamId (shiftSeq η a) (t - a).toNat = e := by
  obtain ⟨k, hk⟩ := (eventually_of_evLim_eq_some h).exists
  obtain ⟨i, hi, rfl⟩ := exists_of_planeEdgeTime hk
  unfold edgeTime at hi
  have := List.find?_some hi
  simp only [beq_iff_eq] at this
  refine ⟨by omega, ?_⟩
  have e1 : (a + (i : ℤ) - a).toNat = i := by omega
  rw [e1]; exact this

/-- The root of the stage region is the tail dart of `λ_{τ̄}`, `τ̄` the rightmost out-edge of `x̄₁`. -/
theorem stage_root {η : ℤ → Step} (hO : OscZ η) {τ : ℤ} (hτ : rightOutPlane η 0 true = some τ) :
    ∀ᶠ a in atBot, (stage η a (-a).toNat).UR ≠ [] ∧
      stρ (stage η a (-a).toNat) = lamId (shiftSeq η a) (τ - a).toNat ∧ a ≤ τ := by
  filter_upwards [stage_UR_betaR hO 0] with a ha
  obtain ⟨e, he, hee⟩ := ha
  have hb : betaR η 0 (Nat.succPNat 0) = some τ := hτ
  rw [hb] at hee
  obtain ⟨h1, h2⟩ := lamId_of_evLim_planeEdgeTime hee
  have hne : (stage η a (-a).toNat).UR ≠ [] := by
    intro h; rw [h] at he; simp at he
  refine ⟨hne, ?_, h1⟩
  rw [h2]
  unfold stρ
  cases hU : (stage η a (-a).toNat).UR with
  | nil => exact absurd hU hne
  | cons x l =>
    rw [hU] at he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    simp [he]

end BipolarBusemann

end
