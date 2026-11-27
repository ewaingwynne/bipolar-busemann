module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelRStage
public import BipolarBusemann.Internal.Boundary.Consume
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.rightPathPlane

/-!
# Lemma 2.13, boundaries: the times of the edges of `UR` (packet IN4, base facts)

`urT ξ n a p` is the activation time of the `p`-th edge of `UR (stage ξ a (n-a))`.  It is
monotone as `a ↓` (embedding prefix), defined for every `p` below the length, and the length tends to
`∞` as `a → -∞` (oscillation).  Also: the time `urT` is the limit of the selection time of the
rightmost outgoing edge at the tail of that edge (KR).
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

theorem exists_le_le (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ m : ℕ, f (-(m : ℤ)) ≤ x) (n x : ℤ) :
    ∃ j : ℤ, j ≤ n ∧ f j ≤ x := by
  set c : ℤ := -∑ j ∈ Finset.range ((-n).toNat + 1), |f (-(j : ℤ))| with hc
  obtain ⟨m, hm⟩ := h (min c x - 1)
  have hmn : (-n).toNat < m := by
    by_contra hcon
    have hmem : m ∈ Finset.range ((-n).toNat + 1) := by simp; omega
    have h1 : |f (-(m : ℤ))| ≤ ∑ j ∈ Finset.range ((-n).toNat + 1), |f (-(j : ℤ))| :=
      Finset.single_le_sum (f := fun j : ℕ => |f (-(j : ℤ))|) (fun _ _ => abs_nonneg _) hmem
    have h2 : -|f (-(m : ℤ))| ≤ f (-(m : ℤ)) := neg_abs_le _
    have h3 := min_le_left c x
    omega
  refine ⟨-(m : ℤ), by omega, ?_⟩
  have := min_le_right c x
  omega

/-- The activation time of the `p`-th edge of `UR (stage ξ a (n-a))`. -/
noncomputable def urT (ξ : ℤ → Step) (n a : ℤ) (p : ℕ) : Option ℤ :=
  ((stage ξ a (n - a).toNat).UR[p]?).bind fun e => evLim (fun k => planeEdgeTime ξ a k e)

theorem urT_prefix (ξ : ℤ → Step) (n : ℤ) {a a' : ℤ} (h : a' ≤ a) (han : a ≤ n) {p : ℕ} {t : ℤ}
    (ht : urT ξ n a p = some t) : urT ξ n a' p = some t := by
  unfold urT at ht ⊢
  obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp ht
  set N := (n - a).toNat with hN
  set δ := (a - a').toNat with hδ
  have hn : (n - a').toNat = δ + N := toNat_sub_split h han
  obtain ⟨π, ψ, hE, -, hall⟩ := emb_lamId_eq (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ
    (shiftSeq_shift ξ h) N
  obtain ⟨Q, hQ⟩ := hE.ur
  have heUR : e ∈ (stage ξ a N).UR := List.mem_of_getElem? he
  have heN : e < (stageN (shiftSeq ξ a) N).E.length := (inv_stage ξ a N).wf.lt e (by simp [heUR])
  have hget : (stage ξ a' (n - a').toNat).UR[p]? = some (π e) := by
    rw [hn]
    show (stageN (shiftSeq ξ a') (δ + N)).UR[p]? = _
    have hpl : p < (stage ξ a N).UR.length := (List.getElem?_eq_some_iff.mp he).1
    have he2 : (stageN (shiftSeq ξ a) N).UR[p]? = some e := he
    rw [hQ, List.getElem?_append_left (by rw [List.length_map]; exact hpl), List.getElem?_map, he2]
    rfl
  rw [hget]
  simp only [Option.bind_some]
  have hev' := eventually_of_evLim_eq_some hev
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev'
  apply evLim_of_eventually
  rw [eventually_atTop]
  refine ⟨δ + K, fun k' hk' => ?_⟩
  have h1 := hK (k' - δ) (by omega)
  obtain ⟨i, hk, rfl⟩ := exists_of_planeEdgeTime h1
  obtain ⟨hi, hli⟩ := edgeTime_some _ hk
  have hpe : π e = lamId (shiftSeq ξ a') (δ + i) := by
    rw [← hli]; exact hall i (by rw [hli]; exact heN)
  rw [hpe, planeEdgeTime_of_some (edgeTime_lamId _ (show δ + i ≤ k' by omega))]
  congr 1
  push_cast
  omega

theorem urT_some (ξ : ℤ → Step) (hO : OscZ ξ) (n a : ℤ) (han : a ≤ n) {p : ℕ}
    (hp : p < (stage ξ a (n - a).toNat).UR.length) : ∃ t, urT ξ n a p = some t := by
  have he : (stage ξ a (n - a).toNat).UR[p]? = some (stage ξ a (n - a).toNat).UR[p] :=
    List.getElem?_eq_getElem hp
  obtain ⟨t, ht⟩ := bdy_E1 ξ hO n a han _ (List.getElem_mem hp)
  exact ⟨t, by simp [urT, he, ht]⟩

theorem ur_length_large (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) (p : ℕ) :
    ∃ a₀ : ℤ, a₀ ≤ n ∧ ∀ a ≤ a₀, p < (stage ξ a (n - a).toNat).UR.length := by
  obtain ⟨j, hjn, hj⟩ := exists_le_le (fun j => (Zwalk ξ j).2) hO.infR_neg n
    ((Zwalk ξ n).2 - ((p : ℤ) + 1))
  refine ⟨j, hjn, fun a ha => ?_⟩
  have hlen := (lemma_2_7_lengths ξ a (n - a).toNat).2.2.2
  have e : a + ((n - a).toNat : ℤ) = n := by omega
  have hmem : j ∈ Finset.Icc a (a + ((n - a).toNat : ℤ)) := by
    rw [Finset.mem_Icc]; omega
  have hinf := Finset.inf'_le (fun j => (Zwalk ξ j).2) hmem
  have e2 : (Zwalk ξ (a + ((n - a).toNat : ℤ))).2 = (Zwalk ξ n).2 := by rw [e]
  omega

theorem urT_eventually (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) (p : ℕ) :
    ∃ t, ∀ᶠ a in atBot, urT ξ n a p = some t := by
  obtain ⟨a₀, han, ha₀⟩ := ur_length_large ξ hO n p
  obtain ⟨t, ht⟩ := urT_some ξ hO n a₀ han (ha₀ a₀ le_rfl)
  refine ⟨t, eventually_atBot.mpr ⟨a₀, fun a ha => ?_⟩⟩
  exact urT_prefix ξ n ha han ht

theorem urT_unique (ξ : ℤ → Step) (n : ℤ) {p : ℕ} {t t' : ℤ}
    (h : ∀ᶠ a in atBot, urT ξ n a p = some t) (h' : ∀ᶠ a in atBot, urT ξ n a p = some t') :
    t = t' := by
  obtain ⟨a, ha, ha'⟩ := (h.and h').exists
  rw [ha] at ha'; exact Option.some.inj ha'

/-- Consecutive edges of `UR` are consecutive on the path. -/
theorem ur_chain_get {s : KState} (h : Inv s) {p e e' : ℕ} (he : s.UR[p]? = some e)
    (he' : s.UR[p + 1]? = some e') : (s.edge e').tail = (s.edge e).head := by
  have hc := h.ur_chain
  have h1 : (s.UR.map (fun e => (s.edge e).tail))[p + 1]? = (urV s).dropLast[p + 1]? := by
    rw [hc]
  have h2 : (s.UR.map (fun e => (s.edge e).tail))[p + 1]? = some (s.edge e').tail := by
    simp [he']
  have hlen : p + 1 < s.UR.length := (List.getElem?_eq_some_iff.mp he').1
  have h3 : (urV s).dropLast[p + 1]? = (urV s)[p + 1]? := by
    rw [List.getElem?_dropLast]
    have : (urV s).length = s.UR.length + 1 := by simp [urV]
    simp [this, hlen]
  have h4 : (urV s)[p + 1]? = some (s.edge e).head := by
    simp [urV, he]
  rw [h2, h3, h4] at h1
  exact Option.some.inj h1

theorem ur_chain_zero {s : KState} (h : Inv s) {e : ℕ} (he : s.UR[0]? = some e) :
    (s.edge e).tail = (s.edge s.active).head := by
  have hc := h.ur_chain
  have h1 : (s.UR.map (fun e => (s.edge e).tail))[0]? = (urV s).dropLast[0]? := by rw [hc]
  have h2 : (s.UR.map (fun e => (s.edge e).tail))[0]? = some (s.edge e).tail := by simp [he]
  have hlen : 0 < s.UR.length := (List.getElem?_eq_some_iff.mp he).1
  have h3 : (urV s).dropLast[0]? = (urV s)[0]? := by
    rw [List.getElem?_dropLast]
    have : (urV s).length = s.UR.length + 1 := by simp [urV]
    simp [this, hlen]
  have h4 : (urV s)[0]? = some (s.edge s.active).head := by simp [urV]
  rw [h2, h3, h4] at h1
  exact Option.some.inj h1

end BipolarBusemann

end
