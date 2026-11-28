/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Boltz
public import BipolarBusemann.Frozen.Anchors.lemma_2_19_leftmost
public import BipolarBusemann.Frozen.Anchors.lemma_2_19_rightmost
public import BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw

/-!
# Prop 3.7, step 7: conditional independence of the two sides of the past map (packet G5; S37.5)

* `Msum W s`: the unnormalised Boltzmann mass of a set of classes of `M_{ℓ,r}`; `lawMLR_apply`.
* `ratio_of_cond`: Lemma 2.19 (a statement about conditional measures) in the product form
  `M(E ∩ L ∩ R) · M(E) = M(E ∩ L) · M(E ∩ R)`.
* `massMLR_ne_top`: `C_{ℓ,r} < ∞`, from the disjointness of the past events (`pastN_le_one`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The unnormalised Boltzmann mass of a set of classes of `M_{ℓ,r}`. -/
def Msum (W : Weights) {ℓ r : ℕ} (s : Set (MLR ℓ r)) : ℝ≥0∞ :=
  ∑' ω : MLR ℓ r, if ω ∈ s then W.c ^ ω.1 * (weight W.ω ω.2 : ℝ≥0∞) else 0

theorem Msum_mono (W : Weights) {ℓ r : ℕ} {s t : Set (MLR ℓ r)} (h : s ⊆ t) : Msum W s ≤ Msum W t := by
  refine tsum_le_tsum fun ω => ?_
  by_cases hs : ω ∈ s
  · simp [hs, h hs]
  · simp [hs]

theorem Msum_univ (W : Weights) (ℓ r : ℕ) : Msum W (Set.univ : Set (MLR ℓ r)) = W.massMLR ℓ r := by
  simp [Msum, Weights.massMLR]

theorem lawMLR_apply (W : Weights) {ℓ r : ℕ} (s : Set (MLR ℓ r)) :
    W.lawMLR ℓ r s = (W.massMLR ℓ r)⁻¹ * Msum W s := by
  have hm : MeasurableSet s := MeasurableSpace.measurableSet_top
  unfold Weights.lawMLR
  rw [Measure.smul_apply, Measure.sum_apply _ hm, smul_eq_mul]
  congr 1
  refine tsum_congr fun ω => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  by_cases h : ω ∈ s <;> simp [h, Set.indicator]

theorem ratio_of_cond (W : Weights) {ℓ r : ℕ} (hK0 : W.massMLR ℓ r ≠ 0) (hKt : W.massMLR ℓ r ≠ ⊤)
    (E LA RB : Set (MLR ℓ r))
    (h : ProbabilityTheory.cond (W.lawMLR ℓ r) E (LA ∩ RB) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) E LA * ProbabilityTheory.cond (W.lawMLR ℓ r) E RB) :
    Msum W (E ∩ (LA ∩ RB)) * Msum W E = Msum W (E ∩ LA) * Msum W (E ∩ RB) := by
  have hmE : MeasurableSet E := MeasurableSpace.measurableSet_top
  rw [ProbabilityTheory.cond_apply hmE, ProbabilityTheory.cond_apply hmE,
    ProbabilityTheory.cond_apply hmE, lawMLR_apply, lawMLR_apply, lawMLR_apply, lawMLR_apply] at h
  set K := W.massMLR ℓ r
  set D := Msum W E
  have hDle : D ≤ K := by
    have := Msum_mono W (Set.subset_univ E)
    rwa [Msum_univ] at this
  have hDt : D ≠ ⊤ := ne_top_of_le_ne_top hKt hDle
  have hc : Msum W (E ∩ (LA ∩ RB)) ≤ D := Msum_mono W Set.inter_subset_left
  have ha : Msum W (E ∩ LA) ≤ D := Msum_mono W Set.inter_subset_left
  have hb : Msum W (E ∩ RB) ≤ D := Msum_mono W Set.inter_subset_left
  by_cases hD0 : D = 0
  · have h1 : Msum W (E ∩ (LA ∩ RB)) = 0 := le_antisymm (hD0 ▸ hc) bot_le
    have h2 : Msum W (E ∩ LA) = 0 := le_antisymm (hD0 ▸ ha) bot_le
    rw [h1, h2]; simp
  · have hK' : (K⁻¹ * D)⁻¹ = K * D⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hKt)) (Or.inl (ENNReal.inv_ne_top.2 hK0)),
        inv_inv]
    rw [hK'] at h
    have e1 : K * D⁻¹ * (K⁻¹ * Msum W (E ∩ (LA ∩ RB))) = D⁻¹ * Msum W (E ∩ (LA ∩ RB)) := by
      calc _ = (K * K⁻¹) * (D⁻¹ * Msum W (E ∩ (LA ∩ RB))) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hK0 hKt, one_mul]
    have e2 : ∀ x, K * D⁻¹ * (K⁻¹ * x) = D⁻¹ * x := fun x => by
      calc _ = (K * K⁻¹) * (D⁻¹ * x) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hK0 hKt, one_mul]
    rw [e2, e2, e2] at h
    have hDD : D⁻¹ * D = 1 := ENNReal.inv_mul_cancel hD0 hDt
    calc Msum W (E ∩ (LA ∩ RB)) * D = (D⁻¹ * D) * (Msum W (E ∩ (LA ∩ RB)) * D) := by rw [hDD, one_mul]
      _ = D * (D⁻¹ * Msum W (E ∩ (LA ∩ RB))) * D := by ring
      _ = D * (D⁻¹ * Msum W (E ∩ LA) * (D⁻¹ * Msum W (E ∩ RB))) * D := by rw [h]
      _ = (D⁻¹ * D) * (D⁻¹ * D) * (Msum W (E ∩ LA) * Msum W (E ∩ RB)) := by ring
      _ = _ := by rw [hDD]; simp


theorem massMLR_le_one (W : Weights) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    W.massMLR ℓ r ≤ 1 := by
  obtain ⟨μ, -, hμ⟩ := (exists_unique_quadrantLaw W 0).exists
  have h1 := tsum_pastWords W hℓ hr (k := r) le_rfl (fun _ => 1)
  have h2 := pastN_le_one W hμ r (fun _ => 0) (((ℓ : ℤ), -(r : ℤ)), 0)
  have h3 : W.massMLR ℓ r = ∑' u : List Step, if wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw r u ∧ Lok u then
        wNu W u * 1 else 0 := by
    rw [h1]; simp [Weights.massMLR]
  rw [h3]
  refine le_trans (le_of_eq ?_) h2
  unfold pastN
  refine tsum_congr fun u => ?_
  by_cases h : wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw r u ∧ Lok u
  · simp [h]
  · have : ¬ ((wordVec u, (fun _ : List Step => (0 : ℕ)) u) = (((ℓ : ℤ), -(r : ℤ)), 0) ∧
        PastOKw r u ∧ Lok u) := by
      rintro ⟨h1, h2, h3⟩
      exact h ⟨(Prod.ext_iff.1 h1).1, h2, h3⟩
    simp [h, this]

theorem massMLR_ne_top (W : Weights) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    W.massMLR ℓ r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (massMLR_le_one W hℓ hr)

/-- Left and right parts of a class (leftmost or rightmost geodesic). -/
def partL (left : Bool) (xdp : XDPKind) (x : MAll) : Option MAll :=
  if left then leftPart? xdp x.2.2.2 else leftPartOfRightmost? xdp x.2.2.2

def partR (left : Bool) (xdp : XDPKind) (x : MAll) : Option MAll :=
  if left then rightPart? xdp x.2.2.2 else rightPartOfRightmost? xdp x.2.2.2

/-- Code of the geodesic length of an optional class: `0` for `none`, `h + 1` for `some h`. -/
def lenCode (xdp : XDPKind) (o : Option MAll) : ℕ :=
  match o.bind (fun x => geodLen? xdp x.2.2.2) with
  | none => 0
  | some h => h + 1

/-- The (coded) XDP length of the map `KMSW(u.dropLast)` of a past word: the `ℕ`-valued function of the
past used in `F_k`. -/
def hfun (xdp : XDPKind) (u : List Step) : ℕ := lenCode xdp (clsAll u)

/-- The weight of the admissible past words with endpoint `z`, code `c0` and class property `Q`. -/
def NW (W : Weights) (k : ℕ) (xdp : XDPKind) (z : ℤ × ℤ) (c0 : ℕ) (Q : Option MAll → Prop) : ℝ≥0∞ :=
  ∑' u : List Step, if wordVec u = z ∧ hfun xdp u = c0 ∧ PastOKw k u ∧ Lok u ∧ Q (clsAll u) then
    wNu W u else 0

theorem NW_eq_Msum (W : Weights) {ℓ r k : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (xdp : XDPKind) (c0 : ℕ) (Q : Option MAll → Prop) :
    NW W k xdp ((ℓ : ℤ), -(r : ℤ)) c0 Q =
      Msum W {ω : MLR ℓ r | lenCode xdp (some ⟨ω.1, ℓ, r, ω.2⟩) = c0 ∧ Q (some ⟨ω.1, ℓ, r, ω.2⟩)} := by
  have := tsum_pastWords W hℓ hr hrk (fun o => if lenCode xdp o = c0 ∧ Q o then 1 else 0)
  unfold NW Msum
  convert this using 1
  · refine tsum_congr fun u => ?_
    by_cases h : wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw k u ∧ Lok u
    · by_cases h2 : hfun xdp u = c0 ∧ Q (clsAll u) <;> simp [h, h2, hfun]
    · have h' : ¬ (wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ hfun xdp u = c0 ∧ PastOKw k u ∧ Lok u ∧
          Q (clsAll u)) := fun ⟨a, _, b, c, _⟩ => h ⟨a, b, c⟩
      simp [h, h']
  · refine tsum_congr fun ω => ?_
    by_cases h : lenCode xdp (some ⟨ω.1, ℓ, r, ω.2⟩) = c0 ∧ Q (some ⟨ω.1, ℓ, r, ω.2⟩) <;> simp [h]

theorem lenCode_some (xdp : XDPKind) (x : MAll) :
    lenCode xdp (some x) = match geodLen? xdp x.2.2.2 with | none => 0 | some h => h + 1 := rfl

/-- Product form of Lemma 2.19 for abstract left/right/length functions on `M_{ℓ,r}`. -/
theorem indep_core (W : Weights) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (PL PR : MLR ℓ r → Option MAll) (G : MLR ℓ r → Option ℕ)
    (hae : 0 < W.massMLR ℓ r → ∀ᵐ ω ∂(W.lawMLR ℓ r), (G ω).isSome)
    (hind : 0 < W.massMLR ℓ r → ∀ (h : ℕ) (A B : Set (Option MAll)),
      ProbabilityTheory.cond (W.lawMLR ℓ r) (G ⁻¹' {some h}) (PL ⁻¹' A ∩ PR ⁻¹' B) =
        ProbabilityTheory.cond (W.lawMLR ℓ r) (G ⁻¹' {some h}) (PL ⁻¹' A) *
          ProbabilityTheory.cond (W.lawMLR ℓ r) (G ⁻¹' {some h}) (PR ⁻¹' B))
    (c0 : ℕ) (A B : Set (Option MAll)) :
    Msum W {ω | (match G ω with | none => 0 | some h => h + 1) = c0 ∧ PL ω ∈ A ∧ PR ω ∈ B} *
        Msum W {ω | (match G ω with | none => 0 | some h => h + 1) = c0} =
      Msum W {ω | (match G ω with | none => 0 | some h => h + 1) = c0 ∧ PL ω ∈ A} *
        Msum W {ω | (match G ω with | none => 0 | some h => h + 1) = c0 ∧ PR ω ∈ B} := by
  have hKt := massMLR_ne_top W hℓ hr
  by_cases hK0 : W.massMLR ℓ r = 0
  · have hz : ∀ s : Set (MLR ℓ r), Msum W s = 0 := fun s => by
      have h1 := Msum_mono W (Set.subset_univ s)
      rw [Msum_univ, hK0] at h1
      exact le_antisymm h1 bot_le
    simp [hz]
  · cases c0 with
    | zero =>
      have hN0 : Msum W {ω | G ω = none} = 0 := by
        have h1 : W.lawMLR ℓ r {ω | G ω = none} = 0 := by
          have hae' := hae (pos_iff_ne_zero.2 hK0)
          rw [ae_iff] at hae'
          simpa using hae'
        rw [lawMLR_apply] at h1
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd (ENNReal.inv_eq_zero.1 h) hKt
        · exact h
      have hz : ∀ s : Set (MLR ℓ r), s ⊆ {ω | G ω = none} → Msum W s = 0 := fun s hs =>
        le_antisymm (hN0 ▸ Msum_mono W hs) bot_le
      have hsub : ∀ s : Set (MLR ℓ r), s ⊆ {ω | (match G ω with | none => 0 | some h => h + 1) = 0} →
          Msum W s = 0 := by
        intro s hs
        refine hz s fun ω hω => ?_
        have := hs hω
        simp only [Set.mem_setOf_eq] at this ⊢
        cases hG : G ω with
        | none => rfl
        | some h => rw [hG] at this; simp at this
      have z1 := hsub {ω | (match G ω with | none => 0 | some h => h + 1) = 0 ∧ PL ω ∈ A ∧ PR ω ∈ B}
        (fun ω hω => hω.1)
      have z2 := hsub {ω | (match G ω with | none => 0 | some h => h + 1) = 0 ∧ PL ω ∈ A}
        (fun ω hω => hω.1)
      rw [z1, z2]
      simp
    | succ h =>
      have hset : ∀ T : Set (MLR ℓ r), {ω | (match G ω with | none => 0 | some h' => h' + 1) = h + 1 ∧ ω ∈ T} =
          G ⁻¹' {some h} ∩ T := by
        intro T; ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        cases hG : G ω <;> simp
      have hE : {ω | (match G ω with | none => 0 | some h' => h' + 1) = h + 1} = G ⁻¹' {some h} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
        cases hG : G ω <;> simp
      have e1 : {ω | (match G ω with | none => 0 | some h' => h' + 1) = h + 1 ∧ PL ω ∈ A ∧ PR ω ∈ B} =
          G ⁻¹' {some h} ∩ (PL ⁻¹' A ∩ PR ⁻¹' B) := by
        rw [← hset]; rfl
      have e2 : {ω | (match G ω with | none => 0 | some h' => h' + 1) = h + 1 ∧ PL ω ∈ A} =
          G ⁻¹' {some h} ∩ PL ⁻¹' A := by rw [← hset]; rfl
      have e3 : {ω | (match G ω with | none => 0 | some h' => h' + 1) = h + 1 ∧ PR ω ∈ B} =
          G ⁻¹' {some h} ∩ PR ⁻¹' B := by rw [← hset]; rfl
      rw [e1, e2, e3, hE]
      exact ratio_of_cond W hK0 hKt _ _ _ (hind (pos_iff_ne_zero.2 hK0) h A B)

theorem PastOKw_snd {k : ℕ} {u : List Step} (h : PastOKw k u) : -(k : ℤ) ≤ (wordVec u).2 := by
  have := h.2
  rwa [ZwalkN_eq_wordVec_of_mem (wordSeq_mem u)] at this

theorem NW_eq_zero_of_gt (W : Weights) {k : ℕ} (xdp : XDPKind) (z : ℤ × ℤ) (c0 : ℕ)
    (Q : Option MAll → Prop) (hz : z.2 < -(k : ℤ)) : NW W k xdp z c0 Q = 0 := by
  unfold NW
  refine ENNReal.tsum_eq_zero.2 fun u => ?_
  rw [if_neg]
  rintro ⟨h1, -, h3, -⟩
  have := PastOKw_snd h3
  rw [h1] at this
  omega

/-- Conditional independence of the two sides at the level of past-word weights (Lemma 2.19). -/
theorem NW_indep (W : Weights) (left : Bool) (xdp : XDPKind) {ℓ r k : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (c0 : ℕ) (A B : Set (Option MAll)) :
    NW W k xdp ((ℓ : ℤ), -(r : ℤ)) c0
        (fun o => o.bind (partL left xdp) ∈ A ∧ o.bind (partR left xdp) ∈ B) *
      NW W k xdp ((ℓ : ℤ), -(r : ℤ)) c0 (fun _ => True) =
    NW W k xdp ((ℓ : ℤ), -(r : ℤ)) c0 (fun o => o.bind (partL left xdp) ∈ A) *
      NW W k xdp ((ℓ : ℤ), -(r : ℤ)) c0 (fun o => o.bind (partR left xdp) ∈ B) := by
  by_cases hrk : r ≤ k
  · simp only [NW_eq_Msum W hℓ hr hrk, and_true]
    have key := fun (PL PR : MLR ℓ r → Option MAll) (hae : 0 < W.massMLR ℓ r → ∀ᵐ ω ∂(W.lawMLR ℓ r), (geodLen? xdp ω.2).isSome)
      (hind : 0 < W.massMLR ℓ r → ∀ (h : ℕ) (A B : Set (Option MAll)),
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
            (PL ⁻¹' A ∩ PR ⁻¹' B) =
          ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
            (PL ⁻¹' A) *
          ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
            (PR ⁻¹' B)) =>
      indep_core W hℓ hr PL PR (fun ω => geodLen? xdp ω.2) hae hind c0 A B
    cases left
    · have h219 := fun hC => lemma_2_19_rightmost W xdp ℓ r hℓ hr hC
      have := key (fun ω => partL false xdp ⟨ω.1, ℓ, r, ω.2⟩) (fun ω => partR false xdp ⟨ω.1, ℓ, r, ω.2⟩)
        (fun hC => by filter_upwards [(h219 hC).1] with ω hω using hω.2.2)
        (fun hC h A B => (h219 hC).2 h A B)
      exact this
    · have h219 := fun hC => lemma_2_19_leftmost W xdp ℓ r hℓ hr hC
      have := key (fun ω => partL true xdp ⟨ω.1, ℓ, r, ω.2⟩) (fun ω => partR true xdp ⟨ω.1, ℓ, r, ω.2⟩)
        (fun hC => by filter_upwards [(h219 hC).1] with ω hω using hω.2.2)
        (fun hC h A B => (h219 hC).2 h A B)
      exact this
  · have hz : ((ℓ : ℤ), -(r : ℤ)).2 < -(k : ℤ) := by simp; omega
    simp [NW_eq_zero_of_gt W xdp _ c0 _ hz]

end BipolarBusemann.Internal.Quadrant

end
