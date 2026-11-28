module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17iLen
public import BipolarBusemann.Internal.Section4.SliceClassCond

/-!
# Boundary lengths of the slice class from its outer-face darts (packet B10a-pre, deterministic counting)

`sliceMap_lens_of_outer` is a conditional helper (hypothesis `hout`: the outer-face description of the
restriction): if, at all large stages, the present darts of the external face of every `KSubDM` model of the
slice are exactly `2 p t` (`t < θ^-`), `2 q t + 1` (`t < θ`) and `2 b + 1` (`b` the boundary edge, if any), then
the class `c = sliceMap …` has `leftLen c = θ^-` and `rightLen c = θ + [b exists]`.  The remaining planar content
of `ae_sliceG_lengths` is the verification of `hout`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState DirectedDistances.PlanarMap Filter

/-- The darts of the claimed external face: forward darts of `p[0, θ^-)`, backward darts of `q[0, θ)`, and the
backward dart of the boundary edge `b` (if any). -/
def sliceOutDarts (p q : ℕ → ℕ) (θ : ℕ × ℕ) (bnd : Option ℕ) : Set ℕ :=
  {d | ∃ t < θ.1, d = 2 * p t} ∪ {d | ∃ t < θ.2, d = 2 * q t + 1} ∪ {d | ∃ b ∈ bnd, d = 2 * b + 1}

theorem ofRel_eq_some_spec {R : (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop} {c : MapWM}
    (h : MapWM.ofRel R = some c) :
    ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N)) (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic),
      R N M ∧ MapWM.mk M hM = c := by
  classical
  unfold MapWM.ofRel at h
  by_cases hex : ∃! c : MapWM, ∃ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic), R N M ∧ MapWM.mk M hM = c
  · rw [dif_pos hex] at h
    have := hex.choose_spec.1
    rw [Option.some.inj h] at this
    exact this
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- Counting the present darts of a model of the restriction: the models `K.e` identify the darts of `M` with
the darts of the stage whose edge lies in `D`; the darts satisfying `Q` form a set `P` of naturals. -/
theorem card_dart_eq {N : ℕ} {s : KState} {D : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KSubDM s D ∅ o M) (Q : Fin N → Prop) (P : ℕ → Prop)
    (hP : ∀ d, P d → d < 2 * s.E.length ∧ d / 2 ∈ D)
    (hQ : ∀ x, Q x ↔ P (K.e x).1) :
    Nat.card {x : Fin N // Q x} = Nat.card {d : ℕ // P d} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨(K.e x.1).1, (hQ x.1).1 x.2⟩
      invFun := fun d => ⟨K.e.symm ⟨d.1, hP d.1 d.2⟩, by
        rw [hQ]; simpa using d.2⟩
      left_inv := fun x => by simp
      right_inv := fun d => by simp }

theorem sliceMap_lens_of_outer (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) (o : ℕ)
    (bnd : Option ℕ) (c : MapWM)
    (hpa : ∀ t < θ.1, IsActiveEdge ζ (p t)) (hqa : ∀ t < θ.2, IsActiveEdge ζ (q t))
    (hba : ∀ b ∈ bnd, IsActiveEdge ζ b) (hbD : ∀ b ∈ bnd, b ∈ sliceDSet ζ p q θ R)
    (hpi : ∀ s < θ.1, ∀ t < θ.1, p s = p t → s = t)
    (hqi : ∀ s < θ.2, ∀ t < θ.2, q s = q t → s = t)
    (hbq : ∀ b ∈ bnd, ∀ t < θ.2, q t ≠ b)
    (hout : ∀ᶠ k in atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
      (K : KSubDM (stageN ζ k) (sliceDSet ζ p q θ R) ∅ o M) (x : Fin N),
        (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd)
    (hc : sliceMap ζ p q θ R o = some c) :
    mapLeftLen c = θ.1 ∧ mapRightLen c = θ.2 + (bnd.elim 0 fun _ => 1) := by
  obtain ⟨N, M, hM, hR, rfl⟩ := ofRel_eq_some_spec hc
  have hbnd : ∀ᶠ k in atTop, (∀ t < θ.1, 2 * p t < 2 * (stageN ζ k).E.length) ∧
      (∀ t < θ.2, 2 * q t + 1 < 2 * (stageN ζ k).E.length) ∧
      (∀ b ∈ bnd, 2 * b + 1 < 2 * (stageN ζ k).E.length) := by
    have ha : ∀ e, IsActiveEdge ζ e → ∀ᶠ k in atTop, e < (stageN ζ k).E.length := by
      rintro e ⟨j, rfl⟩
      filter_upwards [eventually_ge_atTop j] with k hk
      exact lt_of_lt_of_le (lamId_lt ζ j) (stageN_E_mono ζ hk)
    have h1 : ∀ᶠ k in atTop, ∀ t ∈ Finset.range θ.1, p t < (stageN ζ k).E.length :=
      (Filter.eventually_all_finset _).2 fun t ht => ha _ (hpa t (Finset.mem_range.1 ht))
    have h2 : ∀ᶠ k in atTop, ∀ t ∈ Finset.range θ.2, q t < (stageN ζ k).E.length :=
      (Filter.eventually_all_finset _).2 fun t ht => ha _ (hqa t (Finset.mem_range.1 ht))
    have h3 : ∀ᶠ k in atTop, ∀ b ∈ bnd.toFinset, b < (stageN ζ k).E.length :=
      (Filter.eventually_all_finset _).2 fun b hb => ha _ (hba b (by simpa using hb))
    filter_upwards [h1, h2, h3] with k a b c
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun e he => ?_⟩
    · have := a t (Finset.mem_range.2 ht); omega
    · have := b t (Finset.mem_range.2 ht); omega
    · have := c e (by simpa using he); omega
  obtain ⟨k, ⟨K⟩, hk, ⟨hb1, hb2, hb3⟩⟩ := (hR.and (hout.and hbnd)).exists
  have hoK := hk
  clear hk
  have hmemP : ∀ t < θ.1, p t ∈ sliceDSet ζ p q θ R := fun t ht => Or.inl (Or.inl ⟨t, ht, rfl⟩)
  have hmemQ : ∀ t < θ.2, q t ∈ sliceDSet ζ p q θ R := fun t ht => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  have hiff := hoK N M K
  simp only [sliceOutDarts, Set.mem_union, Set.mem_ofPred_eq] at hiff
  have hL : leftLen M = θ.1 := by
    unfold leftLen
    rw [card_dart_eq K (fun x => M.IsOuter x ∧ ¬M.missing x ∧ M.tail x)
      (fun d => ∃ t < θ.1, d = 2 * p t) ?_ ?_]
    · have e : Nat.card {d : ℕ // ∃ t < θ.1, d = 2 * p t} = Nat.card (Fin θ.1) := by
        refine Nat.card_congr (Equiv.symm (Equiv.ofBijective
          (fun t : Fin θ.1 => (⟨2 * p t.1, t.1, t.2, rfl⟩ : {d : ℕ // ∃ t < θ.1, d = 2 * p t})) ⟨?_, ?_⟩))
        · intro a b hab
          have := congrArg Subtype.val hab
          exact Fin.ext (hpi a.1 a.2 b.1 b.2 (by simpa using this))
        · rintro ⟨d, t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
      rw [e, Nat.card_fin]
    · rintro d ⟨t, ht, rfl⟩
      refine ⟨hb1 t ht, ?_⟩
      show (2 * p t) / 2 ∈ _
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact hmemP t ht
    · intro x
      constructor
      · rintro ⟨ho, hm, ht⟩
        have hev := ((K.tail x).1 ht).1
        rcases (hiff x).1 ⟨ho, hm⟩ with (⟨t, ht', h⟩ | ⟨t, ht', h⟩) | ⟨b, hb, h⟩
        · exact ⟨t, ht', h⟩
        · omega
        · omega
      · rintro ⟨t, ht, h⟩
        have := (hiff x).2 (Or.inl (Or.inl ⟨t, ht, h⟩))
        exact ⟨this.1, this.2, (K.tail x).2 ⟨by omega, this.2⟩⟩
  have hR : rightLen M = θ.2 + (bnd.elim 0 fun _ => 1) := by
    unfold rightLen
    rw [card_dart_eq K (fun x => M.IsOuter x ∧ ¬M.missing x ∧ ¬ M.tail x)
      (fun d => (∃ t < θ.2, d = 2 * q t + 1) ∨ ∃ b ∈ bnd, d = 2 * b + 1) ?_ ?_]
    · let g : Fin θ.2 ⊕ ↥bnd.toFinset → {d : ℕ // (∃ t < θ.2, d = 2 * q t + 1) ∨ ∃ b ∈ bnd, d = 2 * b + 1} :=
        Sum.elim (fun t => ⟨2 * q t.1 + 1, Or.inl ⟨t.1, t.2, rfl⟩⟩)
          (fun b => ⟨2 * b.1 + 1, Or.inr ⟨b.1, Option.mem_toFinset.1 b.2, rfl⟩⟩)
      have hg : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · rintro (a | a) (b | b) hab
          · have := congrArg Subtype.val hab
            simp only [g, Sum.elim_inl] at this
            exact congrArg Sum.inl (Fin.ext (hqi a.1 a.2 b.1 b.2 (by omega)))
          · have := congrArg Subtype.val hab
            simp only [g, Sum.elim_inl, Sum.elim_inr] at this
            exact absurd (by omega : q a.1 = b.1) (hbq b.1 (Option.mem_toFinset.1 b.2) a.1 a.2)
          · have := congrArg Subtype.val hab
            simp only [g, Sum.elim_inl, Sum.elim_inr] at this
            exact absurd (by omega : q b.1 = a.1) (hbq a.1 (Option.mem_toFinset.1 a.2) b.1 b.2)
          · have := congrArg Subtype.val hab
            simp only [g, Sum.elim_inr] at this
            exact congrArg Sum.inr (Subtype.ext (by omega))
        · rintro ⟨d, ⟨t, ht, rfl⟩ | ⟨b, hb, rfl⟩⟩
          · exact ⟨Sum.inl ⟨t, ht⟩, rfl⟩
          · exact ⟨Sum.inr ⟨b, Option.mem_toFinset.2 hb⟩, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum, Nat.card_fin,
        Nat.card_eq_fintype_card, Fintype.card_coe, Option.card_toFinset]
      cases bnd <;> rfl
    · rintro d (⟨t, ht, rfl⟩ | ⟨b, hb, rfl⟩)
      · refine ⟨hb2 t ht, ?_⟩
        show (2 * q t + 1) / 2 ∈ _
        have : (2 * q t + 1) / 2 = q t := by omega
        rw [this]; exact hmemQ t ht
      · refine ⟨hb3 b hb, ?_⟩
        show (2 * b + 1) / 2 ∈ _
        have : (2 * b + 1) / 2 = b := by omega
        rw [this]; exact hbD b hb
    · intro x
      constructor
      · rintro ⟨ho, hm, ht⟩
        rcases (hiff x).1 ⟨ho, hm⟩ with (⟨t, ht', h⟩ | ⟨t, ht', h⟩) | ⟨b, hb, h⟩
        · exact absurd ((K.tail x).2 ⟨by omega, hm⟩) ht
        · exact Or.inl ⟨t, ht', h⟩
        · exact Or.inr ⟨b, hb, h⟩
      · intro h
        have hm : (M.IsOuter x ∧ ¬M.missing x) := by
          apply (hiff x).2
          rcases h with ⟨t, ht, h⟩ | ⟨b, hb, h⟩
          · exact Or.inl (Or.inr ⟨t, ht, h⟩)
          · exact Or.inr ⟨b, hb, h⟩
        refine ⟨hm.1, hm.2, fun ht => ?_⟩
        have := ((K.tail x).1 ht).1
        rcases h with ⟨t, ht, h⟩ | ⟨b, hb, h⟩ <;> omega
  exact ⟨by rw [mapLeftLen_mk, hL], by rw [mapRightLen_mk, hR]⟩

end BipolarBusemann.Internal.Section4

end
