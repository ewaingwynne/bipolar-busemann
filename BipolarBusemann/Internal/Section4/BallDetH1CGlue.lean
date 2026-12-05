module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AChain2

/-!
# `h1`: the glued restriction with the flags of the new piece cleared (packet H1B-F)

The new piece `D` (for `h1`: `PrimeEdges ∪ ι '' left side`, the restriction of `M_{n,∞}` read in `M_{0,∞}`) carries a
flag set `X` of *old* edges (the consumed upper-left edges of `T`, which are missing stubs in `M_{n,∞}`).  In the glued
restriction to `Old ∪ D` these edges are present, so the glued restriction carries no flags.

* `restrPartIso_glue_flagged_clear`: `restrPartIso_glue_flagged` with output flags `∅`, when `X`, `X'` consist of old
  edges and the old edges have the same missing flags in the two stages.
* `restrPartIso_glue_ulchain_pred`: the shared edges read off as a first-return chain `P` (the upper-left list of `T`),
  anchored by the fact that the first return of the piece from the reverse dart of the last edge of `P` is the root
  dart (in both stages): the fixed darts propagate down `P` by injectivity of the first return.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

/-- **The partial isomorphism of the glued restrictions, the old flags of the new piece cleared.** -/
theorem restrPartIso_glue_flagged_clear {T S S' : KState} {D D' Sh X X' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r M R : ℕ} (hR : r + M + 1 ≤ R)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ Sh)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ Sh))
    (hfix : ∀ d, d < 2 * T.E.length → d / 2 ∈ Sh → SideReachId S D X ρ M d ∧ f₂ d = d)
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ Sh ∧ T.vt s = T.vt d)
    (hXold : ∀ e ∈ X, e < T.E.length) (hXold' : ∀ e ∈ X', e < T.E.length)
    (hflag : ∀ e, e < T.E.length →
      ((S'.E[e]?.map ERec.missing) = some true ↔ (S.E[e]?.map ERec.missing) = some true)) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) ∅ ({e | e < T.E.length} ∪ D') ∅ ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  classical
  have Sp := restrSpec_of_restrPartIso h₂
  obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
  have hρ : SideReachId S D X ρ 0 ρ := SideReachId.root K0
  have hρl := hρ.lt
  have hρ' : ρ' < 2 * S'.E.length ∧ ρ' / 2 ∈ D' := by
    have := Sp.mem ρ (hρ.mono (Nat.zero_le _)); rwa [Sp.root] at this
  obtain ⟨NG, AG, ⟨KG⟩⟩ := Internal.Section4.p41_exists_ksub G.gS ({e | e < T.E.length} ∪ D) ∅
    (r0 := ρ) ⟨hρl.1, Or.inr hρl.2⟩
  obtain ⟨NG', AG', ⟨KG'⟩⟩ := Internal.Section4.p41_exists_ksub G'.gS ({e | e < T.E.length} ∪ D') ∅
    (r0 := ρ') ⟨hρ'.1, Or.inr hρ'.2⟩
  have hle := G.le
  have hle' := G'.le
  -- basic facts
  have hnewD : ∀ x : Fin NG, ¬ (KG.e x).1 < 2 * T.E.length → (KG.e x).1 / 2 ∈ D := fun x hx =>
    (mem_oldUnion.1 (KG.e x).2.2).resolve_left hx
  have hshD : ∀ d, d < 2 * T.E.length → d / 2 ∈ D → d / 2 ∈ Sh := fun d hd h =>
    (hSh _ (by omega)).1 h
  have hshD' : ∀ d, d < 2 * T.E.length → d / 2 ∈ D' → d / 2 ∈ Sh := fun d hd h =>
    (hSh' _ (by omega)).1 h
  have hMR : M ≤ R := by omega
  have hNEW : ∀ d, SideReachId S D X ρ R d → 2 * T.E.length ≤ d → 2 * T.E.length ≤ f₂ d := by
    intro d hd hdn
    by_contra hcon
    have hlt : f₂ d < 2 * T.E.length := not_le.1 hcon
    obtain ⟨h1, h2⟩ := hfix (f₂ d) hlt (hshD' _ hlt (Sp.mem d hd).2)
    have := Sp.inj (f₂ d) d (h1.mono hMR) hd h2
    omega
  -- the reach claim
  have hcyc : ∀ (J : ℕ), M ≤ J → ∀ x0 x : Fin NG, AG.rot.SameCycle x0 x →
      ((KG.e x0).1 < 2 * T.E.length ∨ SideReachId S D X ρ J (KG.e x0).1) →
      ((KG.e x).1 < 2 * T.E.length ∨ SideReachId S D X ρ J (KG.e x).1) := by
    intro J hJ x0 x hsc h0
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · exact Or.inl hold
    right
    obtain ⟨i, rfl⟩ := hsc.exists_nat_pow_eq
    obtain ⟨t, -, -, ht, -⟩ := ksub_orbit KG x0 i
    have hxl := (KG.e ((AG.rot ^ i) x0)).2.1
    have hxD := hnewD _ hold
    rcases h0 with h0 | h0
    · obtain ⟨d₀, hd₀, hv⟩ := G.topOrbit _ _ t h0 ht (not_lt.1 hold)
      obtain ⟨s, hs, hsSh, hsv⟩ := hanc d₀ hd₀
      have hsr := (hfix s hs hsSh).1
      have hv2 := (Internal.Quadrant.rotIter_vt G.gS t _ (by omega) _ ht).2
      have hsS : s < 2 * S.E.length := by omega
      have hvv : S.vt s = S.vt (KG.e ((AG.rot ^ i) x0)).1 := by
        rw [G.vt s hs, hsv, ← G.vt d₀ (IsTop.lt G.gT hd₀), hv, hv2]
      have hsc' : (kmapCM S G.gS).rot.SameCycle ⟨s, hsS⟩ ⟨_, hxl⟩ := (Good.vt_eq_iff G.gS).1 hvv
      obtain ⟨t', ht'⟩ := hsc'.exists_nat_pow_eq
      have hr : S.rotIter? t' s = some (KG.e ((AG.rot ^ i) x0)).1 := by
        rw [rotIter_eq_pow_bh3 G.gS t' ⟨s, hsS⟩, ht']
      exact (hsr.orbit hr hxl hxD).mono hJ
    · exact h0.orbit ht hxl hxD
  have hRC : ∀ jj, ∀ x ∈ AG.Reach jj,
      (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D X ρ (jj + M) (KG.e x).1 := by
    intro jj
    induction jj with
    | zero =>
      intro x hx
      refine hcyc (0 + M) (by omega) AG.root x hx ?_
      rw [KG.root]
      exact Or.inr (hρ.mono (Nat.zero_le _))
    | succ jj ih =>
      rintro x (hx | ⟨e, he, hsc⟩)
      · rcases ih x hx with h | h
        · exact Or.inl h
        · exact Or.inr (h.mono (by omega))
      · refine hcyc (jj + 1 + M) (by omega) (AG.edgeInv e) x hsc ?_
        rw [KG.edgeInv]
        rcases ih e he with h | h
        · exact Or.inl (xor1_lt h)
        · exact Or.inr (h.xor.mono (by omega))
  have hRr : ∀ x ∈ AG.Reach r, (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D X ρ R (KG.e x).1 := by
    intro x hx
    rcases hRC r x hx with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono (by omega))
  have hK : ∀ x ∈ AG.Keep r, (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D X ρ R (KG.e x).1 := by
    rintro x (hx | ⟨e, he, rfl⟩)
    · exact hRr x hx
    · rw [KG.edgeInv]
      rcases hRC r e he with h | h
      · exact Or.inl (xor1_lt h)
      · exact Or.inr (h.xor.mono (by omega))
  have hKinj : ∀ a b : Fin NG, (KG.e a).1 = (KG.e b).1 → a = b := fun a b h =>
    KG.e.injective (Subtype.ext h)
  refine restrPartIso_of_dartMap_flagged KG KG' r _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hmem
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold]
      exact ⟨by omega, mem_oldUnion.2 (Or.inl hold)⟩
    · simp only [ite_eq_right hold]
      have := Sp.mem _ ((hK x hx).resolve_left hold)
      exact ⟨this.1, Or.inr this.2⟩
  · -- hinj
    intro x hx y hy hff
    apply hKinj
    by_cases hox : (KG.e x).1 < 2 * T.E.length <;> by_cases hoy : (KG.e y).1 < 2 * T.E.length
    · simpa only [ite_eq_left hox, ite_eq_left hoy] using hff
    · simp only [ite_eq_left hox, ite_eq_right hoy] at hff
      have := hNEW _ ((hK y hy).resolve_left hoy) (not_lt.1 hoy)
      omega
    · simp only [ite_eq_right hox, ite_eq_left hoy] at hff
      have := hNEW _ ((hK x hx).resolve_left hox) (not_lt.1 hox)
      omega
    · simp only [ite_eq_right hox, ite_eq_right hoy] at hff
      exact Sp.inj _ _ ((hK x hx).resolve_left hox) ((hK y hy).resolve_left hoy) hff
  · -- hnext
    intro x hx
    have hG := KG.stageNext x
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold]
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, T.leftNb (KG.e x).1 = some y₀ := ⟨_, leftNb_eq_rot G.gT ⟨_, hold⟩⟩
      have hy₀l := leftNb_lt G.gT hold hy₀
      by_cases htop : IsTop T (KG.e x).1
      · obtain ⟨s, a, hs, hsQ, ha, hnp, hnt⟩ :=
          exists_anchor_chain G.gT (Q := fun z => z / 2 ∈ Sh) htop (hanc _ htop)
        have hsD : s / 2 ∈ D := (hSh _ (by omega)).2 hsQ
        have hsD' : s / 2 ∈ D' := (hSh' _ (by omega)).2 hsQ
        obtain ⟨hsr, hsf⟩ := hfix s hs hsQ
        obtain ⟨ys, hys⟩ := hsr.exists_next
        have hnpD : ∀ i, 0 < i → i ≤ a → ∀ z, T.rotIter? i s = some z → z / 2 ∉ D := by
          intro i hi hia z hz hzD
          have hzl := (Internal.Quadrant.rotIter_vt G.gT i s hs z hz).1
          exact hnp i hi hia z hz (hshD z hzl hzD)
        have hnpD' : ∀ i, 0 < i → i ≤ a → ∀ z, T.rotIter? i s = some z → z / 2 ∉ D' := by
          intro i hi hia z hz hzD
          have hzl := (Internal.Quadrant.rotIter_vt G.gT i s hs z hz).1
          exact hnp i hi hia z hz (hshD' z hzl hzD)
        have key := G.top _ y₀ s ys a htop hy₀ hs hsD ha hnpD hnt hys
        have hys' : StageNext S' D' s (f₂ ys) := by
          have := Sp.next s (hsr.mono hMR) ys hys; rwa [hsf] at this
        have key' := G'.top _ y₀ s (f₂ ys) a htop hy₀ hs hsD' ha hnpD' hnt hys'
        have hysr : SideReachId S D X ρ R ys := (hsr.next hys).mono hMR
        by_cases hyo : ys < 2 * T.E.length
        · have hy : (KG.e (AG.rot x)).1 = y₀ := hG.unique (key.2 hyo)
          have hfy : f₂ ys = ys := (hfix ys hyo (hshD ys hyo hysr.lt.2)).2
          rw [hy, ite_eq_left hy₀l]
          exact key'.2 (by rw [hfy]; exact hyo)
        · have hy : (KG.e (AG.rot x)).1 = ys := hG.unique (key.1 (not_lt.1 hyo))
          rw [hy, ite_eq_right hyo]
          exact key'.1 (hNEW ys hysr (not_lt.1 hyo))
      · have hy : (KG.e (AG.rot x)).1 = y₀ := hG.unique (G.old _ y₀ hold htop hy₀)
        rw [hy, ite_eq_left hy₀l]
        exact G'.old _ y₀ hold htop hy₀
    · simp only [ite_eq_right hold]
      have hd := (hRr x hx).resolve_left hold
      obtain ⟨yd, hyd⟩ := hd.exists_next
      have hancD : ∀ d₀, IsTop T d₀ → S.vt d₀ = S.vt (KG.e x).1 →
          ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ D ∧ T.vt s = T.vt d₀ := by
        intro d₀ h₀ _
        obtain ⟨s, hs, hsQ, hsv⟩ := hanc d₀ h₀
        exact ⟨s, hs, (hSh _ (by omega)).2 hsQ, hsv⟩
      have hancD' : ∀ d₀, IsTop T d₀ → S'.vt d₀ = S'.vt (f₂ (KG.e x).1) →
          ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ D' ∧ T.vt s = T.vt d₀ := by
        intro d₀ h₀ _
        obtain ⟨s, hs, hsQ, hsv⟩ := hanc d₀ h₀
        exact ⟨s, hs, (hSh' _ (by omega)).2 hsQ, hsv⟩
      have key := G.new _ yd (not_lt.1 hold) hyd hd.lt.1 hancD
      have hyd' := Sp.next _ hd yd hyd
      have key' := G'.new _ (f₂ yd) (hNEW _ hd (not_lt.1 hold)) hyd' (Sp.mem _ hd).1 hancD'
      have hydr : SideReachId S D X ρ R yd := hd.next hyd
      by_cases hyo : yd < 2 * T.E.length
      · obtain ⟨d₀, y₀, htop, hv, hl, hn⟩ := key.2 hyo
        have hy : (KG.e (AG.rot x)).1 = y₀ := hG.unique hn
        have hfy : f₂ yd = yd := (hfix yd hyo (hshD yd hyo hydr.lt.2)).2
        obtain ⟨d₀', y₀', htop', hv', hl', hn'⟩ := key'.2 (by rw [hfy]; exact hyo)
        rw [hfy] at hv'
        have hdd : d₀' = d₀ := IsTop.vt_inj G.gT htop' htop (hv'.trans hv.symm)
        subst hdd
        rw [hl] at hl'
        have hyy := Option.some.inj hl'
        have hy₀l := leftNb_lt G.gT (IsTop.lt G.gT htop) hl
        rw [hy, ite_eq_left hy₀l, hyy]
        exact hn'
      · have hy : (KG.e (AG.rot x)).1 = yd := hG.unique (key.1 (not_lt.1 hyo))
        rw [hy, ite_eq_right hyo]
        exact key'.1 (hNEW yd hydr (not_lt.1 hyo))
  · -- hinv
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold, ite_eq_left (xor1_lt hold)]
    · have hn : ¬ (KG.e x).1 ^^^ 1 < 2 * T.E.length := fun h => hold (by
        have := xor1_lt h; rwa [xor1_xor1] at this)
      simp only [ite_eq_right hold, ite_eq_right hn]
      exact Sp.inv _ ((hRr x hx).resolve_left hold)
  · -- hpar
    intro x hx hnf
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold]
    · simp only [ite_eq_right hold]
      have hd := (hK x hx).resolve_left hold
      refine Sp.par _ hd ?_
      rintro (hX | hm)
      · have := hXold _ hX; omega
      · exact hnf (Or.inr hm)
  · -- hmiss
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold, Set.mem_empty_iff_false, false_or]
      exact hflag _ (by omega)
    · simp only [ite_eq_right hold, Set.mem_empty_iff_false, false_or]
      have hd := (hK x hx).resolve_left hold
      have h := Sp.miss _ hd
      have hn := hNEW _ hd (not_lt.1 hold)
      constructor
      · intro hm
        rcases h.1 (Or.inr hm) with hX | hm2
        · have := hXold _ hX; omega
        · exact hm2
      · intro hm
        rcases h.2 (Or.inr hm) with hX | hm2
        · have := hXold' _ hX; omega
        · exact hm2
  · -- hroot
    by_cases hold : ρ < 2 * T.E.length
    · simp only [ite_eq_left hold]
      rw [← Sp.root, (hfix ρ hold (hshD ρ hold hρl.2)).2]
    · simp only [ite_eq_right hold]
      exact Sp.root

/-- **The glued restrictions, the shared edges a first-return chain ending at the predecessor of the root.** -/
theorem restrPartIso_glue_ulchain_pred {T S S' : KState} {D D' X X' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r R : ℕ} (P : List ℕ) (hP : 1 ≤ P.length)
    (hR : r + P.length + 1 ≤ R) (hPlt : ∀ e ∈ P, e < T.E.length)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ P)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ P))
    (hpred : StageNext S D (2 * P[P.length - 1]'(by omega) + 1) ρ)
    (hpred' : StageNext S' D' (2 * P[P.length - 1]'(by omega) + 1) ρ')
    (hch : ∀ i (hi : i + 1 < P.length), StageNext S D (2 * P[i]'(by omega) + 1) (2 * P[i + 1]))
    (hch' : ∀ i (hi : i + 1 < P.length), StageNext S' D' (2 * P[i]'(by omega) + 1) (2 * P[i + 1]))
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ P ∧ T.vt s = T.vt d)
    (hXold : ∀ e ∈ X, e < T.E.length) (hXold' : ∀ e ∈ X', e < T.E.length)
    (hflag : ∀ e, e < T.E.length →
      ((S'.E[e]?.map ERec.missing) = some true ↔ (S.E[e]?.map ERec.missing) = some true)) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) ∅ ({e | e < T.E.length} ∪ D') ∅ ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  classical
  have Sp := restrSpec_of_restrPartIso h₂
  have hρ : SideReachId S D X ρ 0 ρ := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
    exact SideReachId.root K0
  have hle := G.le
  have hle' := G'.le
  have hPS : ∀ (i : ℕ) (hi : i < P.length), 2 * P[i] + 1 < 2 * S.E.length := fun i hi => by
    have := hPlt _ (List.getElem_mem hi); omega
  have hPD : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ D := fun i hi =>
    (hSh _ (hPlt _ (List.getElem_mem hi))).2 (List.getElem_mem hi)
  have hPD' : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ D' := fun i hi =>
    (hSh' _ (hPlt _ (List.getElem_mem hi))).2 (List.getElem_mem hi)
  -- the reverse darts, from the predecessor of the root downwards
  have key : ∀ k j (hj : j + 1 + k = P.length),
      SideReachId S D X ρ k (2 * P[j]'(by omega) + 1) ∧
        f₂ (2 * P[j]'(by omega) + 1) = 2 * P[j]'(by omega) + 1 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hjeq : j = P.length - 1 := by omega
      subst hjeq
      have hl : P.length - 1 < P.length := by omega
      have hpred0 := hpred
      obtain ⟨m, -, hm, -⟩ := hpred0
      obtain ⟨t, ht⟩ := rotIter_back G.gS (hPS _ hl) hm
      have hrj : SideReachId S D X ρ 0 (2 * P[P.length - 1]'(by omega) + 1) :=
        hρ.orbit ht (hPS _ hl) (by
          rw [show (2 * P[P.length - 1] + 1) / 2 = P[P.length - 1] by omega]; exact hPD _ hl)
      refine ⟨hrj, ?_⟩
      have h1 := Sp.next _ (hrj.mono (Nat.zero_le _)) _ hpred
      rw [Sp.root] at h1
      refine StageNext.inj_of_mem G'.gS ?_ ?_ h1 hpred'
      · exact Sp.mem _ (hrj.mono (Nat.zero_le _))
      · exact ⟨by have := hPlt _ (List.getElem_mem hl); omega,
          by rw [show (2 * P[P.length - 1] + 1) / 2 = P[P.length - 1] by omega]; exact hPD' _ hl⟩
    | succ k ih =>
      intro j hj
      obtain ⟨hr1, hf1⟩ := ih (j + 1) (by omega)
      have hjl : j + 1 < P.length := by omega
      have hjl' : j < P.length := by omega
      have hr : SideReachId S D X ρ (k + 1) (2 * P[j + 1]) := by
        have := hr1.xor; rwa [xor1_odd] at this
      have hf : f₂ (2 * P[j + 1]) = 2 * P[j + 1] := by
        have := Sp.inv _ (hr1.mono (by omega))
        rwa [xor1_odd, hf1, xor1_odd] at this
      obtain ⟨m, -, hm, -⟩ := hch j hjl
      obtain ⟨t, ht⟩ := rotIter_back G.gS (hPS j hjl') hm
      have hrj : SideReachId S D X ρ (k + 1) (2 * P[j]'(by omega) + 1) :=
        hr.orbit ht (hPS j hjl') (by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD j hjl')
      refine ⟨hrj, ?_⟩
      have h1 := Sp.next _ (hrj.mono (by omega)) _ (hch j hjl)
      rw [hf] at h1
      refine StageNext.inj_of_mem G'.gS ?_ ?_ h1 (hch' j hjl)
      · exact Sp.mem _ (hrj.mono (by omega))
      · exact ⟨by have := hPlt _ (List.getElem_mem hjl'); omega,
          by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD' j hjl'⟩
  have key2 : ∀ j (hj : j < P.length),
      (SideReachId S D X ρ P.length (2 * P[j]) ∧ f₂ (2 * P[j]) = 2 * P[j]) ∧
      (SideReachId S D X ρ P.length (2 * P[j] + 1) ∧ f₂ (2 * P[j] + 1) = 2 * P[j] + 1) := by
    intro j hj
    obtain ⟨hr, hf⟩ := key (P.length - 1 - j) j (by omega)
    refine ⟨⟨?_, ?_⟩, hr.mono (by omega), hf⟩
    · have := hr.xor; rw [xor1_odd] at this; exact this.mono (by omega)
    · have := Sp.inv _ (hr.mono (by omega))
      rwa [xor1_odd, hf, xor1_odd] at this
  refine restrPartIso_glue_flagged_clear (Sh := {e | e ∈ P}) (M := P.length) G G' hR h₂ hSh hSh' ?_ hanc
    hXold hXold' hflag
  intro d hd hdP
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hdP
  obtain ⟨hev, hod⟩ := key2 i hi
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · have hc : P[i] = c := by omega
    rw [← hc]; exact hev
  · have hc : P[i] = c := by omega
    rw [← hc]; exact hod

end KState

end BipolarBusemann

end
