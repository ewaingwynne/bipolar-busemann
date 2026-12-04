module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueStage
public import BipolarBusemann.Internal.Section4.BallDetGlueSpec
public import BipolarBusemann.Internal.Section4.Prop41LawBall

/-!
# `BallDet`, G4: the partial isomorphism of the glued restrictions (packet BALLDET-F)

* `GlueNext T S D`: the first-return rules of `S` to `Old ∪ D` (`stage_next_old/top/new`), as a package for an
  abstract pair of states; `glueNext_stage` is the instance `T = stageN ζ n`, `S = stageN ζ (n + j)`.
* `restrPartIso_glue`: **the corner-by-corner assembly.**  Let `S`, `S'` be two later stages of the same old stage
  `T`, with pieces `D`, `D'` and a radius-`R` partial isomorphism `f₂` of the restrictions to `D`, `D'`.  Assume
  that the old edges of the pieces are a common set `Sh` (shared edges), that `f₂` fixes the shared darts, which lie
  within distance `M` of the root in the piece, that every top dart of `T` has a shared dart at its vertex, that
  the flags of the old edges agree in `S` and `S'`, and that the new darts of the piece near the root are present.
  Then `f = id` on the old darts and `f₂` on the new darts is a partial isomorphism of radius `r`,
  `r + M + 1 ≤ R`, of the restrictions to `Old ∪ D` and `Old ∪ D'`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

/-- the first-return rules of the later state `S` to `Old ∪ D` -/
structure GlueNext (T S : KState) (D : Set ℕ) : Prop where
  gT : Good T
  gS : Good S
  le : T.E.length ≤ S.E.length
  vt : ∀ d, d < 2 * T.E.length → S.vt d = T.vt d
  old : ∀ x y₀, x < 2 * T.E.length → ¬ IsTop T x → T.leftNb x = some y₀ →
    StageNext S ({e | e < T.E.length} ∪ D) x y₀
  top : ∀ d y₀ s y a, IsTop T d → T.leftNb d = some y₀ → s < 2 * T.E.length → s / 2 ∈ D →
    T.rotIter? a s = some d → (∀ i, 0 < i → i ≤ a → ∀ z, T.rotIter? i s = some z → z / 2 ∉ D) →
    (∀ i, i < a → ∀ z, T.rotIter? i s = some z → ¬ IsTop T z) → StageNext S D s y →
    (2 * T.E.length ≤ y → StageNext S ({e | e < T.E.length} ∪ D) d y) ∧
      (y < 2 * T.E.length → StageNext S ({e | e < T.E.length} ∪ D) d y₀)
  new : ∀ x y, 2 * T.E.length ≤ x → StageNext S D x y → x < 2 * S.E.length →
    (∀ d, IsTop T d → S.vt d = S.vt x → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ D ∧ T.vt s = T.vt d) →
    (2 * T.E.length ≤ y → StageNext S ({e | e < T.E.length} ∪ D) x y) ∧
      (y < 2 * T.E.length → ∃ d y₀, IsTop T d ∧ T.vt d = T.vt y ∧ T.leftNb d = some y₀ ∧
        StageNext S ({e | e < T.E.length} ∪ D) x y₀)
  topOrbit : ∀ d z t, d < 2 * T.E.length → S.rotIter? t d = some z → 2 * T.E.length ≤ z →
    ∃ d₀, IsTop T d₀ ∧ S.vt d₀ = S.vt d

theorem glueNext_stage (ζ : ℕ → Step) (n j : ℕ) (D : Set ℕ) :
    GlueNext (stageN ζ n) (stageN ζ (n + j)) D where
  gT := good_stageN ζ n
  gS := good_stageN ζ (n + j)
  le := stageN_E_mono ζ (Nat.le_add_right n j)
  vt d hd := (sameStart_stageN ζ n j).vt_eq hd
  old x y₀ hx hT hy := stage_next_old ζ n j D hx hT hy
  top d y₀ s y a hd hy₀ hs hsD ha hnp hnt hy := stage_next_top ζ n j D hd hy₀ hs hsD ha hnp hnt hy
  new x y hx hy hxS hanc := stage_next_new ζ n j D hx hy hxS hanc
  topOrbit d z t hd hz hzn := by
    have hS := good_stageN ζ (n + j)
    have hle := stageN_E_mono ζ (Nat.le_add_right n j)
    have hdS : d < 2 * (stageN ζ (n + j)).E.length := by omega
    rw [rotIter_eq_pow_bh3 hS t ⟨d, hdS⟩] at hz
    have hz' := Option.some.inj hz
    rcases (glueSys_stage ζ n j).old_orbit (y := ⟨d, hdS⟩) hd t with ⟨i, -, hT⟩ | hO
    · refine ⟨_, hT, ?_⟩
      exact (Good.vt_sameCycle hS (x := ⟨d, hdS⟩) ⟨(i : ℤ), by rw [zpow_natCast]⟩).symm
    · rw [hz'] at hO; omega

/-- **The partial isomorphism of the glued restrictions.** -/
theorem restrPartIso_glue {T S S' : KState} {D D' Sh : Set ℕ} (G : GlueNext T S D) (G' : GlueNext T S' D')
    {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r M R : ℕ} (hR : r + M + 1 ≤ R)
    (h₂ : RestrPartIso R S S' D ∅ D' ∅ ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ Sh)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ Sh))
    (hfix : ∀ d, d < 2 * T.E.length → d / 2 ∈ Sh → SideReachId S D ∅ ρ M d ∧ f₂ d = d)
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ Sh ∧ T.vt s = T.vt d)
    (hflag : ∀ e, e < T.E.length →
      ((S'.E[e]?.map ERec.missing) = some true ↔ (S.E[e]?.map ERec.missing) = some true))
    (hpres : ∀ d, SideReachId S D ∅ ρ R d → 2 * T.E.length ≤ d →
      (S.E[d / 2]?.map ERec.missing) ≠ some true) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) ∅ ({e | e < T.E.length} ∪ D') ∅ ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  classical
  have Sp := restrSpec_of_restrPartIso h₂
  obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
  have hρ : SideReachId S D ∅ ρ 0 ρ := SideReachId.root K0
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
  have hNEW : ∀ d, SideReachId S D ∅ ρ R d → 2 * T.E.length ≤ d → 2 * T.E.length ≤ f₂ d := by
    intro d hd hdn
    by_contra hcon
    have hlt : f₂ d < 2 * T.E.length := not_le.1 hcon
    obtain ⟨h1, h2⟩ := hfix (f₂ d) hlt (hshD' _ hlt (Sp.mem d hd).2)
    have := Sp.inj (f₂ d) d (h1.mono hMR) hd h2
    omega
  -- the reach claim
  have hcyc : ∀ (J : ℕ), M ≤ J → ∀ x0 x : Fin NG, AG.rot.SameCycle x0 x →
      ((KG.e x0).1 < 2 * T.E.length ∨ SideReachId S D ∅ ρ J (KG.e x0).1) →
      ((KG.e x).1 < 2 * T.E.length ∨ SideReachId S D ∅ ρ J (KG.e x).1) := by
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
      (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D ∅ ρ (jj + M) (KG.e x).1 := by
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
  have hRr : ∀ x ∈ AG.Reach r, (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D ∅ ρ R (KG.e x).1 := by
    intro x hx
    rcases hRC r x hx with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono (by omega))
  have hK : ∀ x ∈ AG.Keep r, (KG.e x).1 < 2 * T.E.length ∨ SideReachId S D ∅ ρ R (KG.e x).1 := by
    rintro x (hx | ⟨e, he, rfl⟩)
    · exact hRr x hx
    · rw [KG.edgeInv]
      rcases hRC r e he with h | h
      · exact Or.inl (xor1_lt h)
      · exact Or.inr (h.xor.mono (by omega))
  have hKinj : ∀ a b : Fin NG, (KG.e a).1 = (KG.e b).1 → a = b := fun a b h =>
    KG.e.injective (Subtype.ext h)
  refine restrPartIso_of_dartMap KG KG' r _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        have hysr : SideReachId S D ∅ ρ R ys := (hsr.next hys).mono hMR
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
      have hydr : SideReachId S D ∅ ρ R yd := hd.next hyd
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
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold]
    · simp only [ite_eq_right hold]
      have hd := (hK x hx).resolve_left hold
      exact Sp.par _ hd (by
        rintro (h | h)
        · exact h
        · exact hpres _ hd (not_lt.1 hold) h)
  · -- hmiss
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold, Set.mem_empty_iff_false, false_or]
      exact hflag _ (by omega)
    · simp only [ite_eq_right hold]
      exact Sp.miss _ ((hK x hx).resolve_left hold)
  · -- hroot
    by_cases hold : ρ < 2 * T.E.length
    · simp only [ite_eq_left hold]
      rw [← Sp.root, (hfix ρ hold (hshD ρ hold hρl.2)).2]
    · simp only [ite_eq_right hold]
      exact Sp.root

end KState

end BipolarBusemann

end
