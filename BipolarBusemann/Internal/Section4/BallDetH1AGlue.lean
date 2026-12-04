module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueChain

/-!
# `h1`, pre-step 1: the glued restriction with flags on the new piece (packet H1-pre)

Flagged copies of `restrPartIso_of_dartMap`, `restrPartIso_glue`, `restrPartIso_glue_chain`.  The pieces `D`, `D'`
carry flag sets `X`, `X'` (edges treated as missing, in addition to the edges that are missing in the stages), and the
glued restrictions to `Old ∪ D`, `Old ∪ D'` keep the same flags `X`, `X'`.

* `restrPartIso_of_dartMap_flagged`: the parity hypothesis is only required at unflagged darts.
* `restrPartIso_glue_flagged`: the flags of the old edges are compared by `hflag` (the old edges may belong to `X`,
  `X'`); on the new darts the flags are those of the piece.  No `hpres` hypothesis is needed: a flagged new dart needs
  no parity.
* `restrPartIso_glue_chain_flagged`: the same with the shared edges read off as a first-return chain.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

/-- **A dart map commuting with the first returns is a partial isomorphism of the restrictions** (flagged version:
parity is only asked of unflagged darts). -/
theorem restrPartIso_of_dartMap_flagged {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' N N' : ℕ} {A : RFMap N}
    {A' : RFMap N'} (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A') (r : ℕ) (f : ℕ → ℕ)
    (hmem : ∀ x ∈ A.Keep r, f (K.e x).1 < 2 * s'.E.length ∧ f (K.e x).1 / 2 ∈ D')
    (hinj : ∀ x ∈ A.Keep r, ∀ y ∈ A.Keep r, f (K.e x).1 = f (K.e y).1 → x = y)
    (hnext : ∀ x ∈ A.Reach r, StageNext s' D' (f (K.e x).1) (f (K.e (A.rot x)).1))
    (hinv : ∀ x ∈ A.Reach r, f ((K.e x).1 ^^^ 1) = f (K.e x).1 ^^^ 1)
    (hpar : ∀ x ∈ A.Keep r,
      ¬ ((K.e x).1 / 2 ∈ X ∨ (s.E[(K.e x).1 / 2]?.map ERec.missing) = some true) →
        f (K.e x).1 % 2 = (K.e x).1 % 2)
    (hmiss : ∀ x ∈ A.Keep r,
      ((f (K.e x).1 / 2 ∈ X' ∨ (s'.E[f (K.e x).1 / 2]?.map ERec.missing) = some true) ↔
        ((K.e x).1 / 2 ∈ X ∨ (s.E[(K.e x).1 / 2]?.map ERec.missing) = some true)))
    (hroot : f ρ = ρ') :
    RestrPartIso r s s' D X D' X' ρ ρ' f := by
  classical
  let ι : Fin N → Fin N' := fun x =>
    if h : f (K.e x).1 < 2 * s'.E.length ∧ f (K.e x).1 / 2 ∈ D' then K'.e.symm ⟨f (K.e x).1, h⟩
    else A'.root
  have hι : ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = f (K.e x).1 := by
    intro x hx
    simp only [ι, dif_pos (hmem x hx)]
    simp
  have hK'inj : ∀ a b, (K'.e a).1 = (K'.e b).1 → a = b := fun a b h => K'.e.injective (Subtype.ext h)
  have hrk : ∀ x ∈ A.Reach r, x ∈ A.Keep r := fun x hx => Or.inl hx
  have hmissEq : ∀ x ∈ A.Keep r, A'.missing (ι x) = A.missing x := by
    intro x hx
    have h1 := K.missing x
    have h2 := K'.missing (ι x)
    rw [hι x hx] at h2
    exact Bool.eq_iff_iff.2 (h2.trans ((hmiss x hx).trans h1.symm))
  refine ⟨N, N', A, A', K, K', ι, ⟨?_, ?_, ?_, hmissEq, ?_, ?_⟩, hι⟩
  · intro x hx y hy hxy
    apply hinj x hx y hy
    rw [← hι x hx, ← hι y hy, hxy]
  · intro x hx
    apply hK'inj
    have hrx : A.rot x ∈ A.Keep r := hrk _ ((Reach_rot_iff A r x).1 hx)
    rw [hι _ hrx]
    obtain ⟨m, hm, hr1, hy1, hy2, hmin⟩ := hnext x hx
    obtain ⟨m', hm', hr', hmin'⟩ := K'.rot (ι x)
    rw [hι x (hrk x hx)] at hr' hmin'
    exact firstRet_unique hr1 hr' ⟨hy1, hy2⟩ (K'.e (A'.rot (ι x))).2 hmin hmin' hm hm'
  · intro x hx
    apply hK'inj
    have hix : A.edgeInv x ∈ A.Keep r := Or.inr ⟨x, hx, rfl⟩
    rw [hι _ hix, K'.edgeInv, hι x (hrk x hx), K.edgeInv, hinv x hx]
  · intro x hx
    have h1 := K.tail x
    have h2 := K'.tail (ι x)
    rw [hι x hx, hmissEq x hx] at h2
    by_cases hm : A.missing x = false
    · have hnf : ¬ ((K.e x).1 / 2 ∈ X ∨ (s.E[(K.e x).1 / 2]?.map ERec.missing) = some true) := by
        intro h
        have := (K.missing x).2 h
        rw [hm] at this
        exact absurd this (by simp)
      rw [hpar x hx hnf] at h2
      exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
    · have hm' : A.missing x = true := by simpa using hm
      have hn : ¬ (A.tail x = true) := by
        intro h; have := (h1.1 h).2; rw [hm'] at this; exact absurd this (by simp)
      have hn' : ¬ (A'.tail (ι x) = true) := by
        intro h; have := (h2.1 h).2; rw [hm'] at this; exact absurd this (by simp)
      simp only [Bool.not_eq_true] at hn hn'
      rw [hn, hn']
  · apply hK'inj
    rw [hι _ (hrk _ (root_mem_Reach A r)), K.root, K'.root, hroot]

/-- **The partial isomorphism of the glued restrictions, with flags on the new piece.** -/
theorem restrPartIso_glue_flagged {T S S' : KState} {D D' Sh X X' : Set ℕ} (G : GlueNext T S D) (G' : GlueNext T S' D')
    {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r M R : ℕ} (hR : r + M + 1 ≤ R)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ Sh)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ Sh))
    (hfix : ∀ d, d < 2 * T.E.length → d / 2 ∈ Sh → SideReachId S D X ρ M d ∧ f₂ d = d)
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ Sh ∧ T.vt s = T.vt d)
    (hflag : ∀ e, e < T.E.length →
      ((e ∈ X' ∨ (S'.E[e]?.map ERec.missing) = some true) ↔ (e ∈ X ∨ (S.E[e]?.map ERec.missing) = some true))) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) X ({e | e < T.E.length} ∪ D') X' ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  classical
  have Sp := restrSpec_of_restrPartIso h₂
  obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
  have hρ : SideReachId S D X ρ 0 ρ := SideReachId.root K0
  have hρl := hρ.lt
  have hρ' : ρ' < 2 * S'.E.length ∧ ρ' / 2 ∈ D' := by
    have := Sp.mem ρ (hρ.mono (Nat.zero_le _)); rwa [Sp.root] at this
  obtain ⟨NG, AG, ⟨KG⟩⟩ := Internal.Section4.p41_exists_ksub G.gS ({e | e < T.E.length} ∪ D) X
    (r0 := ρ) ⟨hρl.1, Or.inr hρl.2⟩
  obtain ⟨NG', AG', ⟨KG'⟩⟩ := Internal.Section4.p41_exists_ksub G'.gS ({e | e < T.E.length} ∪ D') X'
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
      exact Sp.par _ hd hnf
  · -- hmiss
    intro x hx
    by_cases hold : (KG.e x).1 < 2 * T.E.length
    · simp only [ite_eq_left hold]
      exact hflag _ (by omega)
    · simp only [ite_eq_right hold]
      exact Sp.miss _ ((hK x hx).resolve_left hold)
  · -- hroot
    by_cases hold : ρ < 2 * T.E.length
    · simp only [ite_eq_left hold]
      rw [← Sp.root, (hfix ρ hold (hshD ρ hold hρl.2)).2]
    · simp only [ite_eq_right hold]
      exact Sp.root

theorem restrPartIso_glue_chain_flagged {T S S' : KState} {D D' X X' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r R : ℕ} (L : List ℕ) (hL : 0 < L.length)
    (hR : r + L.length + 1 ≤ R)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ L)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ L))
    (h0 : StageNext S D ρ (2 * L[0])) (h0' : StageNext S' D' ρ' (2 * L[0]))
    (hch : ∀ i (hi : i + 1 < L.length), StageNext S D (2 * L[i] + 1) (2 * L[i + 1]))
    (hch' : ∀ i (hi : i + 1 < L.length), StageNext S' D' (2 * L[i] + 1) (2 * L[i + 1]))
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ L ∧ T.vt s = T.vt d)
    (hflag : ∀ e, e < T.E.length →
      ((e ∈ X' ∨ (S'.E[e]?.map ERec.missing) = some true) ↔ (e ∈ X ∨ (S.E[e]?.map ERec.missing) = some true))) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) X ({e | e < T.E.length} ∪ D') X' ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  have Sp := restrSpec_of_restrPartIso h₂
  have hρ : SideReachId S D X ρ 0 ρ := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
    exact SideReachId.root K0
  have key : ∀ i (hi : i < L.length), SideReachId S D X ρ i (2 * L[i]) ∧ f₂ (2 * L[i]) = 2 * L[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨hρ.next h0, ?_⟩
      have h1 := Sp.next ρ (hρ.mono (Nat.zero_le _)) _ h0
      rw [Sp.root] at h1
      exact h1.unique h0'
    | succ i ih =>
      intro hi
      obtain ⟨hr, hf⟩ := ih (by omega)
      have hx : SideReachId S D X ρ (i + 1) (2 * L[i] + 1) := by
        have := hr.xor; rwa [xor1_even] at this
      have hfx : f₂ (2 * L[i] + 1) = 2 * L[i] + 1 := by
        have := Sp.inv _ (hr.mono (by omega))
        rwa [xor1_even, hf, xor1_even] at this
      refine ⟨hx.next (hch i hi), ?_⟩
      have h1 := Sp.next _ (hx.mono (by omega)) _ (hch i hi)
      rw [hfx] at h1
      exact h1.unique (hch' i hi)
  refine restrPartIso_glue_flagged (Sh := {e | e ∈ L}) (M := L.length) G G' hR h₂ hSh hSh' ?_ hanc hflag
  intro d hd hdL
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hdL
  obtain ⟨hr, hf⟩ := key i hi
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · have hc : L[i] = c := by omega
    rw [← hc]
    exact ⟨hr.mono (by omega), hf⟩
  · have hc : L[i] = c := by omega
    rw [← hc]
    refine ⟨?_, ?_⟩
    · have := hr.xor; rw [xor1_even] at this
      exact this.mono (by omega)
    · have := Sp.inv _ (hr.mono (by omega))
      rwa [xor1_even, hf, xor1_even] at this

end KState

end BipolarBusemann

end
