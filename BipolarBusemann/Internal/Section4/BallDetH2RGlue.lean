module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaGlue

/-!
# `h2`: the two-piece gluing constructor with the compatibility hypotheses restricted to the glued ball
(packet H2-rest, gap 3/4 tool)

`restrPartIso_glue2w` is `restrPartIso_glue2` (`BallDetBetaGlue`) with the three compatibility hypotheses
`hagree` (the two piece isomorphisms agree on shared darts), `htA` and `htC` (the isomorphisms respect the type of
a dart) required **only for the darts of the radius-`(r+1)` reach of the glued restriction**, not for all darts of
the radius-`R` reaches of the pieces.  This is what the proof of `restrPartIso_glue2` uses (the three hypotheses are
only applied to darts of the glued ball).

Reason for the change: in `M̂'` a face of large left degree puts a far vertex of `β_n` at a bounded distance from the
root, and the same can happen in `M̂`; the two radius-`R` isomorphisms need not agree on shared darts of large
`β`-index which are in both radius-`R` reaches.  They do agree on the shared darts of bounded index, which is what
the glued ball of radius `r` sees (`R = r + I + 3`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball

namespace KState

/-- **The partial isomorphism of two pieces glued along a shared chain.** -/
theorem restrPartIso_glue2w {S S' : KState} (hS : Good S) (hS' : Good S') {C Xc A C' Xc' A' : Set ℕ}
    {ρC ρA ρC' ρA' : ℕ} {fC fA : ℕ → ℕ} {r R : ℕ}
    (hC : RestrPartIso R S S' C Xc C' Xc' ρC ρC' fC) (hA : RestrPartIso R S S' A ∅ A' ∅ ρA ρA' fA)
    (Lfwd : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∈ A → d % 2 = 0 → ∀ y, StageNext S C d y →
      StageNext S (C ∪ A) d y)
    (LinA : ∀ d, SideReachId S A ∅ ρA R d → ¬ (d / 2 ∈ C ∧ d % 2 = 0) → ∀ y, StageNext S A d y →
      StageNext S (C ∪ A) d y)
    (LinC : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∉ A → ∀ y, StageNext S C d y →
      (y ≠ ρC → StageNext S (C ∪ A) d y) ∧ (y = ρC → StageNext S (C ∪ A) d ρA))
    (Lfwd' : ∀ d, SideReachId S' C' Xc' ρC' R d → d / 2 ∈ A' → d % 2 = 0 → ∀ y, StageNext S' C' d y →
      StageNext S' (C' ∪ A') d y)
    (LinA' : ∀ d, SideReachId S' A' ∅ ρA' R d → ¬ (d / 2 ∈ C' ∧ d % 2 = 0) → ∀ y, StageNext S' A' d y →
      StageNext S' (C' ∪ A') d y)
    (LinC' : ∀ d, SideReachId S' C' Xc' ρC' R d → d / 2 ∉ A' → ∀ y, StageNext S' C' d y →
      (y ≠ ρC' → StageNext S' (C' ∪ A') d y) ∧ (y = ρC' → StageNext S' (C' ∪ A') d ρA'))
    (hXc : Xc ⊆ A) (hXc' : Xc' ⊆ A')
    (hreachA : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ A → SideReachId S A ∅ ρA (R - 1) d)
    (hreachC : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ C → SideReachId S C Xc ρC (R - 1) d)
    (hagree : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → SideReachId S C Xc ρC R d →
      SideReachId S A ∅ ρA R d → fC d = fA d)
    (htA : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → SideReachId S A ∅ ρA R d →
      (fA d / 2 ∈ C' ↔ d / 2 ∈ C))
    (htC : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → SideReachId S C Xc ρC R d → d / 2 ∉ A →
      fC d / 2 ∉ A')
    (hreachA' : ∀ d, SideReachId S A ∅ ρA R d → SideReachId S' A' ∅ ρA' R (fA d))
    (hreachC' : ∀ d, SideReachId S C Xc ρC R d → SideReachId S' C' Xc' ρC' R (fC d))
    (hpresA : ∀ d, SideReachId S A ∅ ρA R d → (S.E[d / 2]?.map ERec.missing) ≠ some true) :
    RestrPartIso r S S' (C ∪ A) ∅ (C' ∪ A') ∅ ρA ρA' (fun d => open Classical in if d / 2 ∈ A then fA d else fC d) := by
  classical
  have SpC := restrSpec_of_restrPartIso hC
  have SpA := restrSpec_of_restrPartIso hA
  have hρA : SideReachId S A ∅ ρA 0 ρA := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := hA
    exact SideReachId.root K0
  have hρC : SideReachId S C Xc ρC 0 ρC := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := hC
    exact SideReachId.root K0
  have hρAl := hρA.lt
  have hρA' : ρA' < 2 * S'.E.length ∧ ρA' / 2 ∈ A' := by
    have := SpA.mem ρA (hρA.mono (Nat.zero_le _)); rwa [SpA.root] at this
  obtain ⟨NG, AG, ⟨KG⟩⟩ := Internal.Section4.p41_exists_ksub hS (C ∪ A) ∅ (r0 := ρA)
    ⟨hρAl.1, Or.inr hρAl.2⟩
  obtain ⟨NG', AG', ⟨KG'⟩⟩ := Internal.Section4.p41_exists_ksub hS' (C' ∪ A') ∅ (r0 := ρA')
    ⟨hρA'.1, Or.inr hρA'.2⟩
  have hR1 : R - 1 ≤ R := Nat.sub_le _ _
  -- reach of the darts of the glued ball
  have hG : ∀ x ∈ AG.Keep r, SideReachId S (C ∪ A) ∅ ρA (r + 1) (KG.e x).1 := by
    rintro x (hx | ⟨e, he, rfl⟩)
    · exact ⟨NG, AG, KG, x, Reach_mono AG (Nat.le_succ r) hx, rfl⟩
    · exact ⟨NG, AG, KG, _, mem_Reach_succ_self AG he, rfl⟩
  have hGr : ∀ x ∈ AG.Reach r, SideReachId S (C ∪ A) ∅ ρA r (KG.e x).1 :=
    fun x hx => ⟨NG, AG, KG, x, hx, rfl⟩
  have hA1 : ∀ x ∈ AG.Keep r, (KG.e x).1 / 2 ∈ A → SideReachId S A ∅ ρA (R - 1) (KG.e x).1 :=
    fun x hx h => hreachA _ (hG x hx) h
  have hC1 : ∀ x ∈ AG.Keep r, (KG.e x).1 / 2 ∈ C → SideReachId S C Xc ρC (R - 1) (KG.e x).1 :=
    fun x hx h => hreachC _ (hG x hx) h
  have hCof : ∀ x : Fin NG, (KG.e x).1 / 2 ∉ A → (KG.e x).1 / 2 ∈ C := fun x h =>
    (KG.e x).2.2.resolve_right h
  have hKinj : ∀ a b : Fin NG, (KG.e a).1 = (KG.e b).1 → a = b := fun a b h =>
    KG.e.injective (Subtype.ext h)
  -- the value of `f` at a dart of `C` in both reaches
  have hfC : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → SideReachId S C Xc ρC R d →
      (d / 2 ∈ A → SideReachId S A ∅ ρA R d) →
      (if d / 2 ∈ A then fA d else fC d) = fC d := by
    intro d hdG hd hdA
    by_cases h : d / 2 ∈ A
    · rw [ite_eq_left h]; exact (hagree d hdG hd (hdA h)).symm
    · rw [ite_eq_right h]
  refine restrPartIso_of_dartMap_weak KG KG' r _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hmem
    intro x hx
    by_cases h : (KG.e x).1 / 2 ∈ A
    · simp only [ite_eq_left h]
      have := SpA.mem _ ((hA1 x hx h).mono hR1)
      exact ⟨this.1, Or.inr this.2⟩
    · simp only [ite_eq_right h]
      have := SpC.mem _ ((hC1 x hx (hCof x h)).mono hR1)
      exact ⟨this.1, Or.inl this.2⟩
  · -- hinj
    intro x hx y hy hff
    apply hKinj
    by_cases hxA : (KG.e x).1 / 2 ∈ A <;> by_cases hyA : (KG.e y).1 / 2 ∈ A
    · simp only [ite_eq_left hxA, ite_eq_left hyA] at hff
      exact SpA.inj _ _ ((hA1 x hx hxA).mono hR1) ((hA1 y hy hyA).mono hR1) hff
    · simp only [ite_eq_left hxA, ite_eq_right hyA] at hff
      exfalso
      have h1 := (SpA.mem _ ((hA1 x hx hxA).mono hR1)).2
      have h2 := htC _ (hG y hy) ((hC1 y hy (hCof y hyA)).mono hR1) hyA
      rw [hff] at h1
      exact h2 h1
    · simp only [ite_eq_right hxA, ite_eq_left hyA] at hff
      exfalso
      have h1 := (SpA.mem _ ((hA1 y hy hyA).mono hR1)).2
      have h2 := htC _ (hG x hx) ((hC1 x hx (hCof x hxA)).mono hR1) hxA
      rw [← hff] at h1
      exact h2 h1
    · simp only [ite_eq_right hxA, ite_eq_right hyA] at hff
      exact SpC.inj _ _ ((hC1 x hx (hCof x hxA)).mono hR1) ((hC1 y hy (hCof y hyA)).mono hR1) hff
  · -- hnext
    intro x hx
    have hGn := KG.stageNext x
    have hxK : x ∈ AG.Keep r := Or.inl hx
    have hyK : AG.rot x ∈ AG.Keep r := Or.inl ((Reach_rot_iff AG r x).1 hx)
    -- the value of `f` at the next dart, when it is a dart of `C` / of `A`
    have hfyC : (KG.e (AG.rot x)).1 / 2 ∈ C →
        (if (KG.e (AG.rot x)).1 / 2 ∈ A then fA (KG.e (AG.rot x)).1 else fC (KG.e (AG.rot x)).1) =
          fC (KG.e (AG.rot x)).1 := fun h =>
      hfC _ (hG _ hyK) ((hC1 _ hyK h).mono hR1) fun hA' => (hA1 _ hyK hA').mono hR1
    by_cases hxA : (KG.e x).1 / 2 ∈ A
    · simp only [ite_eq_left hxA]
      have hdA := (hA1 x hxK hxA).mono hR1
      by_cases hsh : (KG.e x).1 / 2 ∈ C ∧ (KG.e x).1 % 2 = 0
      · -- a forward shared dart
        have hdC := (hC1 x hxK hsh.1).mono hR1
        obtain ⟨yc, hyc⟩ := hdC.exists_next
        have hy : (KG.e (AG.rot x)).1 = yc := hGn.unique (Lfwd _ hdC hxA hsh.2 yc hyc)
        have hycC : yc / 2 ∈ C := by
          obtain ⟨_, _, _, _, h, _⟩ := hyc; exact h
        have hfd : fA (KG.e x).1 = fC (KG.e x).1 := (hagree _ (hG _ hxK) hdC hdA).symm
        have h1 := SpC.next _ hdC yc hyc
        have hd'C : fC (KG.e x).1 / 2 ∈ C' := (SpC.mem _ hdC).2
        have hd'A : fC (KG.e x).1 / 2 ∈ A' := by rw [← hfd]; exact (SpA.mem _ hdA).2
        have hpar : fC (KG.e x).1 % 2 = 0 := by
          rw [← hfd, SpA.par _ hdA (by
            rintro (h | h)
            · exact h
            · exact hpresA _ hdA h)]
          exact hsh.2
        have h2 := Lfwd' _ (hreachC' _ hdC) hd'A hpar _ h1
        rw [hfd]
        have := hfyC (by rw [hy]; exact hycC)
        rw [this, hy]
        exact h2
      · -- any other dart of `A`
        obtain ⟨ya, hya⟩ := hdA.exists_next
        have hy : (KG.e (AG.rot x)).1 = ya := hGn.unique (LinA _ hdA hsh ya hya)
        have hyaA : ya / 2 ∈ A := by
          obtain ⟨_, _, _, _, h, _⟩ := hya; exact h
        have h1 := SpA.next _ hdA ya hya
        have hsh' : ¬ (fA (KG.e x).1 / 2 ∈ C' ∧ fA (KG.e x).1 % 2 = 0) := by
          rintro ⟨h3, h4⟩
          apply hsh
          refine ⟨(htA _ (hG _ hxK) hdA).1 h3, ?_⟩
          rw [← SpA.par _ hdA (by
            rintro (h | h)
            · exact h
            · exact hpresA _ hdA h)]
          exact h4
        have h2 := LinA' _ (hreachA' _ hdA) hsh' _ h1
        rw [hy, ite_eq_left hyaA]
        exact h2
    · -- a dart of `C` only
      simp only [ite_eq_right hxA]
      have hdC := (hC1 x hxK (hCof x hxA)).mono hR1
      obtain ⟨yc, hyc⟩ := hdC.exists_next
      have hycr : SideReachId S C Xc ρC R yc := hdC.next hyc
      have hycC : yc / 2 ∈ C := by
          obtain ⟨_, _, _, _, h, _⟩ := hyc; exact h
      have h1 := SpC.next _ hdC yc hyc
      have hd' := htC _ (hG _ hxK) hdC hxA
      have key := LinC _ hdC hxA yc hyc
      have key' := LinC' _ (hreachC' _ hdC) hd' _ h1
      by_cases hroot : yc = ρC
      · have hy : (KG.e (AG.rot x)).1 = ρA := hGn.unique (key.2 hroot)
        rw [hy, ite_eq_left hρAl.2, SpA.root]
        exact key'.2 (by rw [hroot, SpC.root])
      · have hy : (KG.e (AG.rot x)).1 = yc := hGn.unique (key.1 hroot)
        have hne : fC yc ≠ ρC' := by
          intro h
          rw [← SpC.root] at h
          exact hroot (SpC.inj _ _ hycr (hρC.mono (Nat.zero_le _)) h)
        have := hfyC (by rw [hy]; exact hycC)
        rw [this, hy]
        exact key'.1 hne
  · -- hinv
    intro x hx
    have hxK : x ∈ AG.Keep r := Or.inl hx
    have hdiv : ((KG.e x).1 ^^^ 1) / 2 = (KG.e x).1 / 2 := xor1_div _
    by_cases hxA : (KG.e x).1 / 2 ∈ A
    · simp only [hdiv, ite_eq_left hxA]
      exact SpA.inv _ ((hA1 x hxK hxA).mono hR1)
    · simp only [hdiv, ite_eq_right hxA]
      exact SpC.inv _ ((hC1 x hxK (hCof x hxA)).mono hR1)
  · -- hpar
    intro x hx hnm
    by_cases hxA : (KG.e x).1 / 2 ∈ A
    · simp only [ite_eq_left hxA]
      exact SpA.par _ ((hA1 x hx hxA).mono hR1) hnm
    · simp only [ite_eq_right hxA]
      refine SpC.par _ ((hC1 x hx (hCof x hxA)).mono hR1) ?_
      rintro (h | h)
      · exact hxA (hXc h)
      · exact hnm (Or.inr h)
  · -- hmiss
    intro x hx
    by_cases hxA : (KG.e x).1 / 2 ∈ A
    · simp only [ite_eq_left hxA]
      exact SpA.miss _ ((hA1 x hx hxA).mono hR1)
    · simp only [ite_eq_right hxA]
      have hdC := (hC1 x hx (hCof x hxA)).mono hR1
      have h1 := SpC.miss _ hdC
      have h2 := htC _ (hG _ hx) hdC hxA
      constructor
      · rintro (h | h)
        · exact absurd h (Set.notMem_empty _)
        · rcases h1.1 (Or.inr h) with h3 | h3
          · exact absurd (hXc h3) hxA
          · exact Or.inr h3
      · rintro (h | h)
        · exact absurd h (Set.notMem_empty _)
        · rcases h1.2 (Or.inr h) with h3 | h3
          · exact absurd (hXc' h3) h2
          · exact Or.inr h3
  · -- hroot
    simp only [ite_eq_left hρAl.2]
    exact SpA.root


end KState

end BipolarBusemann

end
