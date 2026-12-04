module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2RReach

/-!
# `h2`: reach bookkeeping of the glued restriction (packet H2-rest, gap 4, abstract form)

* `sideReach_induction`: an induction principle for the radius-`j` reach of a restriction, on dart ids (closure under
  the first return and under `d ↦ d xor 1` with radius `+1`).
* `glued_reach_bound`: with the rotation law of `restrPartIso_glue2`, a dart of `C ∪ A` in the radius-`j` reach of the
  glued restriction (rooted at the root `ρA` of `A`) that is a dart of `A` (resp. `C`) lies in the radius-`(j + B)`
  reach of `A` (resp. `C`), if the shared darts of the radius-`(r+1)` reach of the glued restriction lie in the
  radius-`B` reach of both pieces.  The proof is the observation that the first return of `C ∪ A` stays in `A` from a
  dart of `A` that is not a forward shared dart, stays in `C` from a forward shared dart or a dart of `C` only, and
  jumps to `ρA` only at the root dart of `C`; so only shared darts connect the two pieces.
* `glued_reach_R1`: the hypotheses `hreachA`, `hreachC` of `restrPartIso_glue2` for `R = r + B + 2`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball Equiv

/-- **Induction principle for the reach of a restriction (dart ids).** -/
theorem sideReach_induction {s : KState} {D X : Set ℕ} {ρ : ℕ} (P : ℕ → ℕ → Prop)
    (hroot : P 0 ρ)
    (hnext : ∀ j d y, SideReachId s D X ρ j d → P j d → StageNext s D d y → P j y)
    (hxor : ∀ j d, SideReachId s D X ρ j d → P j d → P (j + 1) (d ^^^ 1))
    (hmono : ∀ j d, SideReachId s D X ρ j d → P j d → P (j + 1) d) :
    ∀ j d, SideReachId s D X ρ j d → P j d := by
  intro j d hd
  obtain ⟨N, A, K, x, hx, rfl⟩ := hd
  have hid : ∀ j (z : Fin N), z ∈ A.Reach j → SideReachId s D X ρ j (K.e z).1 :=
    fun j z hz => ⟨N, A, K, z, hz, rfl⟩
  -- the orbit steps
  have orbit : ∀ j (z0 : Fin N), z0 ∈ A.Reach j → P j (K.e z0).1 →
      ∀ i : ℕ, P j (K.e ((A.rot ^ i) z0)).1 := by
    intro j z0 hz0 hP i
    induction i with
    | zero => simpa using hP
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hnext j _ _ (hid j _ (Reach_rot_pow A j hz0 i)) ih (K.stageNext _)
  have main : ∀ j (z : Fin N), z ∈ A.Reach j → P j (K.e z).1 := by
    intro j
    induction j with
    | zero =>
      intro z hz
      obtain ⟨i, hi⟩ := hz.exists_nat_pow_eq
      rw [← hi]
      exact orbit 0 A.root (root_mem_Reach A 0) (by rw [K.root]; exact hroot) i
    | succ j ih =>
      intro z hz
      rcases hz with hz | ⟨e, he, hz⟩
      · exact hmono j _ (hid j z hz) (ih z hz)
      · obtain ⟨i, hi⟩ := hz.exists_nat_pow_eq
        rw [← hi]
        have h1 : A.edgeInv e ∈ A.Reach (j + 1) := mem_Reach_succ_self A he
        have h2 : P (j + 1) (K.e (A.edgeInv e)).1 := by
          rw [K.edgeInv]; exact hxor j _ (hid j e he) (ih e he)
        exact orbit (j + 1) _ h1 h2 i
  exact main j x hx

/-- **Reach bookkeeping (abstract form).**  Let `S` be a stage, `C`, `A` two sets of edges with roots `ρC`, `ρA`,
satisfying the rotation law of `restrPartIso_glue2` at all darts of the radius-`R` reaches of the pieces.  Suppose
that the shared darts of the radius-`(r+1)` reach of the glued restriction `C ∪ A` (rooted at `ρA`) lie in the
radius-`B` reach of both pieces and `r + 1 + B ≤ R`.  Then every dart of the radius-`j` reach of `C ∪ A`,
`j ≤ r + 1`, that is a dart of `A` (resp. `C`) lies in the radius-`(j + B)` reach of `A` (resp. `C`). -/
theorem glued_reach_bound {S : KState} {C Xc A : Set ℕ} {ρC ρA r B R : ℕ} (hRB : r + 1 + B ≤ R)
    (hρA : SideReachId S A ∅ ρA 0 ρA) (hρG : SideReachId S (C ∪ A) ∅ ρA 0 ρA)
    (hshared : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ C → d / 2 ∈ A →
      SideReachId S A ∅ ρA B d ∧ SideReachId S C Xc ρC B d)
    (Lfwd : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∈ A → d % 2 = 0 → ∀ y, StageNext S C d y →
      StageNext S (C ∪ A) d y)
    (LinA : ∀ d, SideReachId S A ∅ ρA R d → ¬ (d / 2 ∈ C ∧ d % 2 = 0) → ∀ y, StageNext S A d y →
      StageNext S (C ∪ A) d y)
    (LinC : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∉ A → ∀ y, StageNext S C d y →
      (y ≠ ρC → StageNext S (C ∪ A) d y) ∧ (y = ρC → StageNext S (C ∪ A) d ρA)) :
    ∀ j, j ≤ r + 1 → ∀ d, SideReachId S (C ∪ A) ∅ ρA j d →
      (d / 2 ∈ A → SideReachId S A ∅ ρA (j + B) d) ∧ (d / 2 ∈ C → SideReachId S C Xc ρC (j + B) d) := by
  have hmonoG : ∀ j d, j ≤ r + 1 → SideReachId S (C ∪ A) ∅ ρA j d →
      SideReachId S (C ∪ A) ∅ ρA (r + 1) d := fun j d hj h => h.mono hj
  have key := sideReach_induction (s := S) (D := C ∪ A) (X := ∅) (ρ := ρA)
    (fun j d => j ≤ r + 1 → (d / 2 ∈ A → SideReachId S A ∅ ρA (j + B) d) ∧
      (d / 2 ∈ C → SideReachId S C Xc ρC (j + B) d)) ?_ ?_ ?_ ?_
  · intro j hj d hd
    exact key j d hd hj
  · -- root
    intro _
    refine ⟨fun _ => hρA.mono (by omega), fun hC => ?_⟩
    exact (hshared ρA (hρG.mono (by omega)) hC hρA.lt.2).2.mono (by omega)
  · -- next
    intro j d y hG hP hn hj
    obtain ⟨hAd, hCd⟩ := hP hj
    have hGy : SideReachId S (C ∪ A) ∅ ρA j y := hG.next hn
    have sh : y / 2 ∈ C → y / 2 ∈ A → SideReachId S A ∅ ρA (j + B) y ∧ SideReachId S C Xc ρC (j + B) y :=
      fun h1 h2 => ⟨(hshared y (hGy.mono hj) h1 h2).1.mono (by omega),
        (hshared y (hGy.mono hj) h1 h2).2.mono (by omega)⟩
    have hdmem := hG.lt.2
    by_cases hdA : d / 2 ∈ A
    · by_cases hsh : d / 2 ∈ C ∧ d % 2 = 0
      · have dC := hCd hsh.1
        obtain ⟨yC, hyC⟩ := dC.exists_next
        have hy : y = yC := hn.unique (Lfwd d (dC.mono (by omega)) hdA hsh.2 yC hyC)
        subst hy
        have hyCm : y / 2 ∈ C := by obtain ⟨_, _, _, _, h, _⟩ := hyC; exact h
        exact ⟨fun h => (sh hyCm h).1, fun _ => dC.next hyC⟩
      · have dA := hAd hdA
        obtain ⟨yA, hyA⟩ := dA.exists_next
        have hy : y = yA := hn.unique (LinA d (dA.mono (by omega)) hsh yA hyA)
        subst hy
        have hyAm : y / 2 ∈ A := by obtain ⟨_, _, _, _, h, _⟩ := hyA; exact h
        exact ⟨fun _ => dA.next hyA, fun h => (sh h hyAm).2⟩
    · have hdC : d / 2 ∈ C := hdmem.resolve_right hdA
      have dC := hCd hdC
      obtain ⟨yC, hyC⟩ := dC.exists_next
      obtain ⟨h1, h2⟩ := LinC d (dC.mono (by omega)) hdA yC hyC
      by_cases hroot : yC = ρC
      · have hy : y = ρA := hn.unique (h2 hroot)
        subst hy
        exact ⟨fun _ => hρA.mono (by omega), fun hC => (sh hC hρA.lt.2).2⟩
      · have hy : y = yC := hn.unique (h1 hroot)
        subst hy
        have hyCm : y / 2 ∈ C := by obtain ⟨_, _, _, _, h, _⟩ := hyC; exact h
        exact ⟨fun h => (sh hyCm h).1, fun _ => dC.next hyC⟩
  · -- xor
    intro j d hG hP hj
    obtain ⟨hAd, hCd⟩ := hP (by omega)
    rw [KState.xor1_div]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (hAd h).xor
      rwa [show j + B + 1 = j + 1 + B by omega] at this
    · have := (hCd h).xor
      rwa [show j + B + 1 = j + 1 + B by omega] at this
  · -- mono
    intro j d hG hP hj
    obtain ⟨hAd, hCd⟩ := hP (by omega)
    exact ⟨fun h => (hAd h).mono (by omega), fun h => (hCd h).mono (by omega)⟩

/-- The hypotheses `hreachA`, `hreachC` of `restrPartIso_glue2` (and `restrPartIso_glue2w`) from the bound on the
shared darts, with `R = r + B + 2`. -/
theorem glued_reach_R1 {S : KState} {C Xc A : Set ℕ} {ρC ρA r B R : ℕ} (hRB : r + 2 + B ≤ R)
    (hρA : SideReachId S A ∅ ρA 0 ρA) (hρG : SideReachId S (C ∪ A) ∅ ρA 0 ρA)
    (hshared : ∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ C → d / 2 ∈ A →
      SideReachId S A ∅ ρA B d ∧ SideReachId S C Xc ρC B d)
    (Lfwd : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∈ A → d % 2 = 0 → ∀ y, StageNext S C d y →
      StageNext S (C ∪ A) d y)
    (LinA : ∀ d, SideReachId S A ∅ ρA R d → ¬ (d / 2 ∈ C ∧ d % 2 = 0) → ∀ y, StageNext S A d y →
      StageNext S (C ∪ A) d y)
    (LinC : ∀ d, SideReachId S C Xc ρC R d → d / 2 ∉ A → ∀ y, StageNext S C d y →
      (y ≠ ρC → StageNext S (C ∪ A) d y) ∧ (y = ρC → StageNext S (C ∪ A) d ρA)) :
    (∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ A → SideReachId S A ∅ ρA (R - 1) d) ∧
    (∀ d, SideReachId S (C ∪ A) ∅ ρA (r + 1) d → d / 2 ∈ C → SideReachId S C Xc ρC (R - 1) d) := by
  have := glued_reach_bound (by omega : r + 1 + B ≤ R) hρA hρG hshared Lfwd LinA LinC (r + 1) le_rfl
  exact ⟨fun d hd h => ((this d hd).1 h).mono (by omega), fun d hd h => ((this d hd).2 h).mono (by omega)⟩

end BipolarBusemann

end
