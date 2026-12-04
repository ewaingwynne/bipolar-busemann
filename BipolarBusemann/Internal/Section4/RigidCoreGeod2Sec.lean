module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Facts

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 5: two-walk tools

* `restrPartIso_symm`: the inverse of a `RestrPartIso`; `restrPartIso_maps_reach`;
* `rtg_transport`, `restrSpec_vt`, `sideReachId_same_vertex`: darts of the restriction at the same vertex of the
  stage, and their images;
* `SecD s D A T E`: the dart `E` is reached from `A` by first returns to `D` without meeting `T` (it is strictly
  inside the sector from `A` to `T` of the restriction); `secD_transport`; `noSec_not_secD`: the stage
  statement `NoSec` excludes it;
* `perm_cyc1`, `perm_cyc2`, `secD_cyc1`, `secD_cyc2`: the two cyclic-order dichotomies for three darts at a
  vertex (the antisymmetry of "weakly on the q-side").
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

theorem restrPartIso_maps_reach {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) {d : ℕ} (hd : SideReachId s D X ρ R d) :
    SideReachId s' D' X' ρ' R (f d) := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  obtain ⟨x, hx, hxd⟩ := (sideReachId_iff K R d).1 hd
  exact ⟨N', A', K', ι x, hι.maps_reach hx, by rw [hfι x (Or.inl hx), hxd]⟩

/-- **The inverse of a restricted partial isomorphism.** -/
theorem restrPartIso_symm {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) :
    ∃ g : ℕ → ℕ, RestrPartIso R s' s D' X' D X ρ' ρ g ∧
      (∀ d, SideReachId s D X ρ R d → g (f d) = d) ∧
      (∀ d', SideReachId s' D' X' ρ' R d' → f (g d') = d') := by
  classical
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := hf
  obtain ⟨κ, hκ, hl⟩ := hι.symm
  let g : ℕ → ℕ := fun d' =>
    if hd : ∃ y, (K'.e y).1 = d' then (K.e (κ hd.choose)).1 else 0
  have hg : ∀ y, g (K'.e y).1 = (K.e (κ y)).1 := by
    intro y
    have hd : ∃ z, (K'.e z).1 = (K'.e y).1 := ⟨y, rfl⟩
    have : hd.choose = y := K'.e.injective (Subtype.ext hd.choose_spec)
    simp only [g, dif_pos hd, this]
  refine ⟨g, ⟨N', N, A', A, K', K, κ, hκ, fun y _ => (hg y).symm⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := (sideReachId_iff K R d).1 hd
    rw [← hfι x (Or.inl hx), hg, hl x (Or.inl hx)]
  · intro d' hd'
    obtain ⟨y, hy, rfl⟩ := (sideReachId_iff K' R d').1 hd'
    rw [hι.reach_image R le_rfl] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hg, hl x (Or.inl hx), hfι x (Or.inl hx)]

/-- First-return chains are transported. -/
theorem rtg_transport {R : ℕ} {s s' : KState} {D D' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {c y : ℕ} (hc : SideReachId s D ∅ ρ R c)
    (hy : ReflTransGen (StageNext s D) c y) : ReflTransGen (StageNext s' D') (f c) (f y) := by
  induction hy with
  | refl => exact ReflTransGen.refl
  | tail h1 hstep ih => exact ih.tail (hf.next _ (sideReachId_rtg hc h1) _ hstep)

/-- Two darts of the restriction at the same vertex of the stage are joined by first returns. -/
theorem rtg_of_same_vertex {s : KState} (hs : Good s) {D : Set ℕ} {d z : ℕ} (hd : d < 2 * s.E.length)
    (hz : z < 2 * s.E.length ∧ z / 2 ∈ D) (hv : s.vt d = s.vt z) :
    ReflTransGen (StageNext s D) d z := by
  obtain ⟨n, hn⟩ := ((hs.vt_eq_iff (x := ⟨d, hd⟩) (y := ⟨z, hz.1⟩)).1 hv).exists_nat_pow_eq
  have hr := rotIter_eq_pow_bh3 hs n ⟨d, hd⟩
  rw [hn] at hr
  exact rtg_of_rotIter n d z hr hz

theorem sideReachId_same_vertex {s : KState} (hs : Good s) {D X : Set ℕ} {ρ j d z : ℕ}
    (h : SideReachId s D X ρ j d) (hz : z < 2 * s.E.length ∧ z / 2 ∈ D) (hv : s.vt d = s.vt z) :
    SideReachId s D X ρ j z :=
  sideReachId_rtg h (rtg_of_same_vertex hs h.lt.1 hz hv)

/-- The images of two darts at the same vertex are at the same vertex. -/
theorem restrSpec_vt {R : ℕ} {s s' : KState} (hs : Good s) (hs' : Good s') {D D' : Set ℕ} {ρ ρ' : ℕ}
    {f : ℕ → ℕ} (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {d z : ℕ} (hd : SideReachId s D ∅ ρ R d)
    (hz : SideReachId s D ∅ ρ R z) (hv : s.vt d = s.vt z) : s'.vt (f d) = s'.vt (f z) := by
  have h1 := rtg_transport hf hd (rtg_of_same_vertex hs hd.lt.1 hz.lt hv)
  exact ((rtg_vt hs' (hf.mem d hd).1 h1).2).symm

/-- `E` is strictly inside the sector from `A` to `T` of the restriction to `D`. -/
def SecD (s : KState) (D : Set ℕ) (A T E : ℕ) : Prop :=
  TransGen (fun a b => StageNext s D a b ∧ b ≠ T) A E

theorem secD_reach {s : KState} {D X : Set ℕ} {ρ j A T E : ℕ} (hA : SideReachId s D X ρ j A)
    (h : SecD s D A T E) : SideReachId s D X ρ j E := by
  induction h with
  | single hab => exact hA.next hab.1
  | tail _ hbc ih => exact ih.next hbc.1

theorem secD_transport {R : ℕ} {s s' : KState} {D D' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (hf : RestrSpec R s s' D ∅ D' ∅ ρ ρ' f) {A T E : ℕ} (hA : SideReachId s D ∅ ρ R A)
    (hT : SideReachId s D ∅ ρ R T) (h : SecD s D A T E) : SecD s' D' (f A) (f T) (f E) := by
  induction h with
  | single hab =>
    exact TransGen.single ⟨hf.next _ hA _ hab.1, fun he => hab.2 (hf.inj _ _ (hA.next hab.1) hT he)⟩
  | tail h1 hbc ih =>
    have hb := secD_reach hA h1
    exact ih.tail ⟨hf.next _ hb _ hbc.1, fun he => hbc.2 (hf.inj _ _ (hb.next hbc.1) hT he)⟩

theorem secD_rotIter {s : KState} {D : Set ℕ} {A T E : ℕ} (hT : T < 2 * s.E.length ∧ T / 2 ∈ D)
    (h : SecD s D A T E) :
    ∃ l, 0 < l ∧ s.rotIter? l A = some E ∧ ∀ l', 0 < l' → l' ≤ l → s.rotIter? l' A ≠ some T := by
  induction h with
  | single hab =>
    obtain ⟨⟨m, hm, hr, -, -, hmin⟩, hne⟩ := hab
    refine ⟨m, hm, hr, fun l' hl' hle hT' => ?_⟩
    rcases Nat.lt_or_ge l' m with h | h
    · exact hmin l' hl' h T hT' hT
    · have : l' = m := by omega
      rw [this, hr] at hT'
      exact hne (Option.some.inj hT')
  | tail _ hbc ih =>
    obtain ⟨l, hl, hrl, hnl⟩ := ih
    obtain ⟨⟨m, hm, hr, -, -, hmin⟩, hne⟩ := hbc
    refine ⟨l + m, by omega, by rw [KState.rotIter_add, hrl]; exact hr, fun l' hl' hle hT' => ?_⟩
    rcases Nat.lt_or_ge l l' with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, l' = l + j := ⟨l' - l, by omega⟩
      rw [KState.rotIter_add, hrl] at hT'
      simp only [Option.bind_some] at hT'
      rcases Nat.lt_or_ge j m with h' | h'
      · exact hmin j (by omega) h' T hT' hT
      · have : j = m := by omega
        rw [this, hr] at hT'
        exact hne (Option.some.inj hT')
    · exact hnl l' hl' h hT'

/-- The stage statement `NoSec` excludes membership in the sector of the restriction. -/
theorem noSec_not_secD {s : KState} {D : Set ℕ} {A T E : ℕ} (hT : T < 2 * s.E.length ∧ T / 2 ∈ D)
    (h : NoSec s A T E) : ¬ SecD s D A T E := by
  intro hS
  obtain ⟨l, hl, hr, hn⟩ := secD_rotIter hT hS
  obtain ⟨l', hl', hle, hT'⟩ := h l hl hr
  exact hn l' hl' hle hT'

/-- **Cyclic dichotomy 1.**  Two distinct points `x`, `y` of a cycle and a set of at most one marked point:
going forward from `x` one reaches `y` before the mark, or going forward from `y` one reaches `x` before it. -/
theorem perm_cyc1 {N : ℕ} (σ : Equiv.Perm (Fin N)) (bad : Fin N → Prop)
    (hbad : ∀ a b, bad a → bad b → a = b) {x y : Fin N} (hxy : x ≠ y) (hc : σ.SameCycle x y) :
    (∃ l, 0 < l ∧ (σ ^ l) x = y ∧ ∀ l', 0 < l' → l' ≤ l → ¬ bad ((σ ^ l') x)) ∨
    (∃ l, 0 < l ∧ (σ ^ l) y = x ∧ ∀ l', 0 < l' → l' ≤ l → ¬ bad ((σ ^ l') y)) := by
  obtain ⟨m, hm0, hm, hmmin⟩ := exists_min_pow σ hc
  obtain ⟨p, hp0, hp, hpmin⟩ := exists_min_pow σ hc.symm
  by_cases h1 : ∀ l', 0 < l' → l' ≤ m → ¬ bad ((σ ^ l') x)
  · exact Or.inl ⟨m, hm0, hm, h1⟩
  · right
    push Not at h1
    obtain ⟨l0, hl0, hl0m, hb0⟩ := h1
    refine ⟨p, hp0, hp, fun l' hl' hl'p hb' => ?_⟩
    have hzz : (σ ^ l0) x = (σ ^ l') y := hbad _ _ hb0 hb'
    -- `e = m - l0`, `d = p - l'`
    have he : (σ ^ (m - l0)) ((σ ^ l0) x) = y := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show m - l0 + l0 = m by omega]; exact hm
    have hd : (σ ^ (p - l')) ((σ ^ l') y) = x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show p - l' + l' = p by omega]; exact hp
    rw [← hzz] at hd
    rcases lt_trichotomy (p - l') (m - l0) with h | h | h
    · -- `y = σ^(e-d) x`
      have : (σ ^ (m - l0 - (p - l'))) x = y := by
        rw [← hd, ← Equiv.Perm.mul_apply, ← pow_add,
          show m - l0 - (p - l') + (p - l') = m - l0 by omega]
        exact he
      exact hmmin _ (by omega) (by omega) this
    · rw [h, he] at hd
      exact hxy hd.symm
    · have : (σ ^ (p - l' - (m - l0))) y = x := by
        rw [← he, ← Equiv.Perm.mul_apply, ← pow_add,
          show p - l' - (m - l0) + (m - l0) = p - l' by omega]
        exact hd
      exact hpmin _ (by omega) (by omega) this

/-- **Cyclic dichotomy 2.**  Going forward from `z`, one of two distinct points is met first. -/
theorem perm_cyc2 {N : ℕ} (σ : Equiv.Perm (Fin N)) {x y z : Fin N} (hxy : x ≠ y)
    (hzx : σ.SameCycle z x) (hzy : σ.SameCycle z y) :
    (∃ l, 0 < l ∧ (σ ^ l) z = x ∧ ∀ l', 0 < l' → l' ≤ l → (σ ^ l') z ≠ y) ∨
    (∃ l, 0 < l ∧ (σ ^ l) z = y ∧ ∀ l', 0 < l' → l' ≤ l → (σ ^ l') z ≠ x) := by
  obtain ⟨lx, hx0, hx, hxmin⟩ := exists_min_pow σ hzx
  obtain ⟨ly, hy0, hy, hymin⟩ := exists_min_pow σ hzy
  rcases lt_trichotomy lx ly with h | h | h
  · exact Or.inl ⟨lx, hx0, hx, fun l' hl' hle => hymin l' hl' (by omega)⟩
  · rw [h, hy] at hx
    exact absurd hx.symm hxy
  · exact Or.inr ⟨ly, hy0, hy, fun l' hl' hle => hxmin l' hl' (by omega)⟩

theorem secD_of_ksub_pow {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A)
    (x : Fin N) (Z : ℕ) : ∀ l, 0 < l →
    (∀ l', 0 < l' → l' ≤ l → (K.e ((A.rot ^ l') x)).1 ≠ Z) →
    SecD s D (K.e x).1 Z (K.e ((A.rot ^ l) x)).1 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro h
    have h1 := K.stageNext x
    have e : (A.rot ^ 1) x = A.rot x := by simp
    rw [← e] at h1
    exact TransGen.single ⟨h1, h 1 (by omega) le_rfl⟩
  | succ l hl ih =>
    intro h
    have h1 := K.stageNext ((A.rot ^ l) x)
    have e : A.rot ((A.rot ^ l) x) = (A.rot ^ (l + 1)) x := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [e] at h1
    exact (ih (fun l' hl' hle => h l' hl' (by omega))).tail ⟨h1, h (l + 1) (by omega) le_rfl⟩

/-- Two darts of the restriction at the same vertex are on the same rotation cycle of the restriction. -/
theorem ksub_sameCycle {s : KState} (hs : Good s) {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N}
    (K : KSub s D X ρ A) {a b : ℕ} (ha : a < 2 * s.E.length ∧ a / 2 ∈ D)
    (hb : b < 2 * s.E.length ∧ b / 2 ∈ D) (hv : s.vt a = s.vt b) :
    A.rot.SameCycle (K.e.symm ⟨a, ha⟩) (K.e.symm ⟨b, hb⟩) := by
  obtain ⟨n, hn⟩ := ((hs.vt_eq_iff (x := ⟨a, ha.1⟩) (y := ⟨b, hb.1⟩)).1 hv).exists_nat_pow_eq
  have hr := rotIter_eq_pow_bh3 hs n ⟨a, ha.1⟩
  rw [hn] at hr
  have e1 : (K.e (K.e.symm ⟨a, ha⟩)).1 = a := by simp
  obtain ⟨i, hi⟩ := K.orbit_mem n (K.e.symm ⟨a, ha⟩) b (by rw [e1]; exact hr) hb.1 hb.2
  refine ⟨(i : ℤ), ?_⟩
  apply K.e.injective
  apply Subtype.ext
  simp only [zpow_natCast]
  rw [← hi]; simp

/-- **Cyclic dichotomy 1 for darts.** -/
theorem secD_cyc1 {s : KState} (hs : Good s) {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N}
    (K : KSub s D X ρ A) {a b Z : ℕ} (ha : a < 2 * s.E.length ∧ a / 2 ∈ D)
    (hb : b < 2 * s.E.length ∧ b / 2 ∈ D) (hv : s.vt a = s.vt b) (hne : a ≠ b) :
    SecD s D a Z b ∨ SecD s D b Z a := by
  have e1 : (K.e (K.e.symm ⟨a, ha⟩)).1 = a := by simp
  have e2 : (K.e (K.e.symm ⟨b, hb⟩)).1 = b := by simp
  have hxy : K.e.symm ⟨a, ha⟩ ≠ K.e.symm ⟨b, hb⟩ := by
    intro h
    have := congrArg (fun u => (K.e u).1) h
    simp only [e1, e2] at this
    exact hne this
  rcases perm_cyc1 A.rot (fun w => (K.e w).1 = Z)
    (fun u w hu hw => K.e.injective (Subtype.ext (hu.trans hw.symm))) hxy
    (ksub_sameCycle hs K ha hb hv) with ⟨l, hl, hly, hbad⟩ | ⟨l, hl, hlx, hbad⟩
  · left
    have := secD_of_ksub_pow K (K.e.symm ⟨a, ha⟩) Z l hl hbad
    rwa [hly, e1, e2] at this
  · right
    have := secD_of_ksub_pow K (K.e.symm ⟨b, hb⟩) Z l hl hbad
    rwa [hlx, e1, e2] at this

/-- **Cyclic dichotomy 2 for darts.** -/
theorem secD_cyc2 {s : KState} (hs : Good s) {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N}
    (K : KSub s D X ρ A) {a b Z : ℕ} (hZ : Z < 2 * s.E.length ∧ Z / 2 ∈ D)
    (ha : a < 2 * s.E.length ∧ a / 2 ∈ D) (hb : b < 2 * s.E.length ∧ b / 2 ∈ D)
    (hva : s.vt Z = s.vt a) (hvb : s.vt Z = s.vt b) (hne : a ≠ b) :
    SecD s D Z b a ∨ SecD s D Z a b := by
  have e0 : (K.e (K.e.symm ⟨Z, hZ⟩)).1 = Z := by simp
  have e1 : (K.e (K.e.symm ⟨a, ha⟩)).1 = a := by simp
  have e2 : (K.e (K.e.symm ⟨b, hb⟩)).1 = b := by simp
  have hxy : K.e.symm ⟨a, ha⟩ ≠ K.e.symm ⟨b, hb⟩ := by
    intro h
    have := congrArg (fun u => (K.e u).1) h
    simp only [e1, e2] at this
    exact hne this
  rcases perm_cyc2 A.rot hxy (ksub_sameCycle hs K hZ ha hva) (ksub_sameCycle hs K hZ hb hvb)
    with ⟨l, hl, hlx, hbad⟩ | ⟨l, hl, hly, hbad⟩
  · left
    have := secD_of_ksub_pow K (K.e.symm ⟨Z, hZ⟩) b l hl (fun l' hl' hle h => hbad l' hl' hle
      (K.e.injective (Subtype.ext (h.trans e2.symm))))
    rwa [hlx, e0, e1] at this
  · right
    have := secD_of_ksub_pow K (K.e.symm ⟨Z, hZ⟩) a l hl (fun l' hl' hle h => hbad l' hl' hle
      (K.e.injective (Subtype.ext (h.trans e1.symm))))
    rwa [hly, e0, e2] at this

end BipolarBusemann.Internal.Section4

end
