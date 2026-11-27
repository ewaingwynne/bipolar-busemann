module

public import Mathlib

/-!
# Cyclic Boolean words along a permutation (packet K2, generic part)

For a permutation `π` of a finite type and a predicate `b`, a *change* of `b` along `π` is an element `y`
with `b y ↔ ¬ b (π y)`.  On a cycle on which `b` is not constant there is a false-to-true change and a
true-to-false change, hence at least two changes; with exactly two changes the cycle is one `b`-run
followed by one `¬b`-run (`Shape`).  Used for the face cycles (`π = faceSucc`, `b = tail`) and the vertex
cycles (`π = rot⁻¹`, `b = tail`) of a bipolar map.
-/

@[expose] public section

namespace BipolarBusemann

namespace CycleChanges

open Equiv Function
open scoped Classical

variable {α : Type*} [Finite α]

/-- `y` is a false-to-true change of `b` along `π`. -/
def FT (π : Perm α) (b : α → Prop) (y : α) : Prop := ¬ b y ∧ b (π y)

/-- `y` is a true-to-false change of `b` along `π`. -/
def TF (π : Perm α) (b : α → Prop) (y : α) : Prop := b y ∧ ¬ b (π y)

theorem sameCycle_of_pow {π : Perm α} {x : α} (k : ℕ) : π.SameCycle x ((π ^ k) x) :=
  ⟨(k : ℤ), by simp⟩

theorem exists_ft_aux (π : Perm α) (b : α → Prop) (q : α) (hq : ¬ b q) :
    ∀ m : ℕ, b ((π ^ m) q) → ∃ k < m, FT π b ((π ^ k) q) := by
  intro m
  induction m with
  | zero => intro h; exact absurd (by simpa using h) hq
  | succ m ih =>
    intro h
    by_cases hm : b ((π ^ m) q)
    · obtain ⟨k, hk, hft⟩ := ih hm
      exact ⟨k, Nat.lt_succ_of_lt hk, hft⟩
    · refine ⟨m, Nat.lt_succ_self m, hm, ?_⟩
      simpa [pow_succ'] using h

theorem exists_ft {π : Perm α} {b : α → Prop} {p q : α} (hp : b p) (hq : ¬ b q)
    (hpq : π.SameCycle p q) : ∃ y, π.SameCycle p y ∧ FT π b y := by
  obtain ⟨m, hm⟩ := (hpq.symm).exists_nat_pow_eq
  obtain ⟨k, -, hft⟩ := exists_ft_aux π b q hq m (by rw [hm]; exact hp)
  exact ⟨_, hpq.trans (sameCycle_of_pow k), hft⟩

theorem exists_tf {π : Perm α} {b : α → Prop} {p q : α} (hp : b p) (hq : ¬ b q)
    (hpq : π.SameCycle p q) : ∃ y, π.SameCycle p y ∧ TF π b y := by
  obtain ⟨y, hy, hft⟩ := exists_ft (π := π) (b := fun z => ¬ b z) (p := q) (q := p)
    (by simpa using hq) (by simpa using hp) hpq.symm
  exact ⟨y, hpq.trans hy, by simpa [FT, TF] using hft⟩

/-- The changes of `b` along `π` on the cycle of `x`. -/
noncomputable def changes (π : Perm α) (b : α → Prop) (x : α) : Finset α := by
  classical
  haveI := Fintype.ofFinite α
  exact Finset.univ.filter (fun y => π.SameCycle x y ∧ (b y ↔ ¬ b (π y)))

theorem mem_changes {π : Perm α} {b : α → Prop} {x y : α} :
    y ∈ changes π b x ↔ π.SameCycle x y ∧ (b y ↔ ¬ b (π y)) := by
  classical
  simp [changes]

theorem two_le_card_changes {π : Perm α} {b : α → Prop} {p q : α} (hp : b p) (hq : ¬ b q)
    (hpq : π.SameCycle p q) : 2 ≤ (changes π b p).card := by
  obtain ⟨y1, h1, hy1⟩ := exists_ft hp hq hpq
  obtain ⟨y2, h2, hy2⟩ := exists_tf hp hq hpq
  have hne : y1 ≠ y2 := by
    rintro rfl; exact hy1.1 hy2.1
  have h1m : y1 ∈ changes π b p := mem_changes.mpr ⟨h1, by
    constructor
    · intro h; exact absurd h hy1.1
    · intro h; exact absurd hy1.2 h⟩
  have h2m : y2 ∈ changes π b p := mem_changes.mpr ⟨h2, by
    constructor
    · intro _; exact hy2.2
    · intro _; exact hy2.1⟩
  have : ({y1, y2} : Finset α) ⊆ changes π b p := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h1m
    · rw [Finset.mem_singleton.mp hz]; exact h2m
  calc 2 = ({y1, y2} : Finset α).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card this

/-- At most one false-to-true change on a cycle with exactly two changes. -/
theorem ft_unique {π : Perm α} {b : α → Prop} {p q : α} (hp : b p) (hq : ¬ b q)
    (hpq : π.SameCycle p q) (h2 : (changes π b p).card ≤ 2) {y y' : α}
    (hy : π.SameCycle p y ∧ FT π b y) (hy' : π.SameCycle p y' ∧ FT π b y') : y = y' := by
  by_contra hne
  obtain ⟨z, hz, hzt⟩ := exists_tf hp hq hpq
  have hmem : ∀ w, π.SameCycle p w → (FT π b w ∨ TF π b w) → w ∈ changes π b p := by
    intro w hw h
    refine mem_changes.mpr ⟨hw, ?_⟩
    rcases h with h | h
    · exact ⟨fun hb => absurd hb h.1, fun hn => absurd h.2 hn⟩
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
  have s : ({y, y', z} : Finset α) ⊆ changes π b p := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hmem _ hy.1 (Or.inl hy.2)
    · exact hmem _ hy'.1 (Or.inl hy'.2)
    · exact hmem _ hz (Or.inr hzt)
  have h1 : y ≠ z := by rintro rfl; exact hy.2.1 hzt.1
  have h2' : y' ≠ z := by rintro rfl; exact hy'.2.1 hzt.1
  have hc : ({y, y', z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, h1]), Finset.card_pair h2']
  have := Finset.card_le_card s
  omega

/-- `y` starts a `b`-run of length `a` followed by a `¬b`-run of length `c`, filling the cycle. -/
def Shape (π : Perm α) (b : α → Prop) (y : α) (a c : ℕ) : Prop :=
  0 < a ∧ 0 < c ∧ minimalPeriod π y = a + c ∧ (∀ i < a, b (π^[i] y)) ∧
    (∀ j < c, ¬ b (π^[a + j] y))

theorem minimalPeriod_pos (π : Perm α) (y : α) : 0 < minimalPeriod π y := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  change π^[orderOf π] y = y
  rw [Equiv.Perm.iterate_eq_pow]; simp

theorem iterate_sub_one_eq (π : Perm α) (y : α) :
    π (π^[minimalPeriod π y - 1] y) = y := by
  have hn := minimalPeriod_pos π y
  have : π^[minimalPeriod π y] y = y := Function.iterate_minimalPeriod
  rw [← Function.iterate_succ_apply' π]
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn]; exact this

/-- The main shape lemma: with exactly one false-to-true change in the cycle (and `b` not
constant), the cycle is one `b`-run followed by one `¬b`-run, starting right after the change. -/
theorem exists_shape {π : Perm α} {b : α → Prop} {p q : α} (hp : b p) (hq : ¬ b q)
    (hpq : π.SameCycle p q) (h2 : (changes π b p).card ≤ 2) :
    ∃ y a c, π.SameCycle p y ∧ Shape π b y a c := by
  classical
  obtain ⟨yf, hyf, hft⟩ := exists_ft hp hq hpq
  set y0 := π yf with hy0
  set n := minimalPeriod π y0 with hn
  have hnpos : 0 < n := minimalPeriod_pos π y0
  have hy0c : π.SameCycle p y0 := hyf.trans ⟨1, by simp [hy0]⟩
  have hyf_eq : π^[n - 1] y0 = yf := by
    have := iterate_sub_one_eq π y0
    exact π.injective (by rw [this])
  have hex1 : ∃ k, ¬ b (π^[k] y0) := ⟨n - 1, by rw [hyf_eq]; exact hft.1⟩
  set a := Nat.find hex1 with ha
  have ha_spec : ¬ b (π^[a] y0) := Nat.find_spec hex1
  have ha_min : ∀ i < a, b (π^[i] y0) := fun i hi => by
    have := Nat.find_min hex1 hi; simpa using this
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso; apply ha_spec; rw [h]; exact hft.2
    · exact h
  have han : a ≤ n - 1 := Nat.find_min' hex1 (by rw [hyf_eq]; exact hft.1)
  have hex2 : ∃ j, b (π^[a + j] y0) := ⟨n - a, by
    rw [Nat.add_sub_cancel' (by omega)]
    have : π^[n] y0 = y0 := Function.iterate_minimalPeriod
    rw [this]; exact hft.2⟩
  set c := Nat.find hex2 with hc
  have hc_spec : b (π^[a + c] y0) := Nat.find_spec hex2
  have hc_min : ∀ j < c, ¬ b (π^[a + j] y0) := fun j hj => Nat.find_min hex2 hj
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · exfalso; apply ha_spec; have := hc_spec; rw [h] at this; simpa using this
    · exact h
  have hcn : c ≤ n - a := Nat.find_min' hex2 (by
    rw [Nat.add_sub_cancel' (by omega)]
    have : π^[n] y0 = y0 := Function.iterate_minimalPeriod
    rw [this]; exact hft.2)
  have hsum : a + c = n := by
    by_contra hne
    have hlt : a + c < n := by omega
    set z := π^[a + c - 1] y0 with hz
    have hzf : FT π b z := by
      refine ⟨?_, ?_⟩
      · have := hc_min (c - 1) (by omega)
        rwa [show a + (c - 1) = a + c - 1 by omega] at this
      · rw [hz, ← Function.iterate_succ_apply' π, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)]
        exact hc_spec
    have hzc : π.SameCycle p z := by
      refine hy0c.trans ?_
      have : z = (π ^ (a + c - 1)) y0 := by rw [hz, Equiv.Perm.iterate_eq_pow]
      rw [this]; exact sameCycle_of_pow _
    have heq := ft_unique hp hq hpq h2 ⟨hzc, hzf⟩ ⟨hyf, hft⟩
    rw [← hyf_eq, hz] at heq
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑π) (x := y0)
      (m := a + c - 1) (n := n - 1) (by omega) (by omega)).mp heq
    omega
  exact ⟨y0, a, c, hy0c, ha_pos, hc_pos, hsum.symm, ha_min, hc_min⟩

theorem sameCycle_iff_exists_lt (π : Perm α) (y e : α) :
    π.SameCycle y e ↔ ∃ i < minimalPeriod π y, π^[i] y = e := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    refine ⟨i % minimalPeriod π y, Nat.mod_lt _ (minimalPeriod_pos π y), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]; exact hi
  · rintro ⟨i, -, rfl⟩
    rw [Equiv.Perm.iterate_eq_pow]; exact sameCycle_of_pow i

theorem Shape.natCard_true {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ}
    (h : Shape π b y a c) : Nat.card {e // π.SameCycle y e ∧ b e} = a := by
  obtain ⟨ha, hc, hn, hT, hF⟩ := h
  have hmem : ∀ i : Fin a, π.SameCycle y (π^[i] y) ∧ b (π^[i] y) := fun i =>
    ⟨(sameCycle_iff_exists_lt π y _).mpr ⟨i, by omega, rfl⟩, hT i i.2⟩
  have : Nat.card {e // π.SameCycle y e ∧ b e} = Nat.card (Fin a) := by
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun i : Fin a => ⟨π^[i] y, hmem i⟩) ⟨?_, ?_⟩)
    · intro i j hij
      have := congrArg Subtype.val hij
      exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by omega) (by omega)).mp this)
    · rintro ⟨e, he, hbe⟩
      obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt π y e).mp he
      by_cases hia : i < a
      · exact ⟨⟨i, hia⟩, rfl⟩
      · exfalso
        have := hF (i - a) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at this
        exact this hbe
  simpa using this

theorem Shape.natCard_false {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ}
    (h : Shape π b y a c) : Nat.card {e // π.SameCycle y e ∧ ¬ b e} = c := by
  obtain ⟨ha, hc, hn, hT, hF⟩ := h
  have hmem : ∀ j : Fin c, π.SameCycle y (π^[a + j] y) ∧ ¬ b (π^[a + j] y) := fun j =>
    ⟨(sameCycle_iff_exists_lt π y _).mpr ⟨a + j, by omega, rfl⟩, hF j j.2⟩
  have : Nat.card {e // π.SameCycle y e ∧ ¬ b e} = Nat.card (Fin c) := by
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun j : Fin c => ⟨π^[a + j] y, hmem j⟩) ⟨?_, ?_⟩)
    · intro i j hij
      have := congrArg Subtype.val hij
      exact Fin.ext (by
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (by omega) (by omega)).mp this
        omega)
    · rintro ⟨e, he, hbe⟩
      obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt π y e).mp he
      by_cases hia : i < a
      · exact absurd (hT i hia) hbe
      · exact ⟨⟨i - a, by omega⟩, Subtype.ext (by
          show π^[a + (i - a)] y = π^[i] y
          rw [Nat.add_sub_cancel' (by omega)])⟩
  simpa using this

theorem Shape.ft_eq {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ} (h : Shape π b y a c) {e : α}
    (he : π.SameCycle y e) (hft : FT π b e) : π e = y := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt π y e).mp he
  obtain ⟨ha, hc, hn, hT, hF⟩ := h
  by_cases hia : i < a
  · exact absurd (hT i hia) hft.1
  · have hj := hF (i - a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at hj
    by_cases hlast : i + 1 = a + c
    · rw [← Function.iterate_succ_apply' π, Nat.succ_eq_add_one, hlast, ← hn]
      exact Function.iterate_minimalPeriod
    · exfalso
      have := hF (i - a + 1) (by omega)
      rw [show a + (i - a + 1) = i + 1 by omega, Function.iterate_succ_apply'] at this
      exact this hft.2

theorem Shape.tf_eq {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ} (h : Shape π b y a c) {e : α}
    (he : π.SameCycle y e) (htf : TF π b e) : e = π^[a - 1] y := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt π y e).mp he
  obtain ⟨ha, hc, hn, hT, hF⟩ := h
  by_cases hia : i < a
  · by_cases hl : i + 1 = a
    · rw [show a - 1 = i by omega]
    · exfalso
      have := hT (i + 1) (by omega)
      rw [Function.iterate_succ_apply'] at this
      exact htf.2 this
  · have hj := hF (i - a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at hj
    exact absurd htf.1 hj

theorem changes_eq_of_sameCycle {π : Perm α} {b : α → Prop} {x x' : α} (h : π.SameCycle x x') :
    changes π b x = changes π b x' := by
  ext y
  rw [mem_changes, mem_changes]
  exact and_congr_left' ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

theorem card_changes_eq_sum {Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q] (π : Perm α)
    (b : α → Prop) (f : α → Q) :
    (Finset.univ.filter (fun d => b d ↔ ¬ b (π d))).card =
      ∑ q : Q, (Finset.univ.filter (fun d => b d ↔ ¬ b (π d))
        |>.filter (fun d => f d = q)).card :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem fiber_eq_changes {Q : Type*} [Fintype α] (π : Perm α) (b : α → Prop) (f : α → Q)
    (hf : ∀ x y, f x = f y ↔ π.SameCycle x y) (x : α) :
    (Finset.univ.filter (fun d => b d ↔ ¬ b (π d))).filter (fun d => f d = f x) =
      changes π b x := by
  ext y
  rw [mem_changes]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf y x]
  exact and_comm.trans (and_congr_left' ⟨fun h => h.symm, fun h => h.symm⟩)

/-- If the `b`-run is a single element (both neighbours of `e` are false), it is the whole run. -/
theorem Shape.eq_of_isolated {π : Perm α} {b : α → Prop} {y : α} {a c : ℕ}
    (h : Shape π b y a c) {e : α} (he : π.SameCycle y e) (hb : b e) (hn : ¬ b (π e))
    (hp : ¬ b (π⁻¹ e)) {e' : α} (he' : π.SameCycle y e') (hb' : b e') : e' = e := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_lt π y e).mp he
  obtain ⟨j, hj, rfl⟩ := (sameCycle_iff_exists_lt π y e').mp he'
  have h1 := h
  obtain ⟨ha, hc, hn', hT, hF⟩ := h1
  have hia : i < a := by
    by_contra hh
    have := hF (i - a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact this hb
  have hja : j < a := by
    by_contra hh
    have := hF (j - a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact this hb'
  have hi0 : i = 0 := by
    by_contra hne
    apply hp
    have := hT (i - 1) (by omega)
    have e1 : π⁻¹ (π^[i] y) = π^[i - 1] y := by
      have : π^[i] y = π (π^[i - 1] y) := by
        rw [← Function.iterate_succ_apply' π, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [this]; simp
    rw [e1]; exact this
  have ha1 : a = 1 := by
    by_contra hne
    apply hn
    rw [← Function.iterate_succ_apply' π]
    exact hT _ (by omega)
  subst hi0
  have : j = 0 := by omega
  rw [this]

end CycleChanges

end BipolarBusemann
