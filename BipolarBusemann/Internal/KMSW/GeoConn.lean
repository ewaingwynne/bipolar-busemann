module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoAcyc

/-!
# KMSW procedure: connectedness of every stage (invariant I3)

`CR s x y` ("`x`, `y` lie on a common `phi`-cycle, or are the two darts of an edge") generates the
connectivity of the map of `s`.  `Conn s` says that every dart `< 2|E|` is `CR`-connected to the dart `0`.
Packet K3.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem xor1_even (e : ℕ) : (2 * e) ^^^ 1 = 2 * e + 1 := Nat.xor_one_of_even ⟨e, by omega⟩

theorem xor1_odd (e : ℕ) : (2 * e + 1) ^^^ 1 = 2 * e := by
  rw [Nat.xor_one_of_odd ⟨e, rfl⟩]; omega

theorem xor1_lt {n x : ℕ} (h : x < 2 * n) : x ^^^ 1 < 2 * n := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [xor1_even]; omega
  · rw [xor1_odd]; omega

theorem xor1_xor1 (x : ℕ) : (x ^^^ 1) ^^^ 1 = x := by
  rw [Nat.xor_assoc]; simp

/-- Dart adjacency in the map of a state: same `phi`-cycle, or the two darts of one edge. -/
def CR (s : KState) (x y : ℕ) : Prop :=
  (∃ l ∈ s.cycles, x ∈ l ∧ y ∈ l) ∨ (x < 2 * s.E.length ∧ y < 2 * s.E.length ∧ y = x ^^^ 1)

theorem CR.symm {s : KState} {x y : ℕ} (h : CR s x y) : CR s y x := by
  rcases h with ⟨l, hl, hx, hy⟩ | ⟨hx, hy, rfl⟩
  · exact Or.inl ⟨l, hl, hy, hx⟩
  · exact Or.inr ⟨hy, hx, (xor1_xor1 x).symm⟩

theorem rtgCR_symm {s : KState} {x y : ℕ} (h : Relation.ReflTransGen (CR s) x y) :
    Relation.ReflTransGen (CR s) y x := by
  have : Std.Symm (CR s) := ⟨fun _ _ h => CR.symm h⟩
  exact (inferInstance : Std.Symm (Relation.ReflTransGen (CR s))).symm _ _ h

/-- Every dart is connected to the dart `0`. -/
def Conn (s : KState) : Prop := ∀ x < 2 * s.E.length, Relation.ReflTransGen (CR s) x 0

theorem conn_extend {s s' : KState} (hn : s.E.length ≤ s'.E.length) (hconn : Conn s)
    (H1 : ∀ x y, CR s x y → Relation.ReflTransGen (CR s') x y)
    (H2 : ∀ x, 2 * s.E.length ≤ x → x < 2 * s'.E.length →
      ∃ z < 2 * s.E.length, Relation.ReflTransGen (CR s') x z) : Conn s' := by
  have lift : ∀ x y, Relation.ReflTransGen (CR s) x y → Relation.ReflTransGen (CR s') x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hr ih => exact ih.trans (H1 _ _ hr)
  intro x hx
  by_cases hxo : x < 2 * s.E.length
  · exact lift _ _ (hconn x hxo)
  · obtain ⟨z, hz, hxz⟩ := H2 x (by omega) hx
    exact hxz.trans (lift _ _ (hconn z hz))

theorem CR.mono_cycles {s s' : KState} (hn : s.E.length ≤ s'.E.length)
    (hc : ∀ l ∈ s.cycles, ∃ l' ∈ s'.cycles, ∀ x ∈ l, x ∈ l') {x y : ℕ} (h : CR s x y) : CR s' x y := by
  rcases h with ⟨l, hl, hx, hy⟩ | ⟨hx, hy, h⟩
  · obtain ⟨l', hl', hsub⟩ := hc l hl
    exact Or.inl ⟨l', hl', hsub x hx, hsub y hy⟩
  · exact Or.inr ⟨by omega, by omega, h⟩

theorem Conn.init : Conn KState.init := by
  intro x hx
  have : x = 0 ∨ x = 1 := by simp [KState.init] at hx; omega
  rcases this with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single (Or.inl ⟨[0, 1], ?_, by simp, by simp⟩)
    simp [KState.init, cycles, outerCycle]

theorem Conn.stepEast_cons {s : KState} (hi : Inv s) (hc : Conn s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : Conn s.stepEast := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  have hlen : s.stepEast.E.length = s.E.length := by simp [hE]
  have hcyc : s.stepEast.cycles = s.cycles := by
    simp [cycles, outerCycle, hUL, hUR', hLR, hLL, hfa, hUR]
  have hCR : ∀ x y, CR s.stepEast x y ↔ CR s x y := by
    intro x y; simp only [CR, hcyc, hlen]
  refine conn_extend (by rw [hlen]) hc (fun x y h => ?_) (fun x h1 h2 => by omega)
  exact Relation.ReflTransGen.single ((hCR x y).mpr h)

theorem Conn.stepEast_nil {s : KState} (hi : Inv s) (hc : Conn s) (hUR : s.UR = []) :
    Conn s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
  have hout : s.stepEast.outerCycle = s.UL.map (2 * ·) ++ [2 * s.E.length] ++
      [2 * s.E.length + 1] ++ s.LR.reverse.map (2 * · + 1) ++ s.LL.reverse.map (2 * · + 1) := by
    simp [outerCycle, hUL, hUR', hLR, hLL]
  have hcycles : s.stepEast.cycles = s.stepEast.outerCycle :: s.faces.map faceCycle := by
    simp [cycles, hfa]
  have hsub : ∀ x ∈ s.outerCycle, x ∈ s.stepEast.outerCycle := by
    intro x hx
    rw [hout]
    simp only [outerCycle, hUR, List.map_nil, List.append_nil, List.mem_append, List.mem_map,
      List.mem_reverse, List.mem_cons, List.mem_singleton] at hx ⊢
    aesop
  have hact : 2 * s.active ∈ s.stepEast.outerCycle := by
    exact hsub _ (by simp [outerCycle, hw.active_mem])
  have hactlt : 2 * s.active < 2 * s.E.length := by
    have := hw.lt s.active (by simp [hw.active_mem]); omega
  refine conn_extend (by rw [hlen]; omega) hc (fun x y h => ?_) (fun x h1 h2 => ?_)
  · refine Relation.ReflTransGen.single (CR.mono_cycles (by rw [hlen]; omega) (fun l hl => ?_) h)
    rw [cycles, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨_, by rw [hcycles]; simp, hsub⟩
    · exact ⟨l, by rw [hcycles]; simp [hl], fun x hx => hx⟩
  · refine ⟨2 * s.active, hactlt, Relation.ReflTransGen.single (Or.inl ⟨_, by rw [hcycles]; simp, ?_, hact⟩)⟩
    rw [hout]
    have : x = 2 * s.E.length ∨ x = 2 * s.E.length + 1 := by omega
    rcases this with rfl | rfl <;> simp

theorem mem_outerCycle_iff {t : KState} {x : ℕ} :
    x ∈ t.outerCycle ↔ (∃ a ∈ t.UL, x = 2 * a) ∨ (∃ a ∈ t.UR, x = 2 * a) ∨
      (∃ a ∈ t.LR, x = 2 * a + 1) ∨ (∃ a ∈ t.LL, x = 2 * a + 1) := by
  simp only [outerCycle, List.mem_append, List.mem_map, List.mem_reverse]
  constructor
  · rintro (((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩)
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr (Or.inl ⟨a, ha, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, h.symm⟩))
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨a, ha, h.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, h.symm⟩))
    · exact Or.inl (Or.inr ⟨a, ha, h.symm⟩)
    · exact Or.inr ⟨a, ha, h.symm⟩

theorem mem_faceCycle_iff {rl : List ℕ × List ℕ} {x : ℕ} :
    x ∈ faceCycle rl ↔ (∃ a ∈ rl.1, x = 2 * a) ∨ (∃ a ∈ rl.2, x = 2 * a + 1) := by
  simp only [faceCycle, List.mem_append, List.mem_map, List.mem_reverse]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr ⟨a, ha, h.symm⟩
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr ⟨a, ha, h.symm⟩

end KState


end BipolarBusemann

end
