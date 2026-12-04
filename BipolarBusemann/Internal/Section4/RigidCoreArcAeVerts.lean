module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeBasic

/-!
# Rigidity core (packet RIGID-CORE), round 2, part 3: the vertices of the outer arc of a slice

* `walk_head_vt`, `walk_last_en`: the ends of a walk;
* `east_arc_length`: for `k ≥ 1` the arc of a frame is a single dart;
* `west_arc_verts`: for `k ≤ 0` the `i`-th dart of the arc of a frame starts at the western vertex `a + i`
  (the western-arc induction: `west_outer_unique`, `llEntry_eq`, `edgeEnd_tail_eq`);
* `eventually_arc_outerOne`: at all late stages, every vertex at which a dart of the arc of a frame starts
  is frozen and carries a unique outer dart.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

theorem walk_head_vt {s : KState} {a b : ℕ} {l : List ℕ} (hw : Walk s a l b) (h : 0 < l.length) :
    s.vt l[0] = a := by
  cases hw with
  | nil => simp at h
  | cons hv _ => simpa using hv

theorem walk_last_en {s : KState} {a b : ℕ} {l : List ℕ} (hw : Walk s a l b) (h : l ≠ []) :
    s.en (l.getLast h) = b := by
  induction hw with
  | nil => exact absurd rfl h
  | @cons a b d l hv hw' ih =>
    cases l with
    | nil =>
      cases hw' with
      | nil => simp
    | cons d' l' =>
      rw [List.getLast_cons (by simp)]
      exact ih (by simp)

/-- **For `k ≥ 1` the arc of a frame is a single dart.** -/
theorem east_arc_length {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {j : ℕ} {x x' K : ℕ}
    {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ} {hc : ℕ → ZMod 2} (hx : xk ζ (j : ℤ) = some x)
    (hout : HasOut ζ x)
    (hU : ∀ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = x' → d = 2 * lamId ζ (eta ζ j) + 1)
    (F : SliceFrame ζ p q θ x x' K B hc) : B.length = 1 := by
  have hs := good_stageN ζ K
  obtain ⟨b, T, rfl⟩ := List.exists_cons_of_ne_nil F.ne
  cases T with
  | nil => rfl
  | cons b2 T' =>
    exfalso
    have hw := F.walk
    have hvb : (stageN ζ K).vt b = x' := walk_head_vt hw (by simp)
    have hb : b = 2 * lamId ζ (eta ζ j) + 1 := hU b (F.sub b (by simp)) hvb
    have hblt : b < 2 * (stageN ζ K).E.length :=
      CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (F.sub b (by simp))
    have helt : lamId ζ (eta ζ j) < (stageN ζ K).E.length := by omega
    have hen : (stageN ζ K).en b = x := by
      obtain ⟨-, h2, -⟩ := t17_edge hR j
      have h3 := t17_xk_nat hR j
      rw [hx] at h3
      rw [← Option.some.inj h3, edgeEnd_tail_eq ζ helt] at h2
      rw [hb, en_bwd]; exact Option.some.inj h2
    have h12 : (stageN ζ K).en b = (stageN ζ K).vt b2 := by
      simpa using walk_en_vt hw 0 (by simp)
    rcases F.vtB b2 (by simp) with h | h
    · exact F.enB_ne b (by simp) (h12.trans h)
    · rw [← h12, hen] at h; exact h hout

/-- **The western-arc induction.**  For `k ≤ 0` the `i`-th dart of the arc of a frame starts at the western
vertex `a + i`, and `a + i < b`. -/
theorem west_arc_verts {ζ : ℕ → Step} {a b x x' K : ℕ} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (hx' : westVtx ζ a = some x') (hx : westVtx ζ b = some x) (hab : a < b)
    (hout : HasOut ζ x)
    (hWU : ∀ j ≤ b, ∀ v, westVtx ζ j = some v → ∀ d ∈ (stageN ζ K).outerCycle,
      (stageN ζ K).vt d = v →
      ∃ h : j < (stageN ζ K).LL.reverse.length, d = 2 * (stageN ζ K).LL.reverse[j] + 1)
    (F : SliceFrame ζ p q θ x x' K B hc) :
    ∀ i (h : i < B.length), a + i < b ∧ westVtx ζ (a + i) = some ((stageN ζ K).vt B[i]) := by
  have hs := good_stageN ζ K
  intro i
  induction i with
  | zero =>
    intro h
    exact ⟨by omega, by rw [walk_head_vt F.walk h]; exact hx'⟩
  | succ i ih =>
    intro h
    obtain ⟨hlt, hv⟩ := ih (by omega)
    have hmem : B[i] ∈ (stageN ζ K).outerCycle := F.sub _ (List.getElem_mem _)
    obtain ⟨hlen, hd⟩ := hWU (a + i) (by omega) _ hv _ hmem rfl
    have hblt : B[i] < 2 * (stageN ζ K).E.length :=
      CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hmem
    have helt : (stageN ζ K).LL.reverse[a + i] < (stageN ζ K).E.length := by omega
    have hnext : westVtx ζ (a + i + 1) = some ((stageN ζ K).vt B[i + 1]) := by
      have h1 : llEntry ζ (a + i) = some ((stageN ζ K).LL.reverse[a + i]) :=
        llEntry_eq ζ (m := K) (by simpa [LLn] using hlen)
      simp only [westVtx]
      rw [h1, Option.bind_some, edgeEnd_tail_eq ζ helt, ← walk_en_vt F.walk i h, hd, en_bwd]
    refine ⟨?_, by rw [show a + (i + 1) = a + i + 1 by omega]; exact hnext⟩
    by_contra hge
    have hb : a + i + 1 = b := by omega
    rw [hb, hx] at hnext
    have hvx : (stageN ζ K).vt B[i + 1] = x := (Option.some.inj hnext).symm
    rcases F.vtB B[i + 1] (List.getElem_mem h) with h' | h'
    · rw [hvx] at h'
      rw [h'] at hx
      have := westVtx_inj hx' hx
      omega
    · rw [hvx] at h'; exact h' hout

/-- **The vertices of the arc of a frame carry a unique outer dart**, at all late stages. -/
theorem eventually_arc_outerOne {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {x x' : ℕ}
    {p q : ℕ → ℕ} {θ : ℕ × ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hout : HasOut ζ x) :
    ∀ᶠ K in atTop, ∀ (B : List ℕ) (hc : ℕ → ZMod 2), SliceFrame ζ p q θ x x' K B hc →
      ∀ i (h : i < B.length), OuterOne ζ K ((stageN ζ K).vt B[i]) := by
  classical
  rcases lt_or_ge 0 k with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega] at hx
    filter_upwards [east_outer_unique hL hR' hR j hx', eventually_outerOne_xk hL hR' hR hx'] with K hU hO
      B hc F i h
    have hlen := east_arc_length hR hx hout hU F
    have hi : i = 0 := by omega
    subst hi
    rw [walk_head_vt F.walk h]; exact hO
  · unfold xk at hx hx'
    rw [ite_eq_right (by omega)] at hx hx'
    rw [show (-(k - 1)).toNat = (-k).toNat + 1 by omega] at hx
    obtain ⟨t', hW', hc', hv'⟩ := xWest_spec hx'
    obtain ⟨t, hW, hc, hv⟩ := xWest_spec hx
    have htt : t' < t := by
      by_contra hh
      have := Nat.count_monotone (WestOut ζ) (show t ≤ t' by omega)
      omega
    have hall : ∀ᶠ K in atTop, ∀ j ∈ Set.Iic t, ∀ v, westVtx ζ j = some v →
        OuterOne ζ K v ∧ ∀ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = v →
          ∃ h : j < (stageN ζ K).LL.reverse.length, d = 2 * (stageN ζ K).LL.reverse[j] + 1 := by
      refine (Filter.eventually_all_finite (Set.finite_Iic t)).2 (fun j _ => ?_)
      cases hj : westVtx ζ j with
      | none => exact Eventually.of_forall fun K v hv => absurd hv (by simp)
      | some v0 =>
        filter_upwards [eventually_outerOne_west hL hR' hR hj, west_outer_unique hL hR' hR hj]
          with K h1 h2 v hv
        obtain rfl : v0 = v := Option.some.inj hv
        exact ⟨h1, h2⟩
    filter_upwards [hall] with K hK B hc F i h
    obtain ⟨hlt, hvi⟩ := west_arc_verts hv' hv htt hout
      (fun j hj v hjv => (hK j hj v hjv).2) F i h
    exact (hK (t' + i) (by simp only [Set.mem_Iic]; omega) _ hvi).1

end BipolarBusemann.Internal.Section4

end
