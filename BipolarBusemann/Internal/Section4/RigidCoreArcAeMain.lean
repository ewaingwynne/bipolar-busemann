module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeOut
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeRoot

/-!
# Rigidity core (packet RIGID-CORE), round 2, part 5: `ArcFacts` holds almost surely

* `arcFacts_of_reg`: `ArcFacts` for a walk with the regularity of the coordinates, `SliceGood3` and J1 for the
  geodesics `P_m`;
* `ae_arcFacts`: **`ArcFacts` holds almost surely** (the non-vacuity of `ArcFacts`, `ArcR`, `ArcL`);
* `SliceGood4`, `ae_sliceGood4`: the good set `SliceGood3 ∧ ArcFacts`;
* `segArcCoreOn_good4`: **the arc core on `SliceGood4`**.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- **`ArcFacts` from the regularity of the walk, `SliceGood3` and J1.** -/
theorem arcFacts_of_reg {left : Bool} {X : XDPKind} {ζ : ℕ → Step}
    (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c) (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (hg : SliceGood3 left X ζ)
    (hJ : ∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X ζ k = some p →
      RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range p) = ∅) :
    ArcFacts left X ζ := by
  intro m pm hpm
  refine ⟨?_, ?_⟩
  · intro k p q θ hmk hp hq hθ
    obtain ⟨x0, hx0, hpQ⟩ := qGeod_isQMost hp
    obtain ⟨x0', hx0', hqQ⟩ := qGeod_isQMost hq
    have hout0 : HasOut ζ x0 := hasOut_of_tail (hpQ.1.2.1 0).1 hpQ.1.1
    obtain ⟨Kq, hKq⟩ := seg_present_stage hqQ.1 0
    have hsub := (hg.1.2 m k pm p q θ false hpm hp hq hθ
      (by simp only [Bool.false_eq_true, ite_false]; omega)).1
    have hqD : q 0 ∈ SideEdgesHalf ζ (Set.range pm) false :=
      hg.1.1.2.2.2.2.1 m k pm q hpm hq (by omega) ⟨0, rfl⟩
    filter_upwards [eventually_arc_outerOne hL hR' hR (p := p) (q := q) (θ := θ) hx0 hx0' hout0,
      eventually_outerOne_xk hL hR' hR hx0, eventually_ge_atTop Kq] with K hV hO0 hKge x x' B hc L
    have ex : x = x0 := Option.some.inj (L.hp.1.symm.trans hpQ.1.1)
    have ex' : x' = x0' := Option.some.inj (L.hq.1.symm.trans hqQ.1.1)
    subst ex ex'
    have hs := good_stageN ζ K
    have hBD : ∀ b ∈ B, b / 2 ∈ SideEdgesHalf ζ (Set.range pm) false := fun b hb =>
      hsub (L.walk_mem_D b (mem_sliceWalk.mpr (Or.inr (Or.inr hb))))
    have hlt : ∀ b ∈ B, b < 2 * (stageN ζ K).E.length := fun b hb =>
      CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (L.F.sub b hb)
    have hstep := arc_step_of_unique L hBD (fun i h g hg hvg =>
      (hV B hc L.F (i + 1) h).2 g hg _ (L.F.sub _ (List.getElem_mem h)) hvg rfl)
    have hout := arcR_out L hqD (hKq K hKge 0 le_rfl)
    have hlast : B.getLast L.F.ne ∈ B := List.getLast_mem _
    have hen := walk_last_en L.F.walk L.F.ne
    refine ⟨fun hk => ?_, fun hk p0 θ0 xa xa' B0 hc0 hp0 hθ0 L0 a ha => ?_⟩
    · have hpp : p = pm := by
        rw [hk, show m + 1 - 1 = m by ring] at hp
        exact Option.some.inj (hp.symm.trans hpm)
      subst hpp
      exact ⟨L.F.ne, root_anchor_right hpQ.1 (hJ m _ hpm) (L.hpK 0 (Nat.zero_le _)) hO0
        (L.F.sub _ hlast) hen (hBD _ hlast), hstep, hout⟩
    · have exa : xa' = x := Option.some.inj (L0.hq.1.symm.trans hpQ.1.1)
      subst exa
      have hamem : a ∈ B0 := by
        cases B0 with
        | nil => simp at ha
        | cons b T =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          rw [← ha]; simp
      have hva : (stageN ζ K).vt a = xa' := by
        cases B0 with
        | nil => simp at ha
        | cons b T =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          rw [← ha]
          exact walk_head_vt L0.F.walk (by simp)
      have hs0 := L0.F.sub a hamem
      exact ⟨L.F.ne, stageNext_outer_next hs (L.F.sub _ hlast) (hlt _ hlast)
        (CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hs0)
        (fun g hg hvg => hO0.2 g hg a hs0 (hvg.trans hen) hva) (hBD _ hlast), hstep, hout⟩
  · intro k p q θ hkm hp hq hθ
    obtain ⟨x0, hx0, hpQ⟩ := qGeod_isQMost hp
    obtain ⟨x0', hx0', hqQ⟩ := qGeod_isQMost hq
    have hout0 : HasOut ζ x0 := hasOut_of_tail (hpQ.1.2.1 0).1 hpQ.1.1
    have hsub := (hg.1.2 m k pm p q θ true hpm hp hq hθ (by simp only [ite_true]; exact hkm)).1
    have hpD : p 0 ∈ SideEdgesHalf ζ (Set.range pm) true :=
      hg.1.1.2.2.2.2.2 m (k - 1) pm p hpm hp (by omega) ⟨0, rfl⟩
    filter_upwards [eventually_arc_outerOne hL hR' hR (p := p) (q := q) (θ := θ) hx0 hx0' hout0,
      eventually_outerOne_xk hL hR' hR hx0'] with K hV hO0 x x' B hc L
    have ex : x = x0 := Option.some.inj (L.hp.1.symm.trans hpQ.1.1)
    have ex' : x' = x0' := Option.some.inj (L.hq.1.symm.trans hqQ.1.1)
    subst ex ex'
    have hs := good_stageN ζ K
    have hBD : ∀ b ∈ B, b / 2 ∈ SideEdgesHalf ζ (Set.range pm) true := fun b hb =>
      hsub (L.walk_mem_D b (mem_sliceWalk.mpr (Or.inr (Or.inr hb))))
    have hlt : ∀ b ∈ B, b < 2 * (stageN ζ K).E.length := fun b hb =>
      CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (L.F.sub b hb)
    have hstep := arc_step_of_unique L hBD (fun i h g hg hvg =>
      (hV B hc L.F (i + 1) h).2 g hg _ (L.F.sub _ (List.getElem_mem h)) hvg rfl)
    have hout := arcL_out L hpD
    have hpos : 0 < B.length := List.length_pos_iff.mpr L.F.ne
    have hhead : B.head L.F.ne ∈ B := List.head_mem _
    have hvh : (stageN ζ K).vt (B.head L.F.ne) = x' := by
      rw [List.head_eq_getElem]; exact walk_head_vt L.F.walk hpos
    refine ⟨fun hk => ?_, fun hk q1 θ1 xa xa' B1 hc1 hq1 hθ1 L1 a ha => ?_⟩
    · have hqq : q = pm := by
        rw [hk] at hq
        exact Option.some.inj (hq.symm.trans hpm)
      subst hqq
      refine ⟨L.F.ne, fun b hb => ⟨hlt b hb, hBD b hb⟩, ?_, hstep, hout⟩
      rw [xor1_odd]
      exact root_anchor_left hqQ.1 (hJ m _ hpm) (L.hqK 0 (Nat.zero_le _)) hO0 (L.F.sub _ hhead) hvh
    · have exa : xa = x' := Option.some.inj (L1.hp.1.symm.trans hqQ.1.1)
      subst exa
      have e := List.getLast?_eq_some_getLast L1.F.ne
      have ea : a = B1.getLast L1.F.ne := Option.some.inj (ha.symm.trans e)
      subst ea
      have hamem : B1.getLast L1.F.ne ∈ B1 := List.getLast_mem _
      have hena := walk_last_en L1.F.walk L1.F.ne
      have hq' : qGeod left X ζ (k + 1 - 1) = some q := by
        rw [show k + 1 - 1 = k by ring]; exact hq
      have hsub1 := (hg.1.2 m (k + 1) pm q q1 θ1 true hpm hq' hq1 hθ1
        (by simp only [ite_true]; omega)).1
      have haD := hsub1 (L1.walk_mem_D _ (mem_sliceWalk.mpr (Or.inr (Or.inr hamem))))
      have hs1 := L1.F.sub _ hamem
      refine ⟨L.F.ne, fun b hb => ⟨hlt b hb, hBD b hb⟩, ?_, hstep, hout⟩
      exact stageNext_outer_next hs hs1 (CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hs1)
        (hlt _ hhead) (fun g hg hvg => hO0.2 g hg _ (L.F.sub _ hhead) (hvg.trans hena) hvh) haD

/-- **`ArcFacts` holds almost surely.** -/
theorem ae_arcFacts (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ArcFacts left X (shiftSeq ξ 0) := by
  filter_upwards [ae_planeReg W, ae_goodSeq_all W, ae_sliceGood3 W X left,
    ae_rightFaces_inter_leftFaces_empty W X left] with ξ hreg hG hg hJ
  obtain ⟨hLz, hRz⟩ := hG 0
  exact arcFacts_of_reg hLz hRz (hR_of_oscZ hreg.osc) hg hJ

/-- The good set `SliceGood3` with the facts about the outer arcs. -/
def SliceGood4 (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  SliceGood3 left X ζ ∧ ArcFacts left X ζ

/-- **`SliceGood4` holds almost surely.** -/
theorem ae_sliceGood4 (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood4 left X (shiftSeq ξ 0) := by
  filter_upwards [ae_sliceGood3 W X left, ae_arcFacts W X left] with ξ h1 h2
  exact ⟨h1, h2⟩

/-- **The arc core on `SliceGood4`.** -/
theorem segArcCoreOn_good4 (left : Bool) (X : XDPKind) : SegArcCoreOn (SliceGood4 left X) left X :=
  segArcCoreOn_arcFacts left X

end BipolarBusemann.Internal.Section4

end
