module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodExtMap
public import BipolarBusemann.Internal.Quadrant.FinGeodSym

/-!
# The sides in `M_x⁺` (packet G3, Claim C)

For a source-sink path `G` of `M_x⁺` whose image `PG` in `M` lies between `PL` and `PR` (so that, by
`sym_sideDarts`, `PL` lies in the closed left side and `PR` in the closed right side of `PG`), the
side colouring of `PG` pulled back along `ι1 ∘ ι2` is the side colouring of `G` in `M_x⁺`.
Consequently `SideDarts M_x⁺ G c` is the preimage of `SideDarts M PG c`
(`extMap_sideDarts`), and the leftmost geodesic of `M_x⁺` (CG6) is the lift of the barrier-leftmost
geodesic from `x` (`isLeftmostGeodesic_iff_barrierLeftmost`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- A dart of the closed side `c` of a path that is neither on the path nor reversed on it has
colour `c`. -/
theorem side_eq_of_off_seam {P : List (Fin N)} {side : Fin N → Bool} {s t : MapVertex M}
    (hC : CutSetup M P side s t) (c : Bool) {u : Fin N} (hu : u ∉ P) (hu' : M.edgeInv u ∉ P)
    (h : u ∈ SideDarts M P c) : side u = c := by
  have e1 : side (M.edgeInv u) = side u := hC.col.2.2.2 u (by tauto)
  rcases (hC.mem_sideDarts_iff c u).mp h with h1 | h1
  · exact h1
  · rw [e1] at h1; exact h1

variable {PL PR : List (Fin N)}

theorem isSideColouring_restrict2 (hB : IsBipolar M) {s t : MapVertex M} (hPL : IsSSPath M PL)
    (E : ExtMap M PL PR) {PG : List (Fin N)} {sideG : Fin N → Bool} (hCG : CutSetup M PG sideG s t)
    (hL : ∀ d ∈ PL, d ∈ SideDarts M PG true) (hR : ∀ d ∈ PR, d ∈ SideDarts M PG false)
    {G : List (Fin E.N2)} (hG : G.map (E.ι1 ∘ E.ι2) = PG) :
    IsSideColouring E.M2 G (fun d => sideG (E.ι1 (E.ι2 d))) := by
  subst hG
  set PG := G.map (E.ι1 ∘ E.ι2) with hPG
  have hm := hCG.noMissing
  have hPRmem : ∀ x, x ∈ PR ↔ x ∈ E.P'.map E.ι1 := fun x => by rw [E.hP']
  obtain ⟨sideL, hCL⟩ := exists_cutSetup_st hB hCG.src hCG.snk hPL
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hCL.ne_nil
  obtain ⟨d₀, hd₀e, hd₀o⟩ := E.hm1 p0 hp0
  have hb₀ : E.ι1 d₀ ∈ boundarySet M PL sideL false :=
    (hCL.mem_boundary_false _).mpr (Or.inr (by rw [hd₀e]; exact hp0))
  have hout1 := isOuter_cutRight_iff hB hPL E.hR1 E.hr1 E.hm1
  obtain ⟨side1, s1, t1, hC1⟩ := exists_cutSetup E.bip1 E.ss'
  have hout2 := isOuter_cutLeft_iff E.bip1 E.ss' E.hR2 E.hr2 E.hm2
  obtain ⟨p1, hp1⟩ := List.exists_mem_of_ne_nil _ hC1.ne_nil
  obtain ⟨e₀, he₀e, he₀o⟩ := E.hm2 p1 hp1
  have hb₁ : E.ι2 e₀ ∈ boundarySet E.M1 E.P' side1 true :=
    (hC1.mem_boundary_true _).mpr (Or.inr (by rw [he₀e, E.M1.edgeInv_invol]; exact hp1))
  have hPLtail : ∀ e ∈ PL, M.tail e := fun e he => hCL.tail_of_mem he
  have hP'tail : ∀ e ∈ E.P', E.M1.tail e := fun e he => hC1.tail_of_mem he
  have hPRtail : ∀ e ∈ PR, M.tail e := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ((hPRmem e).mp he)
    exact (E.hR1.2.2.2 e').mp (hP'tail e' he')
  have hGlift : ∀ d, E.ι1 (E.ι2 d) ∈ G.map (E.ι1 ∘ E.ι2) ↔ d ∈ G := by
    intro d
    exact ⟨fun h => by
      obtain ⟨d', hd', e⟩ := List.mem_map.mp h
      have := (E.ι1.injective.comp E.ι2.injective) e
      rwa [← this], fun h => List.mem_map_of_mem h⟩
  have hP'lift : ∀ d, E.ι1 d ∈ PR ↔ d ∈ E.P' := by
    intro d
    rw [hPRmem]
    exact ⟨fun h => by
      obtain ⟨d', hd', e⟩ := List.mem_map.mp h
      rwa [← E.ι1.injective e], fun h => List.mem_map_of_mem h⟩
  have hαι : ∀ d, E.ι1 (E.ι2 (E.M2.edgeInv d)) = M.edgeInv (E.ι1 (E.ι2 d)) := by
    intro d; rw [E.hR2.1, E.hR1.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases hd with hu | hGd
    · obtain ⟨-, htl, ho⟩ := hu
      have htl1 : E.M1.tail (E.ι2 d) := (E.hR2.2.2.2 d).mp htl
      have htl0 : M.tail (E.ι1 (E.ι2 d)) := (E.hR1.2.2.2 _).mp htl1
      rcases (hout2 d).mp ho with h | h
      · -- `ι2 d` is an upper-left dart of `M1`
        have ho1 : E.M1.IsOuter (E.ι2 d) := h.2.2
        have hPLm : E.ι1 (E.ι2 d) ∈ PL := by
          rcases (hout1 _).mp ho1 with h' | h'
          · exact absurd htl0 h'.2.1
          · exact h'
        have hmem := hL _ hPLm
        by_cases hin : E.ι1 (E.ι2 d) ∈ PG
        · exact hCG.side_of_mem hin
        · refine side_eq_of_off_seam hCG true hin ?_ hmem
          intro h2
          exact absurd htl0 ((FaceShape.tail_edgeInv hm _).mp (hCG.tail_of_mem h2))
      · exact absurd htl1 ((FaceShape.tail_edgeInv E.bip1.noMissing _).mp (hP'tail _ h))
    · exact hCG.side_of_mem ((hGlift d).mpr hGd)
  · intro d hd
    have key : ∀ e : Fin N, M.edgeInv e ∈ PR → sideG e = false := by
      intro e he
      have hαe := hR _ he
      by_cases hin : M.edgeInv e ∈ PG
      · exact hCG.col.2.1 e (Or.inr hin)
      · have hin2 : M.edgeInv (M.edgeInv e) ∉ PG := by
          rw [M.edgeInv_invol]
          intro h2
          exact (FaceShape.tail_edgeInv hm e).mp (by
            have := hPRtail _ he
            exact this) (hCG.tail_of_mem h2)
        have h1 := side_eq_of_off_seam hCG false hin hin2 hαe
        have e1 : sideG (M.edgeInv e) = sideG e := by
          have := hCG.col.2.2.2 e (by
            intro h3
            rcases h3 with h3 | h3
            · exact (FaceShape.tail_edgeInv hm e).mp (hPRtail _ he) (hCG.tail_of_mem h3)
            · exact hin h3)
          exact this
        rw [← e1]; exact h1
    rcases hd with hl | hGd
    · obtain ⟨-, hntl, ho⟩ := hl
      have hntl1 : ¬ E.M1.tail (E.ι2 d) := fun h => hntl ((E.hR2.2.2.2 d).mpr h)
      rcases (hout2 d).mp ho with h | h
      · exact absurd h.2.1 hntl1
      · apply key
        rw [← E.hR1.1]
        exact (hP'lift _).mpr h
    · apply hCG.col.2.1 _ (Or.inr _)
      rw [← hαι]
      exact (hGlift _).mpr hGd
  · intro d hd
    have hdp2 : d ∈ CutSetup.Dp E.M1 side1 true E.ι2 := by
      by_contra hnd
      exact hd ((hC1.isOuter_iff E.hR2 E.hr2 he₀o hb₁ d).mpr ((CutSetup.not_dp_iff E.hr2).mp hnd))
    have hdin2 : Din E.M1 side1 true (E.ι2 d) := hdp2
    have hdp1 : E.ι2 d ∈ CutSetup.Dp M sideL false E.ι1 := by
      by_contra hnd
      exact hdin2.1 ((hCL.isOuter_iff E.hR1 E.hr1 hd₀o hb₀ _).mpr ((CutSetup.not_dp_iff E.hr1).mp hnd))
    have hdin1 : Din M sideL false (E.ι1 (E.ι2 d)) := hdp1
    change sideG (E.ι1 (E.ι2 (E.M2.toCombinatorialMap.faceSucc d))) = sideG (E.ι1 (E.ι2 d))
    rw [hC1.restr_faceSucc_din E.hR2 E.hr2 hdin2, hCL.restr_faceSucc_din E.hR1 E.hr1 hdin1]
    exact hCG.col.2.2.1 _ hdin1.1
  · intro d hd
    change sideG (E.ι1 (E.ι2 (E.M2.edgeInv d))) = sideG (E.ι1 (E.ι2 d))
    rw [hαι]
    apply hCG.col.2.2.2
    intro h
    apply hd
    rcases h with h | h
    · exact Or.inl ((hGlift d).mp h)
    · right; exact (hGlift _).mp (by rw [hαι]; exact h)

section Main

variable {s t x : MapVertex M} {Lx RL RR : List (Fin N)}

/-- **Claim C (sides).**  For a path `G` of `M_x⁺` with image `Lx ++ g`, the closed side of `G` in
`M_x⁺` is the preimage of the closed side of `Lx ++ g` in `M`. -/
theorem extMap_sideDarts (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) {G : List (Fin E.N2)}
    {g : List (Fin N)} (hg : IsDartPathFromTo M x t g) (hG : G.map (E.ι1 ∘ E.ι2) = Lx ++ g)
    (c : Bool) (d : Fin E.N2) :
    d ∈ SideDarts E.M2 G c ↔ E.ι1 (E.ι2 d) ∈ SideDarts M (Lx ++ g) c := by
  have hPL : IsSSPath M (Lx ++ RL) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RL).mpr ⟨x, hLx, hRL.1⟩)
  have hPR : IsSSPath M (Lx ++ RR) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RR).mpr ⟨x, hLx, hRR.1⟩)
  have hPG : IsSSPath M (Lx ++ g) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx g).mpr ⟨x, hLx, hg⟩)
  obtain ⟨sideG, hCG⟩ := exists_cutSetup_st hB hs ht hPG
  have hL := sym_sideDarts hB hPL hPG false (fun d hd => hRL.2 g hg d hd)
  have hR := sym_sideDarts hB hPR hPG true (fun d hd => hRR.2 g hg d hd)
  have hcol := isSideColouring_restrict2 hB hPL E hCG (by simpa using hL) (by simpa using hR) hG
  obtain ⟨s2, t2, hs2, ht2, hs2e, ht2e⟩ := extMap_st hB hs ht hRL hRR hLx E
  have hGp : IsDartPathFromTo E.M2 s2 t2 G :=
    (extMap_paths hB hs ht hRL hRR hLx E hs2e ht2e G).mpr ⟨g, hg, hG⟩
  obtain ⟨side2, hC2⟩ := exists_cutSetup_st E.bip2 hs2 ht2
    (isSSPath_of_dartPathFromTo E.bip2 hs2 ht2 hGp)
  have hC2' : CutSetup E.M2 G (fun d => sideG (E.ι1 (E.ι2 d))) s2 t2 :=
    ⟨hC2.bip, hC2.src, hC2.snk, hC2.path, hC2.simple, hcol⟩
  have e := sideColouring_unique hC2 hC2'
  rw [hC2.mem_sideDarts_iff, hCG.mem_sideDarts_iff, e]
  have hαι : E.ι1 (E.ι2 (E.M2.edgeInv d)) = M.edgeInv (E.ι1 (E.ι2 d)) := by
    rw [E.hR2.1, E.hR1.1]
  simp only [hαι]

/-- **Claim C.**  A path `G` of `M_x⁺` with image `Lx ++ g` is the leftmost XDP geodesic of
`M_x⁺` (CG6) iff `g` is the barrier-leftmost XDP geodesic from `x`.  The closed right side of `G`
in `M_x⁺` is the region between `Lx ++ g` and the barrier `Lx ++ RR`. -/
theorem isLeftmostGeodesic_iff_barrierLeftmost (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hRL : IsLeftmostDirected M x t Lx RL)
    (hRR : IsRightmostDirected M x t Lx RR) (hLx : IsDartPathFromTo M s x Lx)
    (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) {G : List (Fin E.N2)} {g : List (Fin N)}
    (hG : G.map (E.ι1 ∘ E.ι2) = Lx ++ g) :
    IsLeftmostGeodesic E.M2 X G ↔ IsBarrierLeftmost M X x t Lx RR g := by
  constructor
  · rintro ⟨hGg, hleft⟩
    obtain ⟨g', hg', hGe⟩ := (extMap_geodesic hB X hs ht hRL hRR hLx E G).mp hGg
    have hgg : g' = g := List.append_cancel_left (hGe.symm.trans hG)
    subst hgg
    refine ⟨hg', fun k hk d hd => ?_⟩
    obtain ⟨Q, hQ⟩ := extMap_surj hB hs ht hRL hRR hLx E hk.1
    have hQg := (extMap_geodesic hB X hs ht hRL hRR hLx E Q).mpr ⟨k, hk, hQ⟩
    rw [← hQ] at hd
    obtain ⟨d2, hd2, rfl⟩ := List.mem_map.mp hd
    refine ⟨?_, ?_⟩
    · exact (extMap_sideDarts hB hs ht hRL hRR hLx E hg'.1 hG false d2).mp (hleft Q hQg d2 hd2)
    · simpa using (extMap_range hB hs ht hRL hRR hLx E d2).2
  · rintro ⟨hgg, hbar⟩
    refine ⟨(extMap_geodesic hB X hs ht hRL hRR hLx E G).mpr ⟨g, hgg, hG⟩, fun Q hQ d hd => ?_⟩
    obtain ⟨k, hk, hQk⟩ := (extMap_geodesic hB X hs ht hRL hRR hLx E Q).mp hQ
    have hmem : E.ι1 (E.ι2 d) ∈ Lx ++ k := by
      rw [← hQk]; exact List.mem_map_of_mem hd
    exact (extMap_sideDarts hB hs ht hRL hRR hLx E hgg.1 hG false d).mpr (hbar k hk _ hmem).1

/-- **Claims C and D via CG6.**  Applying `CutGlue.existsUnique_leftmostGeodesic` to `M_x⁺` gives
the barrier-leftmost XDP geodesic from `x`, and it is the unique one. -/
theorem exists_unique_barrierLeftmost_via_cg6 (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s)
    (ht : IsSinkV M t) (hRL : IsLeftmostDirected M x t Lx RL)
    (hRR : IsRightmostDirected M x t Lx RR) (hLx : IsDartPathFromTo M s x Lx)
    (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) : ∃! g, IsBarrierLeftmost M X x t Lx RR g := by
  obtain ⟨G, hG, hGu⟩ := existsUnique_leftmostGeodesic E.bip2 X
  obtain ⟨g, hgg, hGe⟩ := (extMap_geodesic hB X hs ht hRL hRR hLx E G).mp hG.1
  refine ⟨g, (isLeftmostGeodesic_iff_barrierLeftmost hB X hs ht hRL hRR hLx E hGe).mp hG, ?_⟩
  intro g' hg'
  obtain ⟨Q, hQ⟩ := extMap_surj hB hs ht hRL hRR hLx E hg'.1.1
  have hQl := (isLeftmostGeodesic_iff_barrierLeftmost hB X hs ht hRL hRR hLx E hQ).mpr hg'
  have := hGu Q hQl
  subst this
  exact List.append_cancel_left (hQ.symm.trans hGe)

end Main

end FinGeod

end BipolarBusemann

end
