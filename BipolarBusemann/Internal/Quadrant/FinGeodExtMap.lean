module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodExt
public import BipolarBusemann.Internal.Quadrant.FinGeodBead

/-!
# The extension `M_x⁺` (packet G3, deliverable 1)

For a bipolar map `M`, a vertex `x`, a directed path `Lx` from the source to `x` and the leftmost
and rightmost directed paths `RL`, `RR` from `x` to the sink, put `PL = Lx ++ RL` and
`PR = Lx ++ RR`.  `ExtMap M PL PR` is `M_x⁺ = cutLeft (cutRight M PL) PR`: the right piece of `M`
cut along `PL`, then the left piece of that cut along the lift `P'` of `PR`.

* `exists_extMap` (Claim A): the data exist and both pieces are bipolar;
* `extMap_paths`, `extMap_geodesic` (Claim B): the source-sink dart paths (the XDP geodesics) of
  `M_x⁺` are exactly the paths `Lx ++ g` with `g` a dart path (an XDP geodesic) from `x` to the
  sink, transported along the embedding `ι1 ∘ ι2`;
* `extMap_range` : the dart set of `M_x⁺` is `SideDarts M PL false ∩ SideDarts M PR true`, the
  region between the two barriers.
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

/-- The data of `M_x⁺ = cutLeft (cutRight M PL) PR`. -/
structure ExtMap (M : DirectedMapWithMissing (Fin N)) (PL PR : List (Fin N)) where
  N1 : ℕ
  M1 : DirectedMapWithMissing (Fin N1)
  ι1 : Fin N1 ↪ Fin N
  hR1 : IsRestriction M M1 ι1
  hr1 : Set.range ι1 = SideDarts M PL false
  hm1 : ∀ d ∈ PL, ∃ d', ι1 d' = d ∧ M1.IsOuter d'
  bip1 : IsBipolar M1
  P' : List (Fin N1)
  hP' : P'.map ι1 = PR
  ss' : IsSSPath M1 P'
  N2 : ℕ
  M2 : DirectedMapWithMissing (Fin N2)
  ι2 : Fin N2 ↪ Fin N1
  hR2 : IsRestriction M1 M2 ι2
  hr2 : Set.range ι2 = SideDarts M1 P' true
  hm2 : ∀ d ∈ P', ∃ d', ι2 d' = M1.edgeInv d ∧ M2.IsOuter d'
  bip2 : IsBipolar M2

/-- **Claim A**: `M_x⁺` exists and is bipolar (both pieces). -/
theorem exists_extMap (hB : IsBipolar M) {PL PR : List (Fin N)} (hPL : IsSSPath M PL)
    (hPR : IsSSPath M PR) (hLR : ∀ d ∈ PR, d ∈ SideDarts M PL false) :
    Nonempty (ExtMap M PL PR) := by
  obtain ⟨s, hs, -⟩ := hB.exists_source
  obtain ⟨t, ht, -⟩ := hB.exists_sink
  obtain ⟨N1, M1, ι1, hR1, hr1, hm1, hB1, -, -⟩ := exists_cutRight hB hPL
  obtain ⟨P', hP'⟩ := exists_map_of_subset_range ι1 PR (fun d hd => by rw [hr1]; exact hLR d hd)
  obtain ⟨sideL, hCL⟩ := exists_cutSetup_st hB hs ht hPL
  obtain ⟨s1, hs1⟩ := hCL.exists_vmap_source hR1 hr1
  obtain ⟨t1, ht1⟩ := hCL.exists_vmap_sink hR1 hr1
  have hs1' : IsSourceV M1 s1 := (hCL.isSourceV_iff hR1 hr1 s1).mpr hs1
  have ht1' : IsSinkV M1 t1 := (hCL.isSinkV_iff hR1 hr1 t1).mpr ht1
  have hpath : IsDartPathFromTo M1 s1 t1 P' := by
    apply dartPath_of_map hR1
    rw [hs1, ht1, hP']
    exact ssPath_dart hB hs ht hPR
  have hss : IsSSPath M1 P' := isSSPath_of_dartPathFromTo hB1 hs1' ht1' hpath
  obtain ⟨N2, M2, ι2, hR2, hr2, hm2, hB2, -, -⟩ := exists_cutLeft hB1 hss
  exact ⟨⟨N1, M1, ι1, hR1, hr1, hm1, hB1, P', hP', hss, N2, M2, ι2, hR2, hr2, hm2, hB2⟩⟩

section Paths

variable {s t x : MapVertex M} {Lx RL RR : List (Fin N)}

/-- The dart set of `M_x⁺` is the region between the barriers. -/
theorem extMap_range (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) (d : Fin E.N2) :
    E.ι1 (E.ι2 d) ∈ SideDarts M (Lx ++ RL) false ∧ E.ι1 (E.ι2 d) ∈ SideDarts M (Lx ++ RR) true := by
  have hPL : IsSSPath M (Lx ++ RL) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RL).mpr ⟨x, hLx, hRL.1⟩)
  have hPR : IsSSPath M (Lx ++ RR) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RR).mpr ⟨x, hLx, hRR.1⟩)
  obtain ⟨sideR, hCR⟩ := exists_cutSetup_st hB hs ht hPR
  obtain ⟨side1, s1, t1, hC1⟩ := exists_cutSetup E.bip1 E.ss'
  refine ⟨E.hr1 ▸ ⟨_, rfl⟩, ?_⟩
  have h2 : E.ι2 d ∈ SideDarts E.M1 E.P' true := E.hr2 ▸ ⟨d, rfl⟩
  exact (sideDarts_restrict_true hB hPL hCR (fun e he => hRR.2 RL hRL.1 e (by simp [he]))
    E.hR1 E.hr1 E.hm1 E.hP' hC1 _).mp h2

theorem lift2_path (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) {u v : MapVertex E.M2} {Q : List (Fin E.N2)}
    (h : IsDartPathFromTo E.M2 u v Q) :
    IsDartPathFromTo M (vmap E.hR1 (vmap E.hR2 u)) (vmap E.hR1 (vmap E.hR2 v)) (Q.map (E.ι1 ∘ E.ι2)) := by
  have := lift_dartPath E.hR1 (lift_dartPath E.hR2 h)
  simpa [List.map_map] using this

theorem extMap_st (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) :
    ∃ s2 t2, IsSourceV E.M2 s2 ∧ IsSinkV E.M2 t2 ∧ vmap E.hR1 (vmap E.hR2 s2) = s ∧
      vmap E.hR1 (vmap E.hR2 t2) = t := by
  have hPL : IsSSPath M (Lx ++ RL) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RL).mpr ⟨x, hLx, hRL.1⟩)
  obtain ⟨sideL, hCL⟩ := exists_cutSetup_st hB hs ht hPL
  obtain ⟨s1, hs1⟩ := hCL.exists_vmap_source E.hR1 E.hr1
  obtain ⟨t1, ht1⟩ := hCL.exists_vmap_sink E.hR1 E.hr1
  have hs1' : IsSourceV E.M1 s1 := (hCL.isSourceV_iff E.hR1 E.hr1 s1).mpr hs1
  have ht1' : IsSinkV E.M1 t1 := (hCL.isSinkV_iff E.hR1 E.hr1 t1).mpr ht1
  obtain ⟨side1, hC1⟩ := exists_cutSetup_st E.bip1 hs1' ht1' E.ss'
  obtain ⟨s2, hs2⟩ := hC1.exists_vmap_source E.hR2 E.hr2
  obtain ⟨t2, ht2⟩ := hC1.exists_vmap_sink E.hR2 E.hr2
  exact ⟨s2, t2, (hC1.isSourceV_iff E.hR2 E.hr2 s2).mpr hs2, (hC1.isSinkV_iff E.hR2 E.hr2 t2).mpr ht2,
    by rw [hs2, hs1], by rw [ht2, ht1]⟩

/-- **Claim B (paths).** The source-sink dart paths of `M_x⁺` are the paths `Lx ++ g`, `g` a dart
path from `x` to the sink. -/
theorem extMap_paths (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) {s2 t2 : MapVertex E.M2}
    (hs2 : vmap E.hR1 (vmap E.hR2 s2) = s) (ht2 : vmap E.hR1 (vmap E.hR2 t2) = t)
    (Q : List (Fin E.N2)) :
    IsDartPathFromTo E.M2 s2 t2 Q ↔
      ∃ g, IsDartPathFromTo M x t g ∧ Q.map (E.ι1 ∘ E.ι2) = Lx ++ g := by
  have hPL : IsSSPath M (Lx ++ RL) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RL).mpr ⟨x, hLx, hRL.1⟩)
  have hPR : IsSSPath M (Lx ++ RR) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RR).mpr ⟨x, hLx, hRR.1⟩)
  constructor
  · intro hQ
    have hl := lift2_path E hQ
    rw [hs2, ht2] at hl
    obtain ⟨g, hg, hgp⟩ := region_start hB hs ht hLx hPL hPR hl
      (fun d hd => by
        obtain ⟨d2, -, rfl⟩ := List.mem_map.mp hd
        exact (extMap_range hB hs ht hRL hRR hLx E d2).1)
      (fun d hd => by
        obtain ⟨d2, -, rfl⟩ := List.mem_map.mp hd
        exact (extMap_range hB hs ht hRL hRR hLx E d2).2)
    exact ⟨g, hgp, hg⟩
  · rintro ⟨g, hg, hQg⟩
    have hP : IsDartPathFromTo M s t (Lx ++ g) :=
      (isDartPathFromTo_append_iff s t Lx g).mpr ⟨x, hLx, hg⟩
    have hQ' : IsDartPathFromTo M (vmap E.hR1 (vmap E.hR2 s2)) (vmap E.hR1 (vmap E.hR2 t2))
        ((Q.map E.ι2).map E.ι1) := by
      rw [List.map_map, hQg, hs2, ht2]; exact hP
    exact dartPath_of_map E.hR2 (dartPath_of_map E.hR1 hQ')

/-- Every dart path from `x` to the sink extended by `Lx` is the image of a path of `M_x⁺`. -/
theorem extMap_surj (hB : IsBipolar M) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) {g : List (Fin N)}
    (hg : IsDartPathFromTo M x t g) : ∃ Q : List (Fin E.N2), Q.map (E.ι1 ∘ E.ι2) = Lx ++ g := by
  have hPL : IsSSPath M (Lx ++ RL) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RL).mpr ⟨x, hLx, hRL.1⟩)
  have hPR : IsSSPath M (Lx ++ RR) :=
    isSSPath_of_dartPathFromTo hB hs ht ((isDartPathFromTo_append_iff s t Lx RR).mpr ⟨x, hLx, hRR.1⟩)
  obtain ⟨sideR, hCR⟩ := exists_cutSetup_st hB hs ht hPR
  obtain ⟨side1, s1, t1, hC1⟩ := exists_cutSetup E.bip1 E.ss'
  have hmemL : ∀ d ∈ Lx ++ g, d ∈ Set.range E.ι1 := fun d hd => by
    rw [E.hr1]; exact hRL.2 g hg d hd
  obtain ⟨Q1, hQ1⟩ := exists_map_of_subset_range E.ι1 (Lx ++ g) hmemL
  have hmemR : ∀ d ∈ Q1, d ∈ Set.range E.ι2 := fun d hd => by
    rw [E.hr2]
    refine (sideDarts_restrict_true hB hPL hCR (fun e he => hRR.2 RL hRL.1 e he) E.hR1 E.hr1 E.hm1
      E.hP' hC1 d).mpr ?_
    exact hRR.2 g hg _ (by rw [← hQ1]; exact List.mem_map_of_mem hd)
  obtain ⟨Q2, hQ2⟩ := exists_map_of_subset_range E.ι2 Q1 hmemR
  exact ⟨Q2, by rw [← hQ1, ← hQ2, List.map_map]⟩

/-- **Claim B (geodesics).** The XDP geodesics of `M_x⁺` are exactly the paths `Lx ++ g`, `g` an XDP
geodesic from `x` to the sink. -/
theorem extMap_geodesic (hB : IsBipolar M) (X : XDPKind) (hs : IsSourceV M s) (ht : IsSinkV M t)
    (hRL : IsLeftmostDirected M x t Lx RL) (hRR : IsRightmostDirected M x t Lx RR)
    (hLx : IsDartPathFromTo M s x Lx) (E : ExtMap M (Lx ++ RL) (Lx ++ RR)) (Q : List (Fin E.N2)) :
    IsXDPGeodesic E.M2 X Q ↔
      ∃ g, IsDartGeodesic M X x t g ∧ Q.map (E.ι1 ∘ E.ι2) = Lx ++ g := by
  obtain ⟨s2, t2, hs2, ht2, hs2e, ht2e⟩ := extMap_st hB hs ht hRL hRR hLx E
  rw [isXDPGeodesic_iff_dart E.bip2 hs2 ht2, isDartGeodesic_iff]
  have hP := extMap_paths hB hs ht hRL hRR hLx E hs2e ht2e
  constructor
  · rintro ⟨hQ, hext⟩
    obtain ⟨g, hg, hQg⟩ := (hP Q).mp hQ
    refine ⟨g, (isDartGeodesic_iff).mpr ⟨hg, fun g' hg' => ?_⟩, hQg⟩
    obtain ⟨Q', hQ'⟩ := extMap_surj hB hs ht hRL hRR hLx E hg'
    have hQ'p := (hP Q').mpr ⟨g', hg', hQ'⟩
    have := hext Q' hQ'p
    have l1 := congrArg List.length hQg
    have l2 := congrArg List.length hQ'
    simp only [List.length_map, List.length_append] at l1 l2
    cases X <;> simp only [ExtLe] at this ⊢ <;> omega
  · rintro ⟨g, hg, hQg⟩
    rw [isDartGeodesic_iff] at hg
    refine ⟨(hP Q).mpr ⟨g, hg.1, hQg⟩, fun Q' hQ' => ?_⟩
    obtain ⟨g', hg', hQ'g⟩ := (hP Q').mp hQ'
    have := hg.2 g' hg'
    have l1 := congrArg List.length hQg
    have l2 := congrArg List.length hQ'g
    simp only [List.length_map, List.length_append] at l1 l2
    cases X <;> simp only [ExtLe] at this ⊢ <;> omega

end Paths

end FinGeod

end BipolarBusemann

end
