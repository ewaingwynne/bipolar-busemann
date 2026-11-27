module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR18

/-!
# The face case: the sink of the peeled map (packet K5c, part 19)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D}

namespace FaceHyp

variable {l : D} {U fwd bwd : List D} (hh : FaceHyp M l U fwd bwd)

include hh

theorem UR_split : M.UR = M.UR.take bwd.length ++ M.UR.drop bwd.length :=
  (List.take_append_drop _ _).symm

theorem phi_fl_eq {fl yh : D} (hfl : fwd.getLast? = some fl)
    (hyh : (bwd ++ [M.B.toCombinatorialMap.edgeInv l]).head? = some yh) :
    M.B.toCombinatorialMap.faceSucc fl = yh :=
  hh.C_cycle.apply_of_lin (lin_append_cross hfl hyh)

theorem sink_kept (hOK : (facePlan M l U fwd bwd.length).OK M) :
    ∃ t : MapVertex (Plan.mkMap hOK).B, FaceShape.IsSnk (Plan.mkMap hOK).B t ∧
      (∀ w, FaceShape.IsSnk (Plan.mkMap hOK).B w → w = t) ∧
      ∀ d, ((Plan.mkMap hOK).UL ++ (Plan.mkMap hOK).UR).getLast? = some d →
        dartHeadVertex (Plan.mkMap hOK).B d = t := by
  obtain ⟨tM, hsnk, huniq, hlast⟩ := hh.isQ.sink
  have hm : ∀ d, ¬ M.B.missing d := hh.isQ.noMissing
  obtain ⟨fh, fl, -, hfh, hfl, -, -⟩ := hh.junc_cases
  obtain ⟨xl', yh, hxl', hyh, hα2⟩ := hh.junc_data
  have hφfl := hh.phi_fl_eq hfl hyh
  have hvL : ((Plan.mkMap hOK).UL ++ (Plan.mkMap hOK).UR).map Subtype.val =
      U ++ fwd ++ M.UR.drop bwd.length := by
    rw [List.map_append, hh.UL_val hOK, hh.UR_val hOK]
  have hne : (Plan.mkMap hOK).UL ++ (Plan.mkMap hOK).UR ≠ [] := by
    intro h0
    have := congrArg List.length h0
    have h1 := hh.mkMap_UL_ne hOK
    simp only [List.length_append, List.length_nil] at this
    have : (Plan.mkMap hOK).UL.length = 0 := by omega
    exact h1 (List.length_eq_zero_iff.mp this)
  obtain ⟨d'', hd''⟩ : ∃ d'', ((Plan.mkMap hOK).UL ++ (Plan.mkMap hOK).UR).getLast? = some d'' :=
    ⟨_, List.getLast?_eq_getLast_of_ne_nil hne⟩
  have hd''val : (U ++ fwd ++ M.UR.drop bwd.length).getLast? = some d''.1 := by
    rw [← hvL, List.getLast?_map, hd'']; rfl
  have hdfl : M.UR.drop bwd.length = [] → d''.1 = fl := by
    intro hD
    rw [hD] at hd''val
    have h2 : (U ++ fwd ++ ([] : List D)).getLast? = some fl := by
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hh.fwd_ne]; exact hfl
    rw [h2] at hd''val; exact (Option.some.inj hd''val).symm
  -- the head vertex of the last dart is the sink of `M`
  have hhead : dartHeadVertex M.B d''.1 = tM := by
    by_cases hD : M.UR.drop bwd.length = []
    · rw [hdfl hD]
      have e1 : dartHeadVertex M.B fl = dartTailVertex M.B yh := by
        rw [← hφfl, FaceShape.vtx_phi]
      have e2 : dartTailVertex M.B yh = dartHeadVertex M.B xl' := by
        rw [← hα2]; rfl
      rw [e1, e2]
      apply hlast
      have : M.UL ++ M.UR = U ++ (l :: M.UR.take bwd.length) := by
        rw [hh.UL]
        nth_rewrite 1 [hh.UR_split]
        rw [hD]; simp
      rw [this, List.getLast?_append_of_ne_nil _ (by simp)]; exact hxl'
    · have hz : M.UR.getLast? = some d''.1 := by
        have : (U ++ fwd ++ M.UR.drop bwd.length).getLast? = (M.UR.drop bwd.length).getLast? := by
          rw [List.getLast?_append_of_ne_nil _ hD]
        rw [this] at hd''val
        nth_rewrite 1 [hh.UR_split]
        rw [List.getLast?_append_of_ne_nil _ hD]; exact hd''val
      apply hlast
      have hURne : M.UR ≠ [] := by
        intro h0; rw [h0] at hz; simp at hz
      rw [hh.UL, List.getLast?_append_of_ne_nil _ hURne]
      exact hz
  have hsM : FaceShape.IsSnk M.B (dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv d''.1)) := by
    have : dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv d''.1) = dartHeadVertex M.B d''.1 := rfl
    rw [this, hhead]; exact hsnk
  refine ⟨dartHeadVertex (Plan.mkMap hOK).B d'', ?_, ?_, ?_⟩
  · refine (Plan.keptB_isSnk_iff hOK hh.junc (Plan.keptAlpha M _ d'')).mpr ?_
    intro y hy
    exact FaceShape.sink_no_tail hm hsM hy
  · intro w hw
    induction w using Quotient.inductionOn with
    | h x =>
      have hw' := (Plan.keptB_isSnk_iff hOK hh.junc x).mp hw
      have hfin : M.B.toCombinatorialMap.rot.SameCycle x.1 (M.B.toCombinatorialMap.edgeInv d''.1) →
          Quotient.mk (Equiv.Perm.SameCycle.setoid (Plan.keptCM hOK).rot) x =
            dartHeadVertex (Plan.mkMap hOK).B d'' := fun hs =>
        (FaceShape.vtx_eq_iff (Plan.keptB hOK) x (Plan.keptAlpha M _ d'')).mpr
          ((Plan.sameCycle_keptRot_iff hh.junc x (Plan.keptAlpha M _ d'')).mpr hs)
      by_cases hall : ∀ y, M.B.toCombinatorialMap.rot.SameCycle x.1 y →
          ¬ (facePlan M l U fwd bwd.length).rem M y
      · apply hfin
        have hsM' : FaceShape.IsSnk M.B (dartTailVertex M.B x.1) := by
          by_contra hns
          obtain ⟨y, hxy, hy⟩ := (FaceShape.notSink_iff hm x.1).mp hns
          exact hw' ⟨y, hall y hxy⟩ hxy hy
        have h1 := huniq _ hsM'
        have h2 : dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv d''.1) = tM := by
          have : dartTailVertex M.B (M.B.toCombinatorialMap.edgeInv d''.1) = dartHeadVertex M.B d''.1 := rfl
          rw [this, hhead]
        exact (FaceShape.vtx_eq_iff M.B _ _).mp (h1.trans h2.symm)
      · simp only [not_forall, not_not] at hall
        obtain ⟨r, hxr, hr⟩ := hall
        obtain ⟨y, hy, hky, hry⟩ := exists_boundary hr x.2 hxr.symm
        have hxy : M.B.toCombinatorialMap.rot.SameCycle x.1 y := hxr.trans hry
        rcases hh.boundary hy hky with hyl | ⟨fl', hfl', hφ⟩
        · exfalso
          have hfhm : fh ∈ fwd := List.mem_of_mem_head? hfh
          have hfh_eq : fwd.head hh.fwd_ne = fh := by
            have := List.head?_eq_head hh.fwd_ne
            rw [hfh] at this; exact (Option.some.inj this).symm
          have hsc : M.B.toCombinatorialMap.rot.SameCycle y fh := by
            rw [hyl]
            exact (FaceShape.vtx_eq_iff M.B _ _).mp (by rw [← hfh_eq]; exact hh.tail_fwd_head.symm)
          have := hw' ⟨fh, hh.fwd_kept fh hfhm⟩ (hxy.trans hsc)
          exact this (hh.fwd_tail fh hfhm)
        · have hflfl : fl' = fl := Option.some.inj (hfl'.symm.trans hfl)
          subst hflfl
          have hyy : y = yh := by rw [← hφ]; exact hφfl
          by_cases hD : M.UR.drop bwd.length = []
          · apply hfin
            rw [hdfl hD]
            have hsc : M.B.toCombinatorialMap.rot.SameCycle y (M.B.toCombinatorialMap.edgeInv fl') := by
              rw [← hφ]
              exact (FaceShape.vtx_eq_iff M.B _ _).mp (FaceShape.vtx_phi M.B fl')
            exact hxy.trans hsc
          · exfalso
            obtain ⟨u, hu⟩ : ∃ u, (M.UR.drop bwd.length).head? = some u :=
              ⟨_, List.head?_eq_head hD⟩
            have huUR : u ∈ M.UR.drop bwd.length := List.mem_of_mem_head? hu
            have hukept : ¬ (facePlan M l U fwd bwd.length).rem M u :=
              hh.newOuter_kept u (by rw [hh.newOuter_eq]; simp [huUR])
            have hup := hh.isQ.chain_upper
            have hlin : Lin (M.UL ++ M.UR) xl' u := by
              have : M.UL ++ M.UR = (U ++ (l :: M.UR.take bwd.length)) ++ M.UR.drop bwd.length := by
                rw [hh.UL]
                nth_rewrite 1 [hh.UR_split]
                simp
              rw [this]
              exact lin_append_cross (by rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hxl') hu
            obtain ⟨pre, suf, he⟩ := hlin
            have h2 := hup.infix (l₁ := [xl', u]) ⟨pre, suf, by rw [he]; simp⟩
            simp only [List.isChain_pair] at h2
            have hsc : M.B.toCombinatorialMap.rot.SameCycle y u := by
              apply (FaceShape.vtx_eq_iff M.B _ _).mp
              rw [hyy, ← hα2]
              exact h2
            have := hw' ⟨u, hukept⟩ (hxy.trans hsc)
            have hfu : M.B.tail u := hh.isQ.fwd u (List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inl (List.mem_append.mpr (Or.inr (List.mem_of_mem_drop huUR)))))))
            exact this hfu
  · intro d hd
    rw [hd''] at hd
    rw [← Option.some.inj hd]

end FaceHyp

end QMap

end BipolarBusemann

end
