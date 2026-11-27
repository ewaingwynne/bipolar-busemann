module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelQBasic

/-!
# Generic facts on `Plan.mkMap` (packet K5b, part 2)

`mkMap_isStd`: the peeled map is a standard marked map as soon as the new `UL'` is a nonempty list of surviving
darts.  `mkMap_iso_of_rem_nil`: if no dart is deleted and `psi = φ`, the peeled map is isomorphic to the marked
map on the same completed map `M.B` with the new data.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

theorem Plan.mkMap_isStd (h : P.OK M) (hne : P.UL' ≠ []) (hk : ∀ d ∈ P.UL', ¬ P.rem M d) :
    (Plan.mkMap h).IsStd := by
  refine ⟨fun d hd => hd, ?_⟩
  have hv := Plan.map_val_liftKept_of (M := M) (P := P) hk
  have hne' : Plan.liftKept M P P.UL' ≠ [] := by
    intro h0; rw [h0] at hv; simp at hv; exact hne hv
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil hne'
  show ((Plan.mkMap h).UL.headD _) ∈ (Plan.mkMap h).outerList
  have : (Plan.mkMap h).UL = x :: rest := hx
  rw [this]
  simp only [List.headD_cons, outerList]
  rw [this]; simp

/-- No deleted dart and `psi = φ`: the peeled map is the same map with new lists. -/
noncomputable def Plan.mkMapIsoNil (h : P.OK M) (hrem : ∀ d, ¬ P.rem M d)
    (hpsi : ∀ d, P.psi M d = M.B.toCombinatorialMap.faceSucc d) :
    QIso (Plan.mkMap h) (⟨M.B, P.miss', P.UL', P.UR', P.LR', P.LL'⟩ : QMap D) := by
  refine Plan.mkMapIso h _ ⟨Subtype.val, fun d => ⟨d, hrem d⟩, fun _ => rfl, fun _ => rfl⟩
    (fun d => rfl) (fun d => ?_) (fun d => Iff.rfl) (fun d => Iff.rfl) ?_ ?_ ?_ ?_
  · show (Plan.keptPsi h d).1 = _
    rw [Plan.keptPsi_val]; exact hpsi d.1
  · exact (Plan.map_val_liftKept_of (M := M) (P := P) (l := P.UL') (fun d _ => hrem d)).symm
  · exact (Plan.map_val_liftKept_of (M := M) (P := P) (l := P.UR') (fun d _ => hrem d)).symm
  · exact (Plan.map_val_liftKept_of (M := M) (P := P) (l := P.LR') (fun d _ => hrem d)).symm
  · exact (Plan.map_val_liftKept_of (M := M) (P := P) (l := P.LL') (fun d _ => hrem d)).symm

theorem formPerm_mem_of_mem {l : List D} (hnd : l.Nodup) {d : D} (hd : d ∈ l) : l.formPerm d ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  rw [List.formPerm_apply_getElem l hnd i hi]
  exact List.getElem_mem _

theorem Plan.rem_iff_mem (d : D) :
    P.rem M d ↔ d ∈ P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv := by
  unfold Plan.rem
  simp only [List.mem_append, List.mem_map]
  apply or_congr Iff.rfl
  constructor
  · intro h; exact ⟨_, h, M.B.toCombinatorialMap.edgeInv_invol d⟩
  · rintro ⟨x, hx, rfl⟩; rwa [M.B.toCombinatorialMap.edgeInv_invol]

theorem Plan.disj_of_cover (L : List D) (hnd : L.Nodup)
    (hperm : L.Perm (P.newOuter M ++ (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv))) :
    ∀ d ∈ P.newOuter M, ¬ P.rem M d := by
  have hnd2 := hperm.nodup_iff.mp hnd
  intro d hd hr
  rw [Plan.rem_iff_mem] at hr
  exact (List.nodup_append.mp hnd2).2.2 d hd d hr rfl

/-- A well-formed plan from a cover of the union `L` of the cycles through the cut: `L` is a `φ`-invariant
`Nodup` list, a permutation of the new external cycle and the deleted darts. -/
theorem Plan.ok_of_cover (hnm : ∀ d, ¬ M.B.missing d) (L : List D) (hnd : L.Nodup)
    (hinv : ∀ d, M.B.toCombinatorialMap.faceSucc d ∈ L ↔ d ∈ L)
    (hperm : L.Perm (P.newOuter M ++ (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv)))
    (hne : P.newOuter M ≠ []) : P.OK M := by
  have hnd2 := hperm.nodup_iff.mp hnd
  have hdisj : ∀ d ∈ P.newOuter M, ¬ P.rem M d := by
    intro d hd hr
    rw [Plan.rem_iff_mem] at hr
    exact (List.nodup_append.mp hnd2).2.2 d hd d hr rfl
  have hmem : ∀ d, d ∈ L ↔ d ∈ P.newOuter M ∨ P.rem M d := by
    intro d
    rw [hperm.mem_iff, List.mem_append, Plan.rem_iff_mem]
  have hnd3 : (P.newOuter M).Nodup := (List.nodup_append.mp hnd2).1
  have hpsi_in : ∀ d ∈ P.newOuter M, P.psi M d = (P.newOuter M).formPerm d := by
    intro d hd; unfold Plan.psi; rw [if_pos hd]
  have hpsi_out : ∀ d, d ∉ P.newOuter M → P.psi M d = M.B.toCombinatorialMap.faceSucc d := by
    intro d hd; unfold Plan.psi; rw [if_neg hd]
  have hkept : ∀ d, ¬ P.rem M d → d ∈ L → d ∈ P.newOuter M := by
    intro d hd hL
    rcases (hmem d).mp hL with h1 | h1
    · exact h1
    · exact absurd h1 hd
  refine ⟨hnm, ?_, ?_, ?_⟩
  · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨x, hdisj x (by rw [hx]; simp)⟩
  · intro d hd
    by_cases hL : d ∈ L
    · have hn := hkept d hd hL
      rw [hpsi_in d hn]
      exact hdisj _ (formPerm_mem_of_mem hnd3 hn)
    · have hn : d ∉ P.newOuter M := fun h => hL ((hmem d).mpr (Or.inl h))
      rw [hpsi_out d hn]
      intro hr
      exact (show M.B.toCombinatorialMap.faceSucc d ∉ L from fun h => hL ((hinv d).mp h))
        ((hmem _).mpr (Or.inr hr))
  · intro a ha b hb hab
    by_cases hLa : a ∈ L <;> by_cases hLb : b ∈ L
    · have na := hkept a ha hLa
      have nb := hkept b hb hLb
      rw [hpsi_in a na, hpsi_in b nb] at hab
      exact ((List.formPerm (P.newOuter M)).injective hab)
    · have na := hkept a ha hLa
      have nb : b ∉ P.newOuter M := fun h => hLb ((hmem b).mpr (Or.inl h))
      rw [hpsi_in a na, hpsi_out b nb] at hab
      exact absurd ((hinv b).mp ((hmem _).mpr (Or.inl (hab ▸ formPerm_mem_of_mem hnd3 na)))) hLb
    · have nb := hkept b hb hLb
      have na : a ∉ P.newOuter M := fun h => hLa ((hmem a).mpr (Or.inl h))
      rw [hpsi_in b nb, hpsi_out a na] at hab
      exact absurd ((hinv a).mp ((hmem _).mpr (Or.inl (hab ▸ formPerm_mem_of_mem hnd3 nb)))) hLa
    · have na : a ∉ P.newOuter M := fun h => hLa ((hmem a).mpr (Or.inl h))
      have nb : b ∉ P.newOuter M := fun h => hLb ((hmem b).mpr (Or.inl h))
      rw [hpsi_out a na, hpsi_out b nb] at hab
      exact M.B.toCombinatorialMap.faceSucc.injective hab

end QMap

end BipolarBusemann

end
