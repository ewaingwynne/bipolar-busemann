/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGlue
public import BipolarBusemann.Internal.CutGlue.PartsIso

/-!
# The glue of two maps along a seam (packet CG7, part 19): transport along isomorphisms

An isomorphism `DIso A A₂`, `DIso B B₂` carries a seam configuration of `(A, B)` to one of
`(A₂, B₂)`, and induces a bijection of the glue darts compatible with all the structure
(`SeamCfg.transport`, `SeamCfg.glueIso`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

theorem shape_map {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) {π : Perm α} {π' : Perm β}
    {b : α → Prop} {b' : β → Prop} (hπ : ∀ x, e (π x) = π' (e x)) (hb : ∀ x, b' (e x) ↔ b x)
    {y : α} {a c : ℕ} (h : Shape π b y a c) : Shape π' b' (e y) a c := by
  have hit : ∀ n x, e (π^[n] x) = π'^[n] (e x) := fun n x =>
    ((Function.Semiconj.iterate_right (f := e) (ga := π) (gb := π') hπ n) x)
  obtain ⟨ha, hc, hp, hT, hF⟩ := h
  refine ⟨ha, hc, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [← hp]
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr (fun n => ?_)
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← hit, e.apply_eq_iff_eq]
  · rw [← hit]; exact (hb _).mpr (hT i hi)
  · rw [← hit]; exact fun h' => hF j hj ((hb _).mp h')

theorem iterate_faceSucc_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (h : DIso M M') (n : ℕ) (x : Fin N) :
    h.e (M.toCombinatorialMap.faceSucc^[n] x) = M'.toCombinatorialMap.faceSucc^[n] (h.e x) :=
  (Function.Semiconj.iterate_right (f := h.e) (ga := M.toCombinatorialMap.faceSucc)
    (gb := M'.toCombinatorialMap.faceSucc) (e_faceSucc h) n) x

section Transport

variable {NA NB NA₂ NB₂ : ℕ} {A : DirectedMapWithMissing (Fin NA)}
  {B : DirectedMapWithMissing (Fin NB)} {A₂ : DirectedMapWithMissing (Fin NA₂)}
  {B₂ : DirectedMapWithMissing (Fin NB₂)}

theorem isSrc_diso {M : DirectedMapWithMissing (Fin NA)} {M' : DirectedMapWithMissing (Fin NA₂)}
    (h : DIso M M') (v : MapVertex M) : FaceShape.IsSrc M' (vtxEquiv h v) ↔ FaceShape.IsSrc M v :=
  isSourceV_iff h v

theorem isSnk_diso {M : DirectedMapWithMissing (Fin NA)} {M' : DirectedMapWithMissing (Fin NA₂)}
    (h : DIso M M') (v : MapVertex M) : FaceShape.IsSnk M' (vtxEquiv h v) ↔ FaceShape.IsSnk M v :=
  isSinkV_iff h v

theorem uniq_src_diso {M : DirectedMapWithMissing (Fin NA)} {M' : DirectedMapWithMissing (Fin NA₂)}
    (h : DIso M M') {v : MapVertex M} (_hv : FaceShape.IsSrc M v)
    (hu : ∀ w, FaceShape.IsSrc M w → w = v) :
    ∀ w, FaceShape.IsSrc M' w → w = vtxEquiv h v := by
  intro w hw
  have := hu (vtxEquiv (dsymm h) w) ((isSrc_diso (dsymm h) w).mpr hw)
  rw [← this, vtxEquiv_symm']

theorem uniq_snk_diso {M : DirectedMapWithMissing (Fin NA)} {M' : DirectedMapWithMissing (Fin NA₂)}
    (h : DIso M M') {v : MapVertex M} (_hv : FaceShape.IsSnk M v)
    (hu : ∀ w, FaceShape.IsSnk M w → w = v) :
    ∀ w, FaceShape.IsSnk M' w → w = vtxEquiv h v := by
  intro w hw
  have := hu (vtxEquiv (dsymm h) w) ((isSnk_diso (dsymm h) w).mpr hw)
  rw [← this, vtxEquiv_symm']

/-- A seam configuration transported along isomorphisms. -/
def SeamCfg.transport (C : SeamCfg A B) (hA : DIso A A₂) (hB : DIso B B₂) : SeamCfg A₂ B₂ where
  yA := hA.e C.yA
  yB := hB.e C.yB
  ℓ := C.ℓ
  h := C.h
  r := C.r
  nmA d hd := C.nmA (hA.e.symm d) ((hA.missing _).mpr (by simpa using hd))
  nmB d hd := C.nmB (hB.e.symm d) ((hB.missing _).mpr (by simpa using hd))
  shA := shape_map hA.e (e_faceSucc hA) (fun x => (hA.tail x).symm) C.shA
  shB := shape_map hB.e (e_faceSucc hB) (fun x => (hB.tail x).symm) C.shB
  oA := (hA.outer _).mp C.oA
  oB := (hB.outer _).mp C.oB
  acA := isAcyclic_of_diso hA C.acA
  acB := isAcyclic_of_diso hB C.acB
  plA := isPlanar_of_diso hA C.plA
  plB := isPlanar_of_diso hB C.plB
  srcA := by
    rw [← vtxEquiv_tail]; exact (isSrc_diso hA _).mpr C.srcA
  uSrcA := by
    rw [← vtxEquiv_tail]; exact uniq_src_diso hA C.srcA C.uSrcA
  snkA := by
    rw [← iterate_faceSucc_diso hA, ← vtxEquiv_tail]; exact (isSnk_diso hA _).mpr C.snkA
  uSnkA := by
    rw [← iterate_faceSucc_diso hA, ← vtxEquiv_tail]; exact uniq_snk_diso hA C.snkA C.uSnkA
  srcB := by
    rw [← vtxEquiv_tail]; exact (isSrc_diso hB _).mpr C.srcB
  uSrcB := by
    rw [← vtxEquiv_tail]; exact uniq_src_diso hB C.srcB C.uSrcB
  snkB := by
    rw [← iterate_faceSucc_diso hB, ← vtxEquiv_tail]; exact (isSnk_diso hB _).mpr C.snkB
  uSnkB := by
    rw [← iterate_faceSucc_diso hB, ← vtxEquiv_tail]; exact uniq_snk_diso hB C.snkB C.uSnkB

end Transport

namespace SeamCfg

variable {NA NB NA₂ NB₂ : ℕ} {A : DirectedMapWithMissing (Fin NA)}
  {B : DirectedMapWithMissing (Fin NB)} {A₂ : DirectedMapWithMissing (Fin NA₂)}
  {B₂ : DirectedMapWithMissing (Fin NB₂)} (C : SeamCfg A B) (hA : DIso A A₂) (hB : DIso B B₂)

theorem tr_aL (k : ℕ) : (C.transport hA hB).aL k = hA.e (C.aL k) :=
  (iterate_faceSucc_diso hA _ _).symm

theorem tr_aU (i : ℕ) : (C.transport hA hB).aU i = hA.e (C.aU i) :=
  (iterate_faceSucc_diso hA _ _).symm

theorem tr_bU (i : ℕ) : (C.transport hA hB).bU i = hB.e (C.bU i) :=
  (iterate_faceSucc_diso hB _ _).symm

theorem tr_bL (k : ℕ) : (C.transport hA hB).bL k = hB.e (C.bL k) :=
  (iterate_faceSucc_diso hB _ _).symm

theorem tr_gA (a : Fin NA) : (C.transport hA hB).gA (hA.e a) = hA.e (C.gA a) :=
  (hA.edgeInv a).symm

theorem tr_gB (b : Fin NB) : (C.transport hA hB).gB (hB.e b) = hB.e (C.gB b) :=
  (hB.edgeInv b).symm

theorem tr_hasA (a : Fin NA) : (C.transport hA hB).hasA (hA.e a) ↔ C.hasA a := by
  constructor
  · rintro ⟨k, hk, hk'⟩
    refine ⟨k, hk, hA.e.injective ?_⟩
    rw [← C.tr_aL hA hB]; exact hk'
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (C.tr_aL hA hB k).symm⟩

theorem tr_hasB (b : Fin NB) : (C.transport hA hB).hasB (hB.e b) ↔ C.hasB b := by
  constructor
  · rintro ⟨k, hk, hk'⟩
    refine ⟨k, hk, hB.e.injective ?_⟩
    rw [← C.tr_bU hA hB]; exact hk'
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (C.tr_bU hA hB k).symm⟩

theorem tr_kA (a : Fin NA) : (C.transport hA hB).kA (hA.e a) = C.kA a := by
  by_cases ha : C.hasA a
  · obtain ⟨k, hk, rfl⟩ := ha
    rw [← C.tr_aL hA hB]
    exact (C.transport hA hB).kA_aL hk |>.trans (C.kA_aL hk).symm
  · have ha' : ¬ (C.transport hA hB).hasA (hA.e a) := fun h => ha ((C.tr_hasA hA hB a).mp h)
    simp [kA, ha, ha']

theorem tr_kB (b : Fin NB) : (C.transport hA hB).kB (hB.e b) = C.kB b := by
  by_cases hb : C.hasB b
  · obtain ⟨k, hk, rfl⟩ := hb
    rw [← C.tr_bU hA hB]
    exact (C.transport hA hB).kB_bU hk |>.trans (C.kB_bU hk).symm
  · have hb' : ¬ (C.transport hA hB).hasB (hB.e b) := fun h => hb ((C.tr_hasB hA hB b).mp h)
    simp [kB, hb, hb']

theorem tr_canA (a : Fin NA) :
    (C.transport hA hB).canA (hA.e a) = Sum.map hA.e hB.e (C.canA a) := by
  by_cases ha : C.hasA a
  · have ha' := (C.tr_hasA hA hB a).mpr ha
    simp only [canA, ha, ha', ite_true, C.tr_kA hA hB, Sum.map_inr]
    congr 1
    rw [← C.tr_gB hA hB, ← C.tr_bU hA hB]
    rfl
  · have ha' : ¬ (C.transport hA hB).hasA (hA.e a) := fun h => ha ((C.tr_hasA hA hB a).mp h)
    simp [canA, ha, ha']

theorem tr_canB (b : Fin NB) :
    (C.transport hA hB).canB (hB.e b) = Sum.map hA.e hB.e (C.canB b) := by
  by_cases hb : C.hasB b
  · have hb' := (C.tr_hasB hA hB b).mpr hb
    simp only [canB, hb, hb', ite_true, C.tr_kB hA hB, Sum.map_inl]
    congr 1
    rw [← C.tr_gA hA hB, ← C.tr_aL hA hB]
    rfl
  · have hb' : ¬ (C.transport hA hB).hasB (hB.e b) := fun h => hb ((C.tr_hasB hA hB b).mp h)
    simp [canB, hb, hb']

theorem tr_canon (x : Fin NA ⊕ Fin NB) :
    (C.transport hA hB).canon (Sum.map hA.e hB.e x) = Sum.map hA.e hB.e (C.canon x) := by
  rcases x with a | b
  · exact C.tr_canA hA hB a
  · exact C.tr_canB hA hB b

theorem tr_alphaT (x : Fin NA ⊕ Fin NB) :
    (C.transport hA hB).alphaT (Sum.map hA.e hB.e x) =
      Sum.map hA.e hB.e (C.alphaT x) := by
  rcases x with a | b
  · unfold alphaT rawAlpha
    simp only [Sum.map_inl]
    rw [C.tr_gA hA hB]
    exact C.tr_canA hA hB _
  · unfold alphaT rawAlpha
    simp only [Sum.map_inr]
    rw [C.tr_gB hA hB]
    exact C.tr_canB hA hB _

theorem tr_phiT (x : Fin NA ⊕ Fin NB) :
    (C.transport hA hB).phiT (Sum.map hA.e hB.e x) = Sum.map hA.e hB.e (C.phiT x) := by
  have hfA : ∀ a, (C.transport hA hB).fA (hA.e a) = hA.e (C.fA a) := fun a =>
    (e_faceSucc hA a).symm
  have hfB : ∀ b, (C.transport hA hB).fB (hB.e b) = hB.e (C.fB b) := fun b =>
    (e_faceSucc hB b).symm
  have hraw : (C.transport hA hB).rawPhi (Sum.map hA.e hB.e x) =
      Sum.map hA.e hB.e (C.rawPhi x) := by
    rcases x with a | b
    · change (if hA.e a = (C.transport hA hB).aU (C.ℓ - 1) then
          Sum.inr ((C.transport hA hB).fB ((C.transport hA hB).bU (C.h - 1)))
        else Sum.inl ((C.transport hA hB).fA (hA.e a))) =
        Sum.map hA.e hB.e (if a = C.aU (C.ℓ - 1) then Sum.inr (C.fB (C.bU (C.h - 1)))
          else Sum.inl (C.fA a))
      rw [C.tr_aU hA hB (C.ℓ - 1)]
      by_cases h : a = C.aU (C.ℓ - 1)
      · simp only [h, ite_true, Sum.map_inr]
        rw [C.tr_bU hA hB, hfB]
      · have : hA.e a ≠ hA.e (C.aU (C.ℓ - 1)) := fun h' => h (hA.e.injective h')
        simp only [h, this, ite_false, Sum.map_inl]
        rw [hfA]
    · change (if hB.e b = (C.transport hA hB).bL (C.r - 1) then
          Sum.inl ((C.transport hA hB).fA ((C.transport hA hB).aL (C.h - 1)))
        else Sum.inr ((C.transport hA hB).fB (hB.e b))) =
        Sum.map hA.e hB.e (if b = C.bL (C.r - 1) then Sum.inl (C.fA (C.aL (C.h - 1)))
          else Sum.inr (C.fB b))
      rw [C.tr_bL hA hB (C.r - 1)]
      by_cases h : b = C.bL (C.r - 1)
      · simp only [h, ite_true, Sum.map_inl]
        rw [C.tr_aL hA hB, hfA]
      · have : hB.e b ≠ hB.e (C.bL (C.r - 1)) := fun h' => h (hB.e.injective h')
        simp only [h, this, ite_false, Sum.map_inr]
        rw [hfB]
  unfold phiT
  rw [hraw, C.tr_canon hA hB]

/-- The bijection of the glue darts induced by isomorphisms of the two pieces. -/
def trEquiv : C.Dart ≃ (C.transport hA hB).Dart :=
  Equiv.subtypeEquiv (Equiv.sumCongr hA.e hB.e) (fun x => by
    rw [Equiv.sumCongr_apply, C.tr_canon hA hB]
    exact (Sum.map_injective.mpr ⟨hA.e.injective, hB.e.injective⟩).eq_iff.symm)

theorem trEquiv_val (x : C.Dart) : (C.trEquiv hA hB x).1 = Sum.map hA.e hB.e x.1 := rfl

theorem trEquiv_alphaP (x : C.Dart) :
    C.trEquiv hA hB (C.alphaP x) = (C.transport hA hB).alphaP (C.trEquiv hA hB x) :=
  Subtype.ext (C.tr_alphaT hA hB x.1).symm

theorem trEquiv_phiP (x : C.Dart) :
    C.trEquiv hA hB (C.phiP x) = (C.transport hA hB).phiP (C.trEquiv hA hB x) :=
  Subtype.ext (C.tr_phiT hA hB x.1).symm

theorem trEquiv_rotP (x : C.Dart) :
    C.trEquiv hA hB (C.rotP x) = (C.transport hA hB).rotP (C.trEquiv hA hB x) := by
  change C.trEquiv hA hB (C.alphaP (C.phiP.symm x)) = _
  rw [C.trEquiv_alphaP]
  change (C.transport hA hB).alphaP (C.trEquiv hA hB (C.phiP.symm x)) = (C.transport hA hB).alphaP
    ((C.transport hA hB).phiP.symm (C.trEquiv hA hB x))
  congr 1
  rw [Equiv.eq_symm_apply, ← C.trEquiv_phiP, Equiv.apply_symm_apply]

theorem trEquiv_tail (x : C.Dart) :
    (C.transport hA hB).glueMap.tail (C.trEquiv hA hB x) ↔ C.glueMap.tail x := by
  obtain ⟨x, hx⟩ := x
  rcases x with a | b
  · exact (hA.tail a).symm
  · exact (hB.tail b).symm

theorem trEquiv_outerD : C.trEquiv hA hB C.outerD = (C.transport hA hB).outerD := rfl

theorem trEquiv_isOuter (x : C.Dart) :
    C.glueMap.IsOuter x ↔ (C.transport hA hB).glueMap.IsOuter (C.trEquiv hA hB x) := by
  have h1 := C.glueMap_faceSucc
  have h2 := (C.transport hA hB).glueMap_faceSucc
  change C.glueMap.toCombinatorialMap.faceSucc.SameCycle C.outerD x ↔
    (C.transport hA hB).glueMap.toCombinatorialMap.faceSucc.SameCycle
      (C.transport hA hB).outerD (C.trEquiv hA hB x)
  rw [h1, h2, ← C.trEquiv_outerD hA hB]
  exact sameCycle_iff_of_semiconj (C.trEquiv hA hB) C.phiP (C.transport hA hB).phiP
    (C.trEquiv_phiP hA hB) _ _

end SeamCfg

section DisoRelabel

variable {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] {N N' : ℕ}
  (e : D ≃ Fin N) (e' : D' ≃ Fin N') (M : DirectedMapWithMissing D) (M' : DirectedMapWithMissing D')
  (Φ : D ≃ D')

/-- An isomorphism of directed maps on arbitrary dart types induces an isomorphism of their
relabellings to `Fin`. -/
def disoRelabelG
    (hα : ∀ x, Φ (M.toCombinatorialMap.edgeInv x) = M'.toCombinatorialMap.edgeInv (Φ x))
    (hrot : ∀ x, Φ (M.toCombinatorialMap.rot x) = M'.toCombinatorialMap.rot (Φ x))
    (hmiss : ∀ x, M.missing x ↔ M'.missing (Φ x)) (htail : ∀ x, M.tail x ↔ M'.tail (Φ x))
    (hout : ∀ x, M.IsOuter x ↔ M'.IsOuter (Φ x)) :
    DIso (relabelG e M) (relabelG e' M') where
  e := e.symm.trans (Φ.trans e')
  edgeInv d := by
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_edgeInv, relabelG_edgeInv]
    simp only [Equiv.symm_apply_apply, hα]
  rot d := by
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_rot, relabelG_rot]
    simp only [Equiv.symm_apply_apply, hrot]
  missing d := by
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    simpa [relabelG] using hmiss x
  tail d := by
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    simpa [relabelG] using htail x
  outer d := by
    obtain ⟨x, rfl⟩ := e.surjective d
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [relabelG_isOuter, relabelG_isOuter]
    exact hout x

end DisoRelabel

/-- The vertices along a forward run `φ^[0] y, …, φ^[a] y` of an acyclic map are distinct. -/
theorem shape_vertices_inj {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hnm : ∀ d, ¬ M.missing d)
    (hac : M.IsAcyclic) {y : Fin N} {a c : ℕ}
    (hsh : Shape M.toCombinatorialMap.faceSucc M.tail y a c) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a)
    (h : M.toCombinatorialMap.rot.SameCycle (M.toCombinatorialMap.faceSucc^[i] y)
      (M.toCombinatorialMap.faceSucc^[j] y)) : i = j := by
  refine seq_inj hac (fun t => dartTailVertex M (M.toCombinatorialMap.faceSucc^[t] y)) a
    (fun t ht => ?_) hi hj (Quotient.sound h)
  refine ⟨M.toCombinatorialMap.faceSucc^[t] y, hnm _, shape_b_lt hsh ht, rfl, ?_⟩
  change dartTailVertex M (M.toCombinatorialMap.edgeInv _) =
    dartTailVertex M (M.toCombinatorialMap.faceSucc^[t + 1] y)
  rw [Function.iterate_succ_apply', FaceShape.vtx_phi]
  rfl

theorem shape_unique {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hnm : ∀ d, ¬ M.missing d)
    (hac : M.IsAcyclic) {y y' : Fin N} {a c a' c' : ℕ}
    (hsh : Shape M.toCombinatorialMap.faceSucc M.tail y a c)
    (hsh' : Shape M.toCombinatorialMap.faceSucc M.tail y' a' c')
    (hy : M.toCombinatorialMap.faceSucc.SameCycle y y')
    (hv : dartTailVertex M y = dartTailVertex M y') : y = y' ∧ a = a' ∧ c = c' := by
  obtain ⟨n, hn, rfl⟩ := shape_mem hsh hy
  have hnA : n < a := by
    by_contra hge
    have := shape_nb hsh (j := n - a) (by omega)
    rw [show a + (n - a) = n by omega] at this
    exact this (shape_b_lt hsh' (i := 0) hsh'.1)
  have hn0 : n = 0 := by
    exact shape_vertices_inj hnm hac hsh (i := n) (j := 0) hnA.le (Nat.zero_le _)
      (Quotient.exact hv.symm)
  subst hn0
  have hy0 : M.toCombinatorialMap.faceSucc^[0] y = y := rfl
  rw [hy0] at hsh'
  have haa : a = a' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact shape_nb hsh (j := 0) hsh.2.1 (shape_b_lt hsh' (i := a) hlt)
    · exact shape_nb hsh' (j := 0) hsh'.2.1 (shape_b_lt hsh (i := a') hlt)
  subst haa
  have hper := (shape_period hsh).symm.trans (shape_period hsh')
  exact ⟨rfl, rfl, by omega⟩

theorem SeamCfg.ext {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)}
    {B : DirectedMapWithMissing (Fin NB)} {C C' : SeamCfg A B} (h1 : C.yA = C'.yA)
    (h2 : C.yB = C'.yB) (h3 : C.ℓ = C'.ℓ) (h4 : C.h = C'.h) (h5 : C.r = C'.r) : C = C' := by
  cases C; cases C'
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem SeamCfg.eq_of_same {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)}
    {B : DirectedMapWithMissing (Fin NB)} (C C' : SeamCfg A B) : C = C' := by
  obtain ⟨h1, h3, h4⟩ := shape_unique C.nmA C.acA C.shA C'.shA
    (C.oA.symm.trans C'.oA) (C.uSrcA _ C'.srcA).symm
  obtain ⟨h2, h4', h5⟩ := shape_unique C.nmB C.acB C.shB C'.shB
    (C.oB.symm.trans C'.oB) (C.uSrcB _ C'.srcB).symm
  exact SeamCfg.ext h1 h2 h3 h4 h5

theorem SeamCfg.glueIso {NA NB NA₂ NB₂ : ℕ} {A : DirectedMapWithMissing (Fin NA)}
    {B : DirectedMapWithMissing (Fin NB)} {A₂ : DirectedMapWithMissing (Fin NA₂)}
    {B₂ : DirectedMapWithMissing (Fin NB₂)} (C : SeamCfg A B) (hA : DIso A A₂) (hB : DIso B B₂)
    {N N' : ℕ} (e : C.Dart ≃ Fin N) (C₂ : SeamCfg A₂ B₂) (e₂ : C₂.Dart ≃ Fin N') :
    Nonempty (DIso (relabelG e C.glueMap) (relabelG e₂ C₂.glueMap)) := by
  obtain rfl := SeamCfg.eq_of_same (C.transport hA hB) C₂
  exact ⟨disoRelabelG e e₂ C.glueMap (C.transport hA hB).glueMap (C.trEquiv hA hB)
    (C.trEquiv_alphaP hA hB) (C.trEquiv_rotP hA hB) (fun _ => Iff.rfl)
    (fun x => (C.trEquiv_tail hA hB x).symm) (C.trEquiv_isOuter hA hB)⟩

/-- The glue of representatives is well defined on isomorphism classes. -/
theorem glue_congr {nA nB ℓ h r : ℕ} {A A₂ : Rep nA ℓ h} {B B₂ : Rep nB h r}
    (hA : DIso A.1 A₂.1) (hB : DIso B.1 B₂.1) :
    Nonempty (DIso (glueRep A B).1 (glueRep A₂ B₂).1) :=
  (glueCfg A B).glueIso hA hB (glueEquiv A B) (glueCfg A₂ B₂) (glueEquiv A₂ B₂)

end CutGlue

end BipolarBusemann

end
