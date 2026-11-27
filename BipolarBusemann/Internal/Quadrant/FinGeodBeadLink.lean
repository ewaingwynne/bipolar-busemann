module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadCut
public import BipolarBusemann.Internal.Quadrant.StructureCutProp
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach
public import BipolarBusemann.Internal.Quadrant.BeadAssemble

/-!
# The bead chain satisfies the `RestrictLink` hypotheses (packet G3, S36.7)

Part 1 of the link: the dart-path form of the cut property (`dartPath_cut`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue BipolarBusemann.Internal.Quadrant

variable {ζ : ℕ → Step} {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- **Dart-path cut property.**  A dart path of a map `KIso` to the stage `m2` that starts at a
vertex of the bead `B_{m1}` and ends outside it passes the cut vertex `c'`. -/
theorem dartPath_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m1 m2 : ℕ} (hA1 : ζ ∈ quadA (m1 + 1))
    (hB1 : ζ ∈ quadB (m1 + 1)) (hA2 : ζ ∈ quadA (m2 + 1)) (K : KIso (stageN ζ m2) M)
    (c' : MapVertex M)
    (hc' : vid (KState.good_stageN ζ m2) K c' = endId ζ (m1 + 1) false) :
    ∀ (g : List (Fin N)) (u v : MapVertex M), IsDartPathFromTo M u v g →
      vid (KState.good_stageN ζ m2) K u < (stageN ζ m1).nv →
      vid (KState.good_stageN ζ m2) K v < (stageN ζ m1).nv ∨
        ∃ A B, g = A ++ B ∧ IsDartPathFromTo M u c' A ∧ IsDartPathFromTo M c' v B := by
  obtain ⟨hz1, hUR1, -⟩ := lemma_3_8_second hL hA1
  obtain ⟨-, -, -, -, hpres2, -⟩ := lemma_3_8_second hL hA2
  have hs2 := KState.good_stageN ζ m2
  intro g
  induction g with
  | nil =>
    intro u v hP hu
    left
    have : u = v := hP.2.2.2 rfl
    subst this
    exact hu
  | cons d g' ih =>
    intro u v hP hu
    have hP' : IsDartPathFromTo M u v ([d] ++ g') := by simpa using hP
    obtain ⟨w, h1, h2⟩ := (isDartPathFromTo_append_iff u v [d] g').mp hP'
    have hdt : M.tail d := (h1.1.1 d (by simp)).2
    have htu : dartTailVertex M d = u := h1.2.1 d (by simp)
    have hhw : dartHeadVertex M d = w := h1.2.2.1 d (by simp)
    obtain ⟨e, -, he, hm, hv1, hv2⟩ := dart_edge hs2 K hdt
    rw [htu] at hv1
    rw [hhw] at hv2
    by_cases hw : vid hs2 K w < (stageN ζ m1).nv
    · rcases ih w v h2 hw with h | ⟨A', B', hg', hA', hB'⟩
      · exact Or.inl h
      · right
        refine ⟨d :: A', B', by simp [hg'], ?_, hB'⟩
        have : IsDartPathFromTo M u c' ([d] ++ A') :=
          (isDartPathFromTo_append_iff u c' [d] A').mpr ⟨w, h1, hA'⟩
        simpa using this
    · right
      have hsplit := edge_split hL hUR1 hz1 hB1 (e := e) (u := vid hs2 K u) (w := vid hs2 K w)
        (hpres2 e he).2 (by rw [edgeEnd_tail_eq ζ he, ← hv1]) (by rw [edgeEnd_head_eq ζ he, ← hv2])
        hu (not_lt.mp hw)
      have huc : u = c' := vid_inj hs2 K (hsplit.trans hc'.symm)
      subst huc
      exact ⟨[], d :: g', rfl, ⟨⟨by simp, by simp⟩, by simp, by simp, fun _ => rfl⟩, hP⟩

/-- A dart path of a map `KIso` to the stage `m2` gives a path in the quadrant map. -/
theorem reachable_of_dartPath (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m2 : ℕ} (hA2 : ζ ∈ quadA (m2 + 1))
    (K : KIso (stageN ζ m2) M) :
    ∀ (g : List (Fin N)) (u v : MapVertex M), IsDartPathFromTo M u v g →
      Quiver.Reachable (hpOf ζ (vid (KState.good_stageN ζ m2) K u))
        (hpOf ζ (vid (KState.good_stageN ζ m2) K v)) := by
  obtain ⟨-, -, -, -, hpres2, -⟩ := lemma_3_8_second hL hA2
  have hs2 := KState.good_stageN ζ m2
  intro g
  induction g with
  | nil =>
    intro u v hP
    have : u = v := hP.2.2.2 rfl
    subst this
    exact Quiver.Reachable.refl _
  | cons d g' ih =>
    intro u v hP
    have hP' : IsDartPathFromTo M u v ([d] ++ g') := by simpa using hP
    obtain ⟨w, h1, h2⟩ := (isDartPathFromTo_append_iff u v [d] g').mp hP'
    have hdt : M.tail d := (h1.1.1 d (by simp)).2
    have htu : dartTailVertex M d = u := h1.2.1 d (by simp)
    have hhw : dartHeadVertex M d = w := h1.2.2.1 d (by simp)
    obtain ⟨e, -, he, hm, hv1, hv2⟩ := dart_edge hs2 K hdt
    rw [htu] at hv1
    rw [hhw] at hv2
    obtain ⟨p⟩ := ih w v h2
    have arr : hpOf ζ (vid hs2 K u) ⟶ hpOf ζ (vid hs2 K w) := by
      rw [hv1, hv2]
      exact ⟨e, (hpres2 e he).2, edgeEnd_tail_eq ζ he, edgeEnd_head_eq ζ he⟩
    exact ⟨arr.toPath.comp p⟩

/-- The dart paths from a vertex of the bead `B_{m1}` to the cut vertex use only edges of `B_{m1}`. -/
theorem dartPath_closed (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m1 m2 : ℕ} (hlt : m1 < m2)
    (hA1 : ζ ∈ quadA (m1 + 1)) (hB1 : ζ ∈ quadB (m1 + 1)) (hA2 : ζ ∈ quadA (m2 + 1))
    (K : KIso (stageN ζ m2) M) (c' : MapVertex M)
    (hc' : vid (KState.good_stageN ζ m2) K c' = endId ζ (m1 + 1) false) {u : MapVertex M}
    (hu : vid (KState.good_stageN ζ m2) K u < (stageN ζ m1).nv) {g : List (Fin N)}
    (hP : IsDartPathFromTo M u c' g) : ∀ d ∈ g, (K.e d).1 / 2 < m1 + 1 := by
  obtain ⟨hz1, hUR1, -⟩ := lemma_3_8_second hL hA1
  obtain ⟨-, -, -, -, hpres2, -⟩ := lemma_3_8_second hL hA2
  have hs2 := KState.good_stageN ζ m2
  have hEm : (stageN ζ m1).E.length = m1 + 1 := E_length_at_cut hL hA1
  intro d hd
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hd
  obtain ⟨v, hA, hB⟩ := (isDartPathFromTo_append_iff u c' A (d :: B)).mp hP
  have hB' : IsDartPathFromTo M v c' ([d] ++ B) := by simpa using hB
  obtain ⟨w, hd1, hd2⟩ := (isDartPathFromTo_append_iff v c' [d] B).mp hB'
  have hdt : M.tail d := (hB.1.1 d (by simp)).2
  have htd : dartTailVertex M d = v := hB.2.1 d (by simp)
  have hhw : dartHeadVertex M d = w := hd1.2.2.1 d (by simp)
  obtain ⟨e, hk, he, hm, hv1, hv2⟩ := dart_edge hs2 K hdt
  rw [htd] at hv1
  rw [hhw] at hv2
  have hbu := (bead_vertex_iff hL hA1 hB1 (vid hs2 K u)).mp hu
  have hAw : IsDartPathFromTo M u w (A ++ [d]) :=
    (isDartPathFromTo_append_iff u w A [d]).mpr ⟨v, hA, hd1⟩
  obtain ⟨rA⟩ := reachable_of_dartPath hL hA2 K A u v hA
  obtain ⟨rB⟩ := reachable_of_dartPath hL hA2 K B w c' hd2
  obtain ⟨rBd⟩ := reachable_of_dartPath hL hA2 K (d :: B) v c' hB
  obtain ⟨rAw⟩ := reachable_of_dartPath hL hA2 K (A ++ [d]) u w hAw
  obtain ⟨r0u⟩ := hbu.1
  rw [hc'] at rB rBd
  have hvlt : vid hs2 K v < (stageN ζ m1).nv :=
    (bead_vertex_iff hL hA1 hB1 _).mpr ⟨⟨r0u.comp rA⟩, ⟨rBd⟩⟩
  have hwlt : vid hs2 K w < (stageN ζ m1).nv :=
    (bead_vertex_iff hL hA1 hB1 _).mpr ⟨⟨r0u.comp rAw⟩, ⟨rB⟩⟩
  by_contra hge
  have hge' : (stageN ζ m1).E.length ≤ e := by omega
  have hek : e < (stageN ζ m2).E.length := he
  have hinv := cutInv_all hL hUR1 hz1 hB1 (k := m2) (by omega)
  have hcut := hinv.e1 e hge' hek
  have hc1 : (stageN ζ m1).nv > vid hs2 K v := hvlt
  have htail : vid hs2 K v = endId ζ (m1 + 1) false := by
    rcases hcut with h | h
    · rw [hv1, h]; exact (endId_succ_east_nil hUR1 hz1).symm
    · omega
  -- the edge `e` goes from the cut vertex back into the bead: a cycle
  have ht : edgeEnd ζ e false = some (endId ζ (m1 + 1) false) := by
    rw [edgeEnd_tail_eq ζ he, ← hv1, htail]
  have hh : edgeEnd ζ e true = some (vid hs2 K w) := by
    rw [edgeEnd_head_eq ζ he, ← hv2]
  have arr : hpOf ζ (endId ζ (m1 + 1) false) ⟶ hpOf ζ (vid hs2 K w) :=
    ⟨e, (hpres2 e he).2, ht, hh⟩
  have hcl := path_length_zero_of_closed (arr.toPath.comp rB)
  rw [Quiver.Path.length_comp] at hcl
  simp at hcl

theorem fw_tail_ne {s : KState} {b : ℕ} :
    ∀ (l : List ℕ) (a : ℕ), (∀ e ∈ l, (s.edge e).head ≠ 0) → s.FW a l b → a ≠ 0 →
      ∀ e ∈ l, (s.edge e).tail ≠ 0 := by
  intro l
  induction l with
  | nil => intro a _ _ _ e he; simp at he
  | cons e1 l ih =>
    intro a hh h ha e he
    rw [KState.FW_cons_iff] at h
    rcases List.mem_cons.mp he with rfl | he'
    · rw [h.1]; exact ha
    · exact ih _ (fun x hx => hh x (List.mem_cons_of_mem _ hx)) h.2 (hh e1 (by simp)) e he'

theorem fw_first {s : KState} {b : ℕ} {l : List ℕ} (hh : ∀ e ∈ l, (s.edge e).head ≠ 0)
    (h : s.FW 0 l b) {e : ℕ} (he : e ∈ l) (ht : (s.edge e).tail = 0) : l[0]? = some e := by
  cases l with
  | nil => simp at he
  | cons e0 l' =>
    rw [KState.FW_cons_iff] at h
    rcases List.mem_cons.mp he with rfl | he'
    · rfl
    · exact absurd ht (fw_tail_ne l' _ (fun x hx => hh x (List.mem_cons_of_mem _ hx)) h.2
        (hh e0 (by simp)) e he')

/-- A forward dart at the source whose reverse is external is the first lower-right edge. -/
theorem outer_source_dart (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
    (K : KIso (stageN ζ m) M) {x : Fin N} (hx : M.tail x)
    (hv : vid (KState.good_stageN ζ m) K (dartTailVertex M x) = 0)
    (ho : M.IsOuter (M.edgeInv x)) :
    ∃ e, (stageN ζ m).LR[0]? = some e ∧ (K.e x).1 = 2 * e := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hs := KState.good_stageN ζ m
  obtain ⟨hULc, hLRc⟩ := stage_boundary_chains hL hA
  obtain ⟨e', hk, he', hm', h1, h2⟩ := dart_edge hs K hx
  have hodd : (K.e (M.edgeInv x)).1 = 2 * e' + 1 := by
    rw [K.edgeInv, hk]
    have := KState.xor1_even e'
    simpa using this
  have hmem := (Thm25.kisoEh_outer K hs (M.edgeInv x)).mp ho
  have hmem' : 2 * e' + 1 ∈ (stageN ζ m).outerCycle := by
    have : (Thm25.kisoEh K (M.edgeInv x)).1 = 2 * e' + 1 := hodd
    rwa [this] at hmem
  have heLR : e' ∈ (stageN ζ m).LR := by
    simp only [KState.outerCycle, hUR, hLL, List.map_nil, List.append_nil, List.mem_append,
      List.mem_map, List.mem_reverse] at hmem'
    rcases hmem' with (⟨a, -, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, -⟩
    · omega
    · have : a = e' := by omega
      rwa [← this]
    · simp at ha
  have hhd : ∀ e ∈ (stageN ζ m).LR, ((stageN ζ m).edge e).head ≠ 0 := fun e he =>
    hhead0 e ((inv_stageN ζ m).wf.lt e (by simp [he]))
  have hv' : ((stageN ζ m).edge e').tail = 0 := by rw [← h1]; exact hv
  have hfirst := fw_first hhd hLRc heLR hv'
  exact ⟨e', hfirst, hk⟩

theorem vid_vmap {ι : Fin N' ↪ Fin N} {M' : DirectedMapWithMissing (Fin N')}
    (hR : IsRestriction M M' ι) {S : KState} {S' : KState} (hs : KState.Good S)
    (hs' : KState.Good S') (K : KIso S M) (K' : KIso S' M')
    (hid : ∀ x, (K.e (ι x)).1 = (K'.e x).1) (hvt : ∀ x, S.vt (K'.e x).1 = S'.vt (K'.e x).1)
    (v : MapVertex M') :
    vid hs K (vmap hR v) = vid hs' K' v := by
  induction v using Quotient.inductionOn with
  | _ d =>
    show S.vt (K.e (ι d)).1 = S'.vt (K'.e d).1
    rw [hid, hvt]

/-- The cut vertex of a later cut time is outside the earlier bead. -/
theorem cut_ge (hg : BeadGood ζ) {m1 m2 : ℕ} (h12 : m1 + 1 ≤ m2) (hA1 : ζ ∈ quadA (m1 + 1))
    (hB1 : ζ ∈ quadB (m1 + 1)) (hA2 : ζ ∈ quadA (m2 + 1)) (hB2 : ζ ∈ quadB (m2 + 1)) :
    (stageN ζ m1).nv ≤ endId ζ (m2 + 1) false := by
  obtain ⟨-, hne, hlt2, -⟩ := earlier_cut_on_chains hg hA2 hB2 (j := m1 + 1) (by omega) h12 hA1 hB1
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨-, ⟨q⟩⟩ := (bead_vertex_iff hg.1 hA1 hB1 _).mp hlt
  obtain ⟨-, ⟨r⟩⟩ := (bead_vertex_iff hg.1 hA2 hB2 _).mp hlt2
  have hcl := path_length_zero_of_closed (q.comp r)
  rw [Quiver.Path.length_comp] at hcl
  have hq : q.length = 0 := by omega
  exact hne (Quiver.Path.eq_of_length_zero q hq).symm

section Assembly

variable {N1 N2 : ℕ} {M1 : DirectedMapWithMissing (Fin N1)} {M2 : DirectedMapWithMissing (Fin N2)}

/-- **S36.7, planar part for the bead chain.**  For cut times `m1 + 1 ≤ m2` (`A ∩ B`), the bead
`B_{m1}` (a map `KIso` to the stage `m1`) is a restriction of `B_{m2}` (`KIso` to the stage `m2`),
and the restriction satisfies the hypotheses of `RestrictLink`.  Hence
`barrierLeftmost_consistency` / `barrierRightmost_consistency` apply to the bead chain. -/
theorem beadRestrictLink (hg : BeadGood ζ) {m1 m2 : ℕ} (h12 : m1 + 1 ≤ m2)
    (hA1 : ζ ∈ quadA (m1 + 1)) (hB1 : ζ ∈ quadB (m1 + 1)) (hA2 : ζ ∈ quadA (m2 + 1))
    (hB2 : ζ ∈ quadB (m2 + 1)) (K1 : KIso (stageN ζ m1) M1) (K2 : KIso (stageN ζ m2) M2)
    (hb1 : IsBipolar M1) (hb2 : IsBipolar M2) :
    ∃ (ι : Fin N1 ↪ Fin N2) (hR : IsRestriction M2 M1 ι), RestrictLink hR ∧
      ∀ x, (K2.e (ι x)).1 = (K1.e x).1 := by
  have hL := hg.1
  have hs1 := KState.good_stageN ζ m1
  have hs2 := KState.good_stageN ζ m2
  have hk : m1 ≤ m2 := by omega
  have hEm : (stageN ζ m1).E.length = m1 + 1 := E_length_at_cut hL hA1
  let K' := ksubOfKiso hL hA1 K1 hk (o := (K1.e M1.outer).1) rfl
  have hR : IsRestriction M2 M1 (ksubEmb K2 K') := isRestriction_of_ksub hs2 K2 K'
  have hid : ∀ x, (K2.e (ksubEmb K2 K' x)).1 = (K1.e x).1 := fun x => ksubEmb_val K2 K' x
  have hvt : ∀ x, (stageN ζ m2).vt (K1.e x).1 = (stageN ζ m1).vt (K1.e x).1 := by
    intro x
    have hd := (K1.e x).2
    have he : (K1.e x).1 / 2 < (stageN ζ m1).E.length := by omega
    obtain ⟨-, h2, h3, -⟩ := stageN_edge_old ζ hk he
    unfold KState.vt
    split_ifs
    · exact h2
    · exact h3
  have hvid := vid_vmap hR hs2 hs1 K2 K1 hid hvt
  refine ⟨ksubEmb K2 K', hR, ⟨hb2, hb1, ?_, ?_, ?_, ?_⟩, hid⟩
  · intro s' hs'
    rw [isSourceV_iff_vid hL hA2 K2, hvid]
    exact (isSourceV_iff_vid hL hA1 K1 s').mp hs'
  · intro t' ht' x' t g ht hpath
    have h1 := (isSinkV_iff_vid hL hA1 K1 t').mp ht'
    have hc' : vid hs2 K2 (vmap hR t') = endId ζ (m1 + 1) false := by rw [hvid, h1]
    have hu : vid hs2 K2 (vmap hR x') < (stageN ζ m1).nv := by rw [hvid]; exact vid_lt K1 x'
    rcases dartPath_cut hL hA1 hB1 hA2 K2 (vmap hR t') hc' g _ _ hpath hu with h | ⟨A, B, rfl, hA, hB⟩
    · exfalso
      have := (isSinkV_iff_vid hL hA2 K2 t).mp ht
      have hge := cut_ge hg h12 hA1 hB1 hA2 hB2
      omega
    · exact ⟨A, B, rfl, hA, hB⟩
  · intro t' ht' x' g hpath d hd
    have h1 := (isSinkV_iff_vid hL hA1 K1 t').mp ht'
    have hc' : vid hs2 K2 (vmap hR t') = endId ζ (m1 + 1) false := by rw [hvid, h1]
    have hu : vid hs2 K2 (vmap hR x') < (stageN ζ m1).nv := by rw [hvid]; exact vid_lt K1 x'
    have hlt := dartPath_closed hL (by omega) hA1 hB1 hA2 K2 (vmap hR t') hc' hu hpath d hd
    have hb : (K2.e d).1 < 2 * (stageN ζ m1).E.length := by omega
    refine ⟨K1.e.symm (⟨(K2.e d).1, hb⟩ : (stageN ζ m1).Dart), ?_⟩
    apply K2.e.injective
    apply Subtype.ext
    rw [hid]
    exact congrArg (fun z : (stageN ζ m1).Dart => z.1)
      (K1.e.apply_symm_apply (⟨(K2.e d).1, hb⟩ : (stageN ζ m1).Dart))
  · intro s' a₀' hs' hsr
    obtain ⟨t₀, ht₀, -⟩ := hb2.exists_sink
    obtain ⟨a₀2, ha2⟩ := exists_srcRef hb2 (show IsSourceV M2 (vmap hR s') from
      (isSourceV_iff_vid hL hA2 K2 _).mpr (by rw [hvid]; exact (isSourceV_iff_vid hL hA1 K1 s').mp hs'))
      ht₀
    have hs2' : IsSourceV M2 (vmap hR s') :=
      (isSourceV_iff_vid hL hA2 K2 _).mpr (by rw [hvid]; exact (isSourceV_iff_vid hL hA1 K1 s').mp hs')
    -- both darts are the first lower-right edge
    have houter : ∀ {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} {s0 : MapVertex M'} {a : Fin N'},
        SrcRef M' s0 a → M'.IsOuter (M'.edgeInv a) := by
      intro N' M' s0 a h
      have := h.2.2.1
      rw [CutSetup.rotinv_apply] at this
      exact (outer_faceSucc_iff _).mp this
    have ht1 : M1.tail a₀' :=
      FaceShape.source_all_tail hb1.noMissing (x := a₀') (by rw [hsr.1]; exact hs')
        (Equiv.Perm.SameCycle.refl _ _)
    have ht2 : M2.tail a₀2 :=
      FaceShape.source_all_tail hb2.noMissing (x := a₀2) (by rw [ha2.1]; exact hs2')
        (Equiv.Perm.SameCycle.refl _ _)
    obtain ⟨e1, he1, hv1⟩ := outer_source_dart hL hA1 K1 ht1
      (by rw [hsr.1]; exact (isSourceV_iff_vid hL hA1 K1 s').mp hs') (houter hsr)
    obtain ⟨e2, he2, hv2⟩ := outer_source_dart hL hA2 K2 ht2
      (by rw [ha2.1]; exact (isSourceV_iff_vid hL hA2 K2 _).mp hs2') (houter ha2)
    obtain ⟨t, ht⟩ := lemma_2_7_mono_LR ζ hk
    have he12 : e1 = e2 := by
      have hlen : 0 < (stageN ζ m1).LR.length := by
        by_contra h0
        have : (stageN ζ m1).LR = [] := List.length_eq_zero_iff.mp (by omega)
        rw [this] at he1; simp at he1
      rw [← ht, List.getElem?_append_left hlen] at he2
      rw [he1] at he2
      exact Option.some.inj he2
    have hι : ksubEmb K2 K' a₀' = a₀2 := by
      apply K2.e.injective
      apply Subtype.ext
      rw [hid, hv1, hv2, he12]
    rw [hι]
    exact ha2

end Assembly

end FinGeod

end BipolarBusemann

end
