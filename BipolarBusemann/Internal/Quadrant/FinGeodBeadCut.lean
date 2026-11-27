module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadVtx
public import BipolarBusemann.Internal.Quadrant.BeadLinkChain

/-!
# The cut property for the dart paths of a bead (packet G3, part 5f)

For a map `M` that is `KIso` to a stage `m2` and a cut time `m1 + 1` (`A ∩ B`) with `m1 ≤ m2`, every
directed dart path of `M` from a vertex with id `< (stageN ζ m1).nv` either stays among such vertices
or passes the cut vertex `c = λ̂_{m1+1}^-`: it splits at a vertex with id `c`
(`dartPath_cut`).  This is the dart-path form of `path_visits_cut`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue BipolarBusemann.Internal.Quadrant

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- A forward present dart of a map `KIso` to a state is a present edge of the state. -/
theorem dart_edge {S : KState} (hs : KState.Good S) (K : KIso S M) {d : Fin N} (hd : M.tail d) :
    ∃ e, (K.e d).1 = 2 * e ∧ e < S.E.length ∧ (S.edge e).missing = false ∧
      vid hs K (dartTailVertex M d) = (S.edge e).tail ∧
      vid hs K (dartHeadVertex M d) = (S.edge e).head := by
  have h1 := (K.tail d).mp hd
  have hlt := (K.e d).2
  rw [KState.presentFwd_iff hlt] at h1
  obtain ⟨he, hm⟩ := h1
  obtain ⟨e, hed⟩ : ∃ e, e = (K.e d).1 / 2 := ⟨_, rfl⟩
  have hk : (K.e d).1 = 2 * e := by omega
  refine ⟨e, hk, by omega, by rw [hed]; exact hm, ?_, ?_⟩
  · rw [vid_tail, hk, KState.vt_fwd]
  · rw [vid_head, hk, KState.en_fwd]

/-- Every present edge of the state is the edge of a forward dart. -/
theorem dart_of_edge {S : KState} (K : KIso S M) {e : ℕ} (he : e < S.E.length)
    (hm : (S.edge e).missing = false) : ∃ d, M.tail d ∧ (K.e d).1 = 2 * e := by
  have hv : (K.e (K.e.symm (⟨2 * e, by omega⟩ : S.Dart))).1 = 2 * e :=
    congrArg (fun z : S.Dart => z.1) (K.e.apply_symm_apply (⟨2 * e, by omega⟩ : S.Dart))
  refine ⟨K.e.symm (⟨2 * e, by omega⟩ : S.Dart), ?_, hv⟩
  rw [K.tail, hv]
  exact (KState.presentFwd_iff (by omega)).mpr ⟨by omega, by simpa using hm⟩

theorem step_iff_edge {S : KState} (hs : KState.Good S) (K : KIso S M) (u v : MapVertex M) :
    M.directedStep u v ↔ ∃ e, e < S.E.length ∧ (S.edge e).missing = false ∧
      vid hs K u = (S.edge e).tail ∧ vid hs K v = (S.edge e).head := by
  constructor
  · rintro ⟨d, hm, ht, rfl, rfl⟩
    obtain ⟨e, -, he, hmiss, h1, h2⟩ := dart_edge hs K ht
    exact ⟨e, he, hmiss, h1, h2⟩
  · rintro ⟨e, he, hm, h1, h2⟩
    obtain ⟨d, hd, hde⟩ := dart_of_edge K he hm
    obtain ⟨e', hde', he', hm', h1', h2'⟩ := dart_edge hs K hd
    have hee : e' = e := by omega
    rw [hee] at h1' h2'
    refine ⟨d, ?_, hd, vid_inj hs K ?_, vid_inj hs K ?_⟩
    · intro hmiss
      have h3 := (K.missing d).mp hmiss
      rw [KState.missing_iff (K.e d).2, hde] at h3
      have : 2 * e / 2 = e := by omega
      rw [this] at h3
      rw [hm] at h3
      exact absurd h3 (by simp)
    · show vid hs K (dartTailVertex M d) = vid hs K u
      rw [h1', h1]
    · show vid hs K (dartHeadVertex M d) = vid hs K v
      rw [h2', h2]

section Bead

variable {ζ : ℕ → Step} {m : ℕ}

theorem vid_lt (K : KIso (stageN ζ m) M) (v : MapVertex M) :
    vid (KState.good_stageN ζ m) K v < (stageN ζ m).nv := by
  induction v using Quotient.inductionOn with
  | _ d =>
    show (stageN ζ m).vt (K.e d).1 < _
    have hd := (K.e d).2
    have hw := (inv_stageN ζ m).wf
    have he : (K.e d).1 / 2 < (stageN ζ m).E.length := by omega
    have h := hw.edge_lt he
    unfold KState.vt
    split_ifs
    · exact h.1
    · exact h.2

theorem isSourceV_iff_vid (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (K : KIso (stageN ζ m) M) (v : MapVertex M) :
    IsSourceV M v ↔ vid (KState.good_stageN ζ m) K v = 0 := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hs := KState.good_stageN ζ m
  constructor
  · intro hsrc
    by_contra h0
    obtain ⟨e, he, hh⟩ := hin _ (vid_lt K v) h0
    obtain ⟨d, hd, hde⟩ := dart_of_edge K he (hpres e he).1
    obtain ⟨e', hk, he', hm', h1, h2⟩ := dart_edge hs K hd
    have hee : e' = e := by omega
    rw [hee] at h1 h2
    apply hsrc
    refine ⟨dartTailVertex M d, (step_iff_edge hs K _ _).mpr ⟨e, he, (hpres e he).1, h1, ?_⟩⟩
    rw [hh]
  · intro h0 ⟨u, hu⟩
    obtain ⟨e, he, hm, -, h2⟩ := (step_iff_edge hs K _ _).mp hu
    rw [h0] at h2
    exact hhead0 e he h2.symm

theorem isSinkV_iff_vid (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (K : KIso (stageN ζ m) M) (v : MapVertex M) :
    IsSinkV M v ↔ vid (KState.good_stageN ζ m) K v = endId ζ (m + 1) false := by
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  have hs := KState.good_stageN ζ m
  constructor
  · intro hsnk
    by_contra h0
    obtain ⟨e, he, hh⟩ := hout _ (vid_lt K v) h0
    obtain ⟨d, hd, hde⟩ := dart_of_edge K he (hpres e he).1
    obtain ⟨e', hk, he', hm', h1, h2⟩ := dart_edge hs K hd
    have hee : e' = e := by omega
    rw [hee] at h1 h2
    apply hsnk
    refine ⟨dartHeadVertex M d, (step_iff_edge hs K _ _).mpr ⟨e, he, (hpres e he).1, ?_, h2⟩⟩
    rw [hh]
  · intro h0 ⟨u, hu⟩
    obtain ⟨e, he, hm, h1, -⟩ := (step_iff_edge hs K _ _).mp hu
    rw [h0] at h1
    exact htailc e he h1.symm

end Bead

end FinGeod

end BipolarBusemann

end
