module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PartsRestrict
public import BipolarBusemann.Internal.CutGlue.LeftmostExists
public import BipolarBusemann.Internal.CutGlue.PartsIso
public import BipolarBusemann.Internal.CutGlue.IsoGeodesic

/-!
# The classes `ML` and `MR`, and the cut pieces of the leftmost geodesic (packet CG6, part 8)

* `IsMLRep X M`: the right boundary of `M` (the reversed darts of `lrDarts`) is its unique XDP
  geodesic.  `IsMRRep X M`: the left boundary (`ulDarts`) is an XDP geodesic.
* `cutLeft_isML`, `cutRight_isMR`: for the leftmost geodesic `P` of a bipolar `M`, the left piece
  (restriction to `SideDarts M P true`) satisfies `IsMLRep` and the right piece `IsMRRep`.
* `isMLRep_of_diso`, `isMRRep_of_diso`: invariance under `DIso`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

/-- The right boundary of `M` is its unique XDP geodesic (the class `ML`). -/
def IsMLRep (X : XDPKind) (M : DirectedMapWithMissing (Fin N)) : Prop :=
  ∃ P, IsXDPGeodesic M X P ∧ (∀ Q, IsXDPGeodesic M X Q → Q = P) ∧
    ∀ d, d ∈ M.lrDarts ↔ M.edgeInv d ∈ P

/-- The left boundary of `M` is an XDP geodesic (the class `MR`). -/
def IsMRRep (X : XDPKind) (M : DirectedMapWithMissing (Fin N)) : Prop :=
  ∃ P, IsXDPGeodesic M X P ∧ ∀ d, d ∈ M.ulDarts ↔ d ∈ P

theorem isMLRep_of_diso (h : DIso M M') {X : XDPKind} (hM : IsMLRep X M) : IsMLRep X M' := by
  obtain ⟨P, hP, hu, hb⟩ := hM
  refine ⟨P.map h.e, (isXDPGeodesic_iff h X P).mpr hP, fun Q' hQ' => ?_, fun d' => ?_⟩
  · obtain ⟨Q, rfl⟩ := exists_map_eq h Q'
    rw [hu Q ((isXDPGeodesic_iff h X Q).mp hQ')]
  · obtain ⟨d, rfl⟩ := h.e.surjective d'
    rw [← h.edgeInv, List.mem_map_of_injective h.e.injective, ← hb d]
    unfold DirectedMapWithMissing.lrDarts
    simp only [Set.mem_setOf_eq, h.missing, h.tail, h.outer]

theorem isMRRep_of_diso (h : DIso M M') {X : XDPKind} (hM : IsMRRep X M) : IsMRRep X M' := by
  obtain ⟨P, hP, hb⟩ := hM
  refine ⟨P.map h.e, (isXDPGeodesic_iff h X P).mpr hP, fun d' => ?_⟩
  obtain ⟨d, rfl⟩ := h.e.surjective d'
  rw [List.mem_map_of_injective h.e.injective, ← hb d]
  unfold DirectedMapWithMissing.ulDarts
  simp only [Set.mem_setOf_eq, h.missing, h.tail, h.outer]

/-- A simple path inside another one with the same start and length is equal to it. -/
theorem eq_of_sub : ∀ (Q P : List (Fin N)), Q.Nodup → (∀ q ∈ Q, q ∈ P) →
    Q.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d') →
    P.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d') →
    (∀ q ∈ Q.head?, ∀ p ∈ P.head?, dartTailVertex M q = dartTailVertex M p) →
    Q.length = P.length →
    (∀ a ∈ P, ∀ b ∈ P, dartTailVertex M a = dartTailVertex M b → a = b) → Q = P
  | [], P, _, _, _, _, _, hl, _ => by
    cases P with
    | nil => rfl
    | cons p P' => simp at hl
  | q :: Q', P, hnd, hsub, hcQ, hcP, hh, hl, hinj => by
    cases P with
    | nil => simp at hl
    | cons p P' =>
      have hqp : q = p := hinj q (hsub q (by simp)) p (by simp) (hh q (by simp) p (by simp))
      subst hqp
      have hq' : q ∉ Q' := (List.nodup_cons.mp hnd).1
      have hsub' : ∀ x ∈ Q', x ∈ P' := fun x hx => by
        rcases List.mem_cons.mp (hsub x (by simp [hx])) with rfl | h'
        · exact absurd hx hq'
        · exact h'
      congr 1
      refine eq_of_sub Q' P' (List.nodup_cons.mp hnd).2 hsub' hcQ.tail hcP.tail ?_
        (by simpa using hl) (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))
      intro x hx y hy
      cases Q' with
      | nil => simp at hx
      | cons q2 Q'' =>
        cases P' with
        | nil => simp at hy
        | cons p2 P'' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
          subst hx hy
          rw [List.isChain_cons_cons] at hcQ hcP
          rw [← (head_eq_tail_iff M q q2).mp hcQ.1, ← (head_eq_tail_iff M q p2).mp hcP.1]

section Cut

variable [Nonempty (Fin N')] {ι : Fin N' ↪ Fin N} {P : List (Fin N)} {X : XDPKind}

/-- The preimage list of a list of darts of the range. -/
def pre (ι : Fin N' ↪ Fin N) (P : List (Fin N)) : List (Fin N') := P.map (Function.invFun ι)

theorem map_pre (hrange : ∀ p ∈ P, p ∈ Set.range ι) : (pre ι P).map ι = P := by
  unfold pre
  rw [List.map_map]
  conv_rhs => rw [← List.map_id P]
  refine List.map_congr_left fun p hp => ?_
  exact Function.invFun_eq (hrange p hp)

theorem mem_pre (hrange : ∀ p ∈ P, p ∈ Set.range ι) (x : Fin N') : x ∈ pre ι P ↔ ι x ∈ P := by
  unfold pre
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Function.invFun_eq (hrange p hp)]; exact hp
  · intro hx
    exact ⟨ι x, hx, Function.leftInverse_invFun ι.injective x⟩

variable {side : Fin N → Bool} {s t : MapVertex M}

theorem restrict_geodesic (h : CutSetup M P side s t) {c : Bool} (hR : IsRestriction M M' ι)
    (hr : Set.range ι = SideDarts M P c) (hX : IsXDPGeodesic M X P) :
    IsXDPGeodesic M' X (pre ι P) := by
  have hrange : ∀ p ∈ P, p ∈ Set.range ι := fun p hp => hr ▸ (h.seam_mem c hp).1
  obtain ⟨s', hs'⟩ := h.exists_vmap_source hR hr
  obtain ⟨t', ht'⟩ := h.exists_vmap_sink hR hr
  have hpath : IsDartPathFromTo M' s' t' (pre ι P) := by
    rw [isDartPathFromTo_map_iff hR, map_pre hrange, hs', ht']; exact h.path
  have hd := (isXDPGeodesic_iff_dart h.bip h.src h.snk).mp hX
  refine ⟨s', t', (h.isSourceV_iff hR hr s').mpr hs', (h.isSinkV_iff hR hr t').mpr ht', hpath, ?_⟩
  have := isDartGeodesic_restrict hR hpath (P := P) (by rw [hs', ht']; exact hd) (by simp [pre])
  exact this.2

end Cut

section Membership

variable {ι : Fin N' ↪ Fin N} {P : List (Fin N)} {X : XDPKind} {side : Fin N → Bool} {s t : MapVertex M}

theorem nonempty_of_mark (h : CutSetup M P side s t) {e : Fin N → Fin N}
    (hmark : ∀ d ∈ P, ∃ d' : Fin N', ι d' = e d ∧ M'.IsOuter d') : Nonempty (Fin N') := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
  obtain ⟨d', -⟩ := hmark p hp
  exact ⟨d'⟩


theorem cutLeft_isML (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
    (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P true)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d') : IsMLRep X M' := by
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup hB hSS
  haveI : Nonempty (Fin N') := nonempty_of_mark hC hmark
  have hm := hC.noMissing
  have hspec := cutLeft_spec hB hSS hR hr hmark
  have hrange : ∀ p ∈ P, p ∈ Set.range ι := fun p hp => hr ▸ (hC.seam_mem true hp).1
  have hgeo := restrict_geodesic hC hR hr hL.1
  refine ⟨pre ι P, hgeo, fun Q' hQ' => ?_, fun d => ?_⟩
  · have hQ'' := hQ'
    obtain ⟨s1, t1, hs1, ht1, hp1, -⟩ := hQ''
    have hvs : vmap hR s1 = s := (hC.isSourceV_iff hR hr s1).mp hs1
    have hvt : vmap hR t1 = t := (hC.isSinkV_iff hR hr t1).mp ht1
    have hpathQ : IsDartPathFromTo M s t (Q'.map ι) := by
      have := (isDartPathFromTo_map_iff hR s1 t1 Q').mp hp1
      rwa [hvs, hvt] at this
    have hlen : Q'.length = P.length := by
      rw [isXDPGeodesic_length_eq hspec.1 hQ' hgeo]; simp [pre]
    have hd := (isXDPGeodesic_iff_dart hB hC.src hC.snk).mp hL.1
    have hQgeo : IsXDPGeodesic M X (Q'.map ι) :=
      (isXDPGeodesic_iff_dart hB hC.src hC.snk).mpr ⟨hpathQ, by rw [hd.2, List.length_map, hlen]⟩
    have hside := hL.2 _ hQgeo
    have hsub : ∀ q ∈ Q'.map ι, q ∈ P := by
      intro q hq
      obtain ⟨q0, -, rfl⟩ := List.mem_map.mp hq
      have hmem : ι q0 ∈ SideDarts M P true := hr ▸ ⟨q0, rfl⟩
      have := (sideDarts_inter hB hSS ▸ (⟨hmem, hside _ hq⟩ :
        ι q0 ∈ SideDarts M P true ∩ SideDarts M P false) : ι q0 ∈ {d | d ∈ P ∨ M.edgeInv d ∈ P})
      rcases this with h1 | h1
      · exact h1
      · exfalso
        have h2 := hC.tail_of_mem h1
        exact (FaceShape.tail_edgeInv hm _).mp h2 (hpathQ.1.1 _ hq).2
    obtain ⟨-, -, -, -, -, hsimpQ⟩ := geod_isSSPath hB hC.src hC.snk hQgeo
    have heq : Q'.map ι = P :=
      eq_of_sub _ _ (IsSimplePath.nodup hsimpQ) hsub hpathQ.1.2 hC.path.1.2
        (fun q hq p hp => (hpathQ.2.1 q hq).trans (hC.path.2.1 p hp).symm)
        (by rw [List.length_map, hlen]) (fun a ha b hb e => hC.tail_inj ha hb e)
    exact List.map_injective_iff.mpr ι.injective (heq.trans (map_pre hrange).symm)
  · rw [mem_pre hrange, hR.1]
    have hout := isOuter_cutLeft_iff hB hSS hR hr hmark d
    unfold DirectedMapWithMissing.lrDarts
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨-, hnt, ho⟩
      rcases hout.mp ho with h1 | h1
      · exact absurd ((hR.2.2.2 d).mpr h1.2.1) hnt
      · exact h1
    · intro h1
      refine ⟨hspec.1.noMissing d, fun ht => ?_, hout.mpr (Or.inr h1)⟩
      have := hC.tail_of_mem h1
      exact (FaceShape.tail_edgeInv hm _).mp this ((hR.2.2.2 d).mp ht)

theorem cutRight_isMR (hB : IsBipolar M) (hL : IsLeftmostGeodesic M X P)
    (hR : IsRestriction M M' ι) (hr : Set.range ι = SideDarts M P false)
    (hmark : ∀ d ∈ P, ∃ d', ι d' = d ∧ M'.IsOuter d') : IsMRRep X M' := by
  obtain ⟨s0, hs0, -⟩ := hB.exists_source
  obtain ⟨t0, ht0, -⟩ := hB.exists_sink
  have hSS := geod_isSSPath hB hs0 ht0 hL.1
  obtain ⟨side, s, t, hC⟩ := exists_cutSetup hB hSS
  haveI : Nonempty (Fin N') := nonempty_of_mark hC hmark
  have hspec := cutRight_spec hB hSS hR hr hmark
  have hrange : ∀ p ∈ P, p ∈ Set.range ι := fun p hp => hr ▸ (hC.seam_mem false hp).1
  refine ⟨pre ι P, restrict_geodesic hC hR hr hL.1, fun d => ?_⟩
  rw [mem_pre hrange]
  have hout := isOuter_cutRight_iff hB hSS hR hr hmark d
  unfold DirectedMapWithMissing.ulDarts
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, ht, ho⟩
    rcases hout.mp ho with h1 | h1
    · exact absurd ((hR.2.2.2 d).mp ht) h1.2.1
    · exact h1
  · intro h1
    refine ⟨hspec.1.noMissing d, (hR.2.2.2 d).mpr (hC.tail_of_mem h1), hout.mpr (Or.inr h1)⟩

end Membership


end CutGlue

end BipolarBusemann

end
