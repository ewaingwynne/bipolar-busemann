module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodBead
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadCut
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadLink
public import BipolarBusemann.Internal.CutGlue.GeodesicPath

/-!
# Dictionary between a bead `B_m` and the quadrant map (packet G4, part 2)

For an `A ∩ B` time `m + 1` and a map `M` that is `KIso` to the stage `m`, the arrows of the quiver of `M` are
the active edges of the stage `m` (`arrow_edge`), and for two vertices `u v` of `M` the XDP distance in `M`
equals the XDP distance of the vertices `vid u`, `vid v` in the quiver `HalfPlane ζ` (`dist_vid`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

theorem dist_eq_of_lengths (X : XDPKind) {V W : Type*} [Quiver V] [Quiver W] {a b : V} {a' b' : W}
    (h1 : ∀ p : Quiver.Path a b, ∃ q : Quiver.Path a' b', q.length = p.length)
    (h2 : ∀ q : Quiver.Path a' b', ∃ p : Quiver.Path a b, p.length = q.length) :
    X.dist a b = X.dist a' b' := by
  cases X
  · unfold XDPKind.dist DirectedDistances.ldp
    apply le_antisymm
    · refine iSup_le fun p => ?_
      obtain ⟨q, hq⟩ := h1 p
      rw [← hq]
      exact le_iSup (fun q : Quiver.Path a' b' => (((q.length : ℕ) : ℕ∞) : WithBot ℕ∞)) q
    · refine iSup_le fun q => ?_
      obtain ⟨p, hp⟩ := h2 q
      rw [← hp]
      exact le_iSup (fun p : Quiver.Path a b => (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞)) p
  · have : DirectedDistances.sdp a b = DirectedDistances.sdp a' b' := by
      unfold DirectedDistances.sdp
      apply le_antisymm
      · refine le_iInf fun q => ?_
        obtain ⟨p, hp⟩ := h2 q
        rw [← hp]
        exact iInf_le (fun p : Quiver.Path a b => ((p.length : ℕ) : ℕ∞)) p
      · refine le_iInf fun p => ?_
        obtain ⟨q, hq⟩ := h1 p
        rw [← hq]
        exact iInf_le (fun q : Quiver.Path a' b' => ((q.length : ℕ) : ℕ∞)) q
    simp only [XDPKind.dist, this]

section Dict

variable {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1))
  (hB : ζ ∈ quadB (m + 1)) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
  (K : KIso (stageN ζ m) M)

include hL hA

/-- The vertex id of a vertex of the bead map, as a vertex of the half-plane quiver. -/
abbrev vidH (v : MapVertex M) : HalfPlane ζ := vid (KState.good_stageN ζ m) K v

/-- An arrow of the bead is an active edge of the stage. -/
theorem arrow_edge {u v : MapVertex M} (a : u ⟶ v) :
    ∃ e, e < (stageN ζ m).E.length ∧ IsActiveEdge ζ e ∧ (K.e a.1.1).1 = 2 * e ∧
      edgeEnd ζ e false = some (vid (KState.good_stageN ζ m) K u) ∧
      edgeEnd ζ e true = some (vid (KState.good_stageN ζ m) K v) := by
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
  obtain ⟨⟨d, hd⟩, h1, h2⟩ := a
  obtain ⟨e, hk, he, hm, h3, h4⟩ := FinGeod.dart_edge (KState.good_stageN ζ m) K hd.2
  refine ⟨e, he, (hpres e he).2, hk, ?_, ?_⟩
  · rw [edgeEnd_tail_eq ζ he, ← h1, h3]
  · rw [edgeEnd_head_eq ζ he, ← h2, h4]

/-- Paths of the bead are paths of the quadrant map, of the same length. -/
theorem path_to_half {u v : MapVertex M} (p : Quiver.Path u v) :
    ∃ q : Quiver.Path (vidH (m := m) (ζ := ζ) K u) (vidH (m := m) (ζ := ζ) K v), q.length = p.length := by
  induction p with
  | nil => exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b c p a ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨e, -, hact, -, h1, h2⟩ := arrow_edge hL hA K a
    let a' : vidH (m := m) (ζ := ζ) K b ⟶ vidH (m := m) (ζ := ζ) K c := ⟨e, hact, h1, h2⟩
    exact ⟨q.cons a', by simp [hq]⟩

include hB

/-- Paths of the quadrant map between bead vertices come from the bead. -/
theorem path_of_half {u v : MapVertex M} (q : Quiver.Path (vidH (m := m) (ζ := ζ) K u) (vidH (m := m) (ζ := ζ) K v)) :
    ∃ p : Quiver.Path u v, p.length = q.length := by
  have hu := vid_lt K u
  have hv := vid_lt K v
  have hall := path_vertices_lt hL hA hB hu hv q
  have key : ∀ {a b : HalfPlane ζ} (r : Quiver.Path a b), (∀ w ∈ r.vertices, hpNat w < (stageN ζ m).nv) →
      ∀ u' : MapVertex M, vidH (m := m) (ζ := ζ) K u' = a → ∃ v' : MapVertex M, vidH (m := m) (ζ := ζ) K v' = b ∧
        ∃ p : Quiver.Path u' v', p.length = r.length := by
    intro a b r
    induction r with
    | nil => intro _ u' h; exact ⟨u', h, Quiver.Path.nil, rfl⟩
    | @cons b' c' r' e ih =>
      intro hr u' hu'
      have hr' : ∀ w ∈ r'.vertices, hpNat w < (stageN ζ m).nv := fun w hw => hr w (by
        rw [Quiver.Path.mem_vertices_cons]; exact Or.inl hw)
      obtain ⟨v1, hv1, p1, hp1⟩ := ih hr' u' hu'
      have hbN : hpNat b' < (stageN ζ m).nv := hr' _ (Quiver.Path.end_mem_vertices r')
      have hcN : hpNat c' < (stageN ζ m).nv := hr _ (by
        rw [Quiver.Path.mem_vertices_cons]; exact Or.inr rfl)
      have hel := edge_lt_of_ends hL hA hB e.2.1 e.2.2.1 e.2.2.2 hbN hcN
      have hs := KState.good_stageN ζ m
      obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
      obtain ⟨d, hd, hde⟩ := dart_of_edge K hel (hpres e.1 hel).1
      obtain ⟨e', hk, he', hm', h3, h4⟩ := dart_edge hs K hd
      have hee : e' = e.1 := by omega
      subst hee
      have he' := he'
      have ht : edgeEnd ζ e.1 false = some ((stageN ζ m).edge e.1).tail := edgeEnd_tail_eq ζ he'
      have hh : edgeEnd ζ e.1 true = some ((stageN ζ m).edge e.1).head := edgeEnd_head_eq ζ he'
      have hbv : vid hs K v1 = ((stageN ζ m).edge e.1).tail := by
        have : vidH (m := m) (ζ := ζ) K v1 = b' := hv1
        rw [show vid hs K v1 = b' from this]
        have := e.2.2.1
        rw [ht] at this
        exact (Option.some.inj this).symm
      have hcv : vid hs K (dartHeadVertex M d) = c' := by
        rw [h4]
        have := e.2.2.2
        rw [hh] at this
        exact Option.some.inj this
      have hstep := (step_iff_edge hs K v1 (dartHeadVertex M d)).mpr
        ⟨e.1, he', hm', hbv, h4⟩
      obtain ⟨d', hmiss, htl, h5, h6⟩ := hstep
      refine ⟨dartHeadVertex M d, hcv, p1.cons ⟨⟨d', hmiss, htl⟩, h5, h6⟩, ?_⟩
      simp [hp1]
  obtain ⟨v', hv', p, hp⟩ := key q hall u rfl
  have : v' = v := vid_inj (KState.good_stageN ζ m) K hv'
  subst this
  exact ⟨p, hp⟩

/-- The XDP distance between two vertices of the bead map equals the XDP distance of their ids in the
quadrant map. -/
theorem dist_vid (X : XDPKind) (u v : MapVertex M) :
    X.dist (vidH (m := m) (ζ := ζ) K u) (vidH (m := m) (ζ := ζ) K v) = X.dist u v := by
  refine dist_eq_of_lengths X (fun q => ?_) (fun p => ?_)
  · obtain ⟨p, hp⟩ := path_of_half hL hA hB K q
    exact ⟨p, hp⟩
  · obtain ⟨q, hq⟩ := path_to_half hL hA K p
    exact ⟨q, hq⟩

end Dict

end BipolarBusemann.Internal.Quadrant

end
