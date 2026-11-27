module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Thm25Mark
public import BipolarBusemann.Internal.KMSW.QCone
public import BipolarBusemann.Internal.KMSW.GlueFinal
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.dmapSetoid
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# `KIso`, `DIso` and `QIso` (packet K67, deliverables 1-2)

* `diso_of_phi`: a `DIso` from a bijection of darts commuting with `edgeInv` and `faceSucc` (the rotation is
  recovered from them);
* `kisoDiso`: two `KIso`s from the same reachable state `s` compose to a `DIso` between the two maps;
* `qiso_markRep`: `markRep` respects `DIso`;
* `qiso_of_kiso` / `kiso_of_qiso`: for `s = runSteps w` with `UR = LL = []`, `KIso s M.1` holds iff the marked map of
  `s` is `QIso` to `markRep M`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace Thm25

theorem sameCycle_transport_aux {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (f : Equiv.Perm α)
    (g : Equiv.Perm β) (hfg : ∀ x, e (f x) = g (e x)) (a b : α) (h : f.SameCycle a b) :
    g.SameCycle (e a) (e b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rw [← Equiv.Perm.iterate_eq_pow] at hk
  rw [← hk]
  exact (QMap.iterate_comm_equiv e f g hfg k a).symm

theorem sameCycle_transport {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (f : Equiv.Perm α)
    (g : Equiv.Perm β) (hfg : ∀ x, e (f x) = g (e x)) (a b : α) :
    f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
  refine ⟨sameCycle_transport_aux e f g hfg a b, fun h => ?_⟩
  have := sameCycle_transport_aux e.symm g f (fun x => by
    apply e.injective
    rw [Equiv.apply_symm_apply, hfg, Equiv.apply_symm_apply]) _ _ h
  simpa using this

theorem rot_eq {N : ℕ} (M : CombinatorialMap (Fin N)) (x : Fin N) :
    M.rot x = M.edgeInv (M.faceSucc.symm x) := by
  have h1 : M.faceSucc (M.faceSucc.symm x) = x := M.faceSucc.apply_symm_apply x
  have h2 : M.faceSucc (M.faceSucc.symm x) = M.rot⁻¹ (M.edgeInv (M.faceSucc.symm x)) := rfl
  rw [h2] at h1
  have h3 : M.rot (M.rot⁻¹ (M.edgeInv (M.faceSucc.symm x))) = M.edgeInv (M.faceSucc.symm x) :=
    M.rot.apply_symm_apply _
  rw [h1] at h3
  exact h3

/-- A `DIso` from a bijection commuting with `edgeInv` and `faceSucc` (the rotation is `edgeInv ∘ faceSucc⁻¹`). -/
def disoOfPhi {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (e : Fin N ≃ Fin N')
    (hα : ∀ d, e (M.toCombinatorialMap.edgeInv d) = M'.toCombinatorialMap.edgeInv (e d))
    (hφ : ∀ d, e (M.toCombinatorialMap.faceSucc d) = M'.toCombinatorialMap.faceSucc (e d))
    (hm : ∀ d, M.missing d ↔ M'.missing (e d)) (ht : ∀ d, M.tail d ↔ M'.tail (e d))
    (ho : ∀ d, M.IsOuter d ↔ M'.IsOuter (e d)) : DIso M M' where
  e := e
  edgeInv := hα
  rot := fun d => by
    rw [rot_eq, rot_eq, hα]
    congr 1
    rw [Equiv.eq_symm_apply, ← hφ, Equiv.apply_symm_apply]
  missing := hm
  tail := ht
  outer := ho

/-! ### The bijection of a `KIso` with `Fin (2 |E|)` -/

section KIsoFacts

variable {N : ℕ} {s : KState} {M : DirectedMapWithMissing (Fin N)}

/-- The dart bijection of a `KIso`, with target `Fin (2 |E|)`. -/
def kisoEh (K : KIso s M) : Fin N ≃ Fin (2 * s.E.length) :=
  K.e.trans (Fin.equivSubtype : Fin (2 * s.E.length) ≃ {i // i < 2 * s.E.length}).symm

theorem kisoEh_val (K : KIso s M) (d : Fin N) : (kisoEh K d).1 = (K.e d).1 := rfl

theorem kisoEh_alpha (K : KIso s M) (d : Fin N) :
    kisoEh K (M.toCombinatorialMap.edgeInv d) = KState.alphaPerm s.E.length (kisoEh K d) :=
  Fin.ext (K.edgeInv d)

theorem kisoEh_phi (K : KIso s M) (h : KState.Good s) (d : Fin N) :
    kisoEh K (M.toCombinatorialMap.faceSucc d) = KState.phiOf h (kisoEh K d) := by
  apply Fin.ext
  have h1 := K.phi d
  have h2 := KState.phi?_eq h (kisoEh K d)
  rw [kisoEh_val] at h2
  rw [h2] at h1
  exact (Option.some.inj h1).symm

theorem kisoEh_outer (K : KIso s M) (h : KState.Good s) (d : Fin N) :
    M.IsOuter d ↔ (kisoEh K d).1 ∈ s.outerCycle := by
  have hs := sameCycle_transport (kisoEh K) M.toCombinatorialMap.faceSucc (KState.phiOf h)
    (kisoEh_phi K h) M.outer d
  have hmem : (kisoEh K M.outer).1 ∈ s.outerCycle := K.outer
  unfold DirectedMapWithMissing.IsOuter CombinatorialMap.IsOuter
  rw [hs]
  exact ⟨fun hc => CycPart.mem_of_sameCycle h.perm (KState.outerCycle_mem_cycles s) hmem hc,
    fun hd => CycPart.sameCycle_of_mem h.perm (KState.outerCycle_mem_cycles s) hmem hd⟩

/-- Two `KIso`s from the same reachable state give an isomorphism of the two maps. -/
noncomputable def kisoDiso {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')} (h : KState.Good s)
    (K : KIso s M) (K' : KIso s M') : DIso M M' :=
  disoOfPhi (kisoEh K |>.trans (kisoEh K').symm)
    (fun d => by
      apply (kisoEh K').injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [kisoEh_alpha K, kisoEh_alpha K', Equiv.apply_symm_apply])
    (fun d => by
      apply (kisoEh K').injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [kisoEh_phi K h, kisoEh_phi K' h, Equiv.apply_symm_apply])
    (fun d => by
      have e1 := K.missing d
      have e2 := K'.missing ((kisoEh K |>.trans (kisoEh K').symm) d)
      have : (K'.e ((kisoEh K |>.trans (kisoEh K').symm) d)).1 = (K.e d).1 := by
        exact congrArg Fin.val ((kisoEh K').apply_symm_apply (kisoEh K d))
      rw [this] at e2
      exact e1.trans e2.symm)
    (fun d => by
      have e1 := K.tail d
      have e2 := K'.tail ((kisoEh K |>.trans (kisoEh K').symm) d)
      have : (K'.e ((kisoEh K |>.trans (kisoEh K').symm) d)).1 = (K.e d).1 := by
        exact congrArg Fin.val ((kisoEh K').apply_symm_apply (kisoEh K d))
      rw [this] at e2
      exact e1.trans e2.symm)
    (fun d => by
      rw [kisoEh_outer K h, kisoEh_outer K' h]
      have : (kisoEh K' ((kisoEh K |>.trans (kisoEh K').symm) d)) = kisoEh K d := by
        simp
      rw [this])

end KIsoFacts

/-! ### `QIso` and the external face -/

theorem qiso_outerList {N N' : ℕ} {M : QMap (Fin N)} {M' : QMap (Fin N')} (I : QMap.QIso M M') :
    M'.outerList = M.outerList.map I.e := by
  have hf : (⇑M'.B.toCombinatorialMap.edgeInv ∘ ⇑I.e) = ⇑I.e ∘ ⇑M.B.toCombinatorialMap.edgeInv :=
    funext fun d => (I.edgeInv_comm d).symm
  simp only [QMap.outerList, I.UL_eq, I.UR_eq, I.LR_eq, I.LL_eq, List.map_append, List.map_map,
    List.map_reverse, hf]

theorem qiso_isOuter {N N' : ℕ} {M : QMap (Fin N)} {M' : QMap (Fin N')} (I : QMap.QIso M M')
    (hM : M.IsQ) (hM' : M'.IsQ) (d : Fin N) : M.B.IsOuter d ↔ M'.B.IsOuter (I.e d) := by
  rw [hM.isOuter_iff, hM'.isOuter_iff, qiso_outerList I]
  exact (List.mem_map_of_injective I.e.injective).symm

theorem kmapQ_isOuter_iff {s : KState} (h : KState.Good s) (x : Fin (2 * s.E.length)) :
    (KState.kmapQ s h).B.IsOuter x ↔ x.1 ∈ s.outerCycle := by
  show (KState.kmapCM s h).IsOuter _ x ↔ _
  rw [KState.kmapCM_isOuter]
  have hmem : (2 * s.active) ∈ s.outerCycle := KState.active_dart_mem h
  exact ⟨fun hc => CycPart.mem_of_sameCycle h.perm (KState.outerCycle_mem_cycles s) hmem hc,
    fun hd => CycPart.sameCycle_of_mem h.perm (KState.outerCycle_mem_cycles s) hmem hd⟩

/-! ### `DIso` and `markRep` -/

variable {n ℓ r : ℕ}

/-- `markRep` respects isomorphism of representatives. -/
theorem qiso_markRep (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {M M' : Rep n ℓ r} (I : DIso M.1 M'.1) :
    Nonempty (QMap.QIso (markRep M) (markRep M')) := by
  refine QMap.qiso_of_final (markRep_isFinal M hℓ hr) (markRep_isFinal M' hℓ hr) I.e I.edgeInv ?_
    (fun d => (I.tail d).symm) (fun d => I.outer d)
  intro d
  show I.e (M.1.toCombinatorialMap.faceSucc d) = M'.1.toCombinatorialMap.faceSucc (I.e d)
  have h1 : ∀ x, I.e (M.1.toCombinatorialMap.rot⁻¹ x) = M'.1.toCombinatorialMap.rot⁻¹ (I.e x) := by
    intro x
    apply (M'.1.toCombinatorialMap.rot).injective
    have h2 := I.rot (M.1.toCombinatorialMap.rot⁻¹ x)
    have e1 : M.1.toCombinatorialMap.rot (M.1.toCombinatorialMap.rot⁻¹ x) = x :=
      M.1.toCombinatorialMap.rot.apply_symm_apply x
    rw [e1] at h2
    rw [← h2]
    exact (M'.1.toCombinatorialMap.rot.apply_symm_apply _).symm
  show I.e (M.1.toCombinatorialMap.rot⁻¹ (M.1.toCombinatorialMap.edgeInv d)) =
    M'.1.toCombinatorialMap.rot⁻¹ (M'.1.toCombinatorialMap.edgeInv (I.e d))
  rw [h1, I.edgeInv]

/-! ### `KIso` versus `QIso` -/

theorem kmapQ_faceSucc {s : KState} (h : KState.Good s) :
    (KState.kmapQ s h).B.toCombinatorialMap.faceSucc = KState.phiOf h :=
  KState.kmapCM_faceSucc s h

theorem kmapQ_presentFwd {s : KState} (h : KState.Good s) (hfin : (KState.kmapQ s h).IsFinal)
    (d : Fin (2 * s.E.length)) : s.presentFwd d.1 = true ↔ (KState.kmapQ s h).B.tail d := by
  have := KState.kmapQ_tail h d
  have hn := hfin.not_miss d
  exact (this.trans ⟨fun h' => h'.1, fun h' => ⟨h', hn⟩⟩)

/-- `KIso` gives `QIso` (deliverable 2, forward direction). -/
theorem qiso_of_kiso (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {s : KState} (h : KState.Good s)
    (hfin : (KState.kmapQ s h).IsFinal) {M : Rep n ℓ r} (K : KIso s M.1) :
    Nonempty (QMap.QIso (KState.kmapQ s h) (markRep M)) := by
  refine QMap.qiso_of_final hfin (markRep_isFinal M hℓ hr) (kisoEh K).symm ?_ ?_ ?_ ?_
  · intro d
    apply (kisoEh K).injective
    rw [Equiv.apply_symm_apply]
    exact (kisoEh_alpha K _).trans (by rw [Equiv.apply_symm_apply]; rfl) |>.symm
  · intro d
    apply (kisoEh K).injective
    rw [Equiv.apply_symm_apply]
    exact (kisoEh_phi K h _).trans (by rw [Equiv.apply_symm_apply, kmapQ_faceSucc]) |>.symm
  · intro d
    show M.1.tail _ ↔ _
    rw [K.tail, ← kmapQ_presentFwd h hfin]
    have : (K.e ((kisoEh K).symm d)).1 = d.1 := by
      exact congrArg Fin.val ((kisoEh K).apply_symm_apply d)
    rw [this]
  · intro d
    show (KState.kmapQ s h).B.IsOuter d ↔ M.1.IsOuter _
    rw [kmapQ_isOuter_iff, kisoEh_outer K h, Equiv.apply_symm_apply]

/-- `QIso` gives `KIso` (deliverable 2, backward direction). -/
noncomputable def kisoOfQiso {s : KState} (h : KState.Good s) (hfin : (KState.kmapQ s h).IsFinal)
    {M : Rep n ℓ r} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (I : QMap.QIso (KState.kmapQ s h) (markRep M)) : KIso s M.1 where
  e := I.e.symm.trans (Fin.equivSubtype : Fin (2 * s.E.length) ≃ {i // i < 2 * s.E.length})
  edgeInv := fun d => by
    have := I.edgeInv_comm (I.e.symm d)
    rw [Equiv.apply_symm_apply] at this
    have h2 : I.e.symm (M.1.toCombinatorialMap.edgeInv d) =
        (KState.kmapQ s h).B.toCombinatorialMap.edgeInv (I.e.symm d) := by
      rw [Equiv.symm_apply_eq]; exact this.symm
    show (I.e.symm (M.1.toCombinatorialMap.edgeInv d)).1 = _
    rw [h2]; rfl
  phi := fun d => by
    have h1 := KState.phi?_eq h (I.e.symm d)
    have := I.phi_comm (I.e.symm d)
    rw [Equiv.apply_symm_apply, kmapQ_faceSucc] at this
    have h2 : I.e.symm (M.1.toCombinatorialMap.faceSucc d) = KState.phiOf h (I.e.symm d) := by
      rw [Equiv.symm_apply_eq]; exact this.symm
    show s.phi? (I.e.symm d).1 = some (I.e.symm (M.1.toCombinatorialMap.faceSucc d)).1
    rw [h2]; exact h1
  missing := fun d => by
    constructor
    · intro hm; exact absurd hm (M.2.1.noMissing d)
    · intro hm
      exfalso
      apply hfin.not_miss (I.e.symm d)
      exact hm
  tail := fun d => by
    show M.1.tail d ↔ s.presentFwd (I.e.symm d).1 = true
    rw [kmapQ_presentFwd h hfin]
    have := I.tail_iff (I.e.symm d)
    rw [Equiv.apply_symm_apply] at this
    exact this
  outer := by
    have hq := hfin.1
    have hqN : (markRep M).IsQ := (markRep_isFinal M hℓ hr).1
    have ho : M.1.IsOuter M.1.outer := Equiv.Perm.SameCycle.refl _ _
    have := (qiso_isOuter I.symm hqN hq (M.1.outer)).mp ho
    rw [kmapQ_isOuter_iff] at this
    exact this

/-! ### Uniqueness of the class and existence of a representative -/

/-- A reachable state represents at most one class (composition of two `KIso`s). -/
theorem kreps_unique {s : KState} (h : KState.Good s) {c c' : Mnlr n ℓ r} (h1 : KReps s c)
    (h2 : KReps s c') : c = c' := by
  obtain ⟨M, rfl, ⟨K⟩⟩ := h1
  obtain ⟨M', rfl, ⟨K'⟩⟩ := h2
  exact Quotient.sound ⟨kisoDiso h K K'⟩

/-- A final marked map on `Fin (2 n)` with boundary lengths `ℓ`, `r` is the marking of a representative. -/
theorem exists_rep_of_final {N : ℕ} (M0 : QMap (Fin N)) (hf : M0.IsFinal) (hN : N = 2 * n)
    (hl : M0.UL.length = ℓ) (hr' : M0.LR.length = r) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    ∃ M : Rep n ℓ r, Nonempty (QMap.QIso M0 (markRep M)) := by
  subst hN
  let M : Rep n ℓ r := ⟨M0.B, QMap.isBipolar_of_isFinal hf, by rw [hf.leftLen_eq, hl],
    by rw [hf.rightLen_eq, hr']⟩
  refine ⟨M, QMap.qiso_of_final hf (markRep_isFinal M hℓ hr) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)⟩

end Thm25

end BipolarBusemann

end
