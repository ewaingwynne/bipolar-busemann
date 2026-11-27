module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR1

/-!
# Edge deletion for `Plan.mkMap`: counting vertices, faces and edges (packet K5c, part 2)

Under `Plan.Junc`: the number of vertices of the peeled map is at least `V - |W|` when every deleted dart
whose rotation successor is also deleted lies, or has its successor, in the list `W` (`numVertices_le`);
the number of faces is at least `F + 1 - k` when the faces through the cut lie in `k` face cycles
(`numFaces_le`); the number of edges is `E - |remE|` (`two_mul_numEdges_kept`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D] {M : QMap D} {P : Plan D}

namespace Plan

theorem numVertices_le (h : P.OK M) (hJ : Junc M P) (W : List D)
    (hW : ∀ d, P.rem M d → ¬ P.rem M (M.B.toCombinatorialMap.rot d) ∨ d ∈ W ∨
      M.B.toCombinatorialMap.rot d ∈ W) :
    M.B.toCombinatorialMap.numVertices ≤ (keptCM h).numVertices + W.length := by
  classical
  unfold CombinatorialMap.numVertices
  simp only [← Nat.card_eq_fintype_card]
  let f : (CombinatorialMap.VertexQuotient (keptCM h)) ⊕ Fin W.length →
      CombinatorialMap.VertexQuotient M.B.toCombinatorialMap :=
    Sum.elim (Quotient.map (sa := Equiv.Perm.SameCycle.setoid (keptCM h).rot)
        (sb := Equiv.Perm.SameCycle.setoid M.B.toCombinatorialMap.rot) Subtype.val
        (fun a b hab => sameCycle_rot_of_keptRot hJ hab))
      (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid M.B.toCombinatorialMap.rot) (W.get i))
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h d =>
      by_cases hk : ∃ k : ℕ, ¬ P.rem M ((M.B.toCombinatorialMap.rot ^ k) d)
      · obtain ⟨k, hk⟩ := hk
        refine ⟨Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid (keptCM h).rot) ⟨_, hk⟩), ?_⟩
        show Quotient.mk _ _ = _
        exact Quotient.sound (Equiv.Perm.sameCycle_pow_left.mp (Equiv.Perm.SameCycle.refl _ _)).symm
      · simp only [not_exists, not_not] at hk
        have hd := hk 0
        have h1 := hk 1
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one] at hd h1
        rcases hW d hd with h2 | h2 | h2
        · exact absurd h1 h2
        · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h2
          refine ⟨Sum.inr i, ?_⟩
          show Quotient.mk _ _ = _
          rw [← hi]
        · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h2
          refine ⟨Sum.inr i, ?_⟩
          show Quotient.mk _ _ = _
          rw [hi]
          exact Quotient.sound ⟨-1, by simp⟩
  have := Nat.card_le_card_of_surjective f hf
  rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin W.length), Fintype.card_fin] at this

/-- Iterates of `keptPsi` outside `L` follow `φ`. -/
theorem keptPsi_pow_out (h : P.OK M) (L : D → Prop)
    (hLinv : ∀ d, L (M.B.toCombinatorialMap.faceSucc d) ↔ L d)
    (hnew : ∀ d ∈ P.newOuter M, L d) (x : P.Kept M) (hx : ¬ L x.1) (n : ℕ) :
    (((keptPsi h ^ n) x : P.Kept M) : D) = (M.B.toCombinatorialMap.faceSucc ^ n) x.1 ∧
      ¬ L (((keptPsi h ^ n) x : P.Kept M) : D) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, keptPsi_val]
    set z := (keptPsi h ^ n) x
    have hz : z.1 ∉ P.newOuter M := fun hm => h2 (hnew _ hm)
    have : P.psi M z.1 = M.B.toCombinatorialMap.faceSucc z.1 := by
      unfold psi; rw [if_neg hz]
    rw [this, h1]
    exact ⟨rfl, fun hh => h2 ((hLinv _).mp (h1 ▸ hh))⟩

/-- Iterates of `keptPsi` starting on the new external list stay on it. -/
theorem keptPsi_pow_in (h : P.OK M) (hnd : (P.newOuter M).Nodup) (x : P.Kept M)
    (hx : x.1 ∈ P.newOuter M) (n : ℕ) : (((keptPsi h ^ n) x : P.Kept M) : D) ∈ P.newOuter M := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, keptPsi_val]
    unfold psi
    rw [if_pos ih]
    exact formPerm_mem_of_mem hnd ih

theorem numFaces_le (h : P.OK M) (L : D → Prop)
    (hLinv : ∀ d, L (M.B.toCombinatorialMap.faceSucc d) ↔ L d)
    (hrem : ∀ d, P.rem M d → L d) (hnew : ∀ d ∈ P.newOuter M, L d)
    (hnd : (P.newOuter M).Nodup) (hnk : ∀ d ∈ P.newOuter M, ¬ P.rem M d)
    (hne : P.newOuter M ≠ []) (reps : List D)
    (hreps : ∀ d, L d → ∃ r ∈ reps, M.B.toCombinatorialMap.faceSucc.SameCycle r d) :
    M.B.toCombinatorialMap.numFaces + 1 ≤ (keptCM h).numFaces + reps.length := by
  classical
  let φ := M.B.toCombinatorialMap.faceSucc
  let T := {q : CombinatorialMap.FaceQuotient M.B.toCombinatorialMap //
    ∃ d, ¬ L d ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d = q}
  -- step 1: faces of `M` are at most `|T| + |reps|`
  have step1 : Nat.card (CombinatorialMap.FaceQuotient M.B.toCombinatorialMap) ≤
      Nat.card T + reps.length := by
    let g : T ⊕ Fin reps.length → CombinatorialMap.FaceQuotient M.B.toCombinatorialMap :=
      Sum.elim Subtype.val (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid φ) (reps.get i))
    have hg : Function.Surjective g := by
      intro q
      induction q using Quotient.inductionOn with
      | h d =>
        by_cases hd : L d
        · obtain ⟨r, hr, hrd⟩ := hreps d hd
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
          refine ⟨Sum.inr i, ?_⟩
          show Quotient.mk _ _ = _
          rw [hi]; exact Quotient.sound hrd
        · exact ⟨Sum.inl ⟨_, d, hd, rfl⟩, rfl⟩
    have := Nat.card_le_card_of_surjective g hg
    rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin reps.length), Fintype.card_fin] at this
  -- step 2: `Option T` injects into the faces of the peeled map
  have hkept : ∀ d, ¬ L d → ¬ P.rem M d := fun d hd hr => hd (hrem d hr)
  let n0 : P.Kept M := ⟨(P.newOuter M).head hne, hnk _ (List.head_mem hne)⟩
  have hn0 : n0.1 ∈ P.newOuter M := List.head_mem hne
  let kd : T → P.Kept M := fun t => ⟨Classical.choose t.2, hkept _ (Classical.choose_spec t.2).1⟩
  let i : Option T → CombinatorialMap.FaceQuotient (keptCM h) :=
    fun o => Quotient.mk (Equiv.Perm.SameCycle.setoid (keptCM h).faceSucc)
      (o.elim n0 kd)
  have hpsi : ∀ x y : P.Kept M, (keptCM h).faceSucc.SameCycle x y ↔ (keptPsi h).SameCycle x y := by
    intro x y; rw [keptCM_faceSucc]
  have hi : Function.Injective i := by
    intro a b hab
    have hab' : (keptPsi h).SameCycle (a.elim n0 kd) (b.elim n0 kd) :=
      (hpsi _ _).mp (Quotient.exact hab)
    have hspec : ∀ t : T, ¬ L (kd t).1 ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid φ) (kd t).1 = t.1 :=
      fun t => Classical.choose_spec t.2
    have hout : ∀ (t : T) (m : P.Kept M), m.1 ∈ P.newOuter M → (keptPsi h).SameCycle m (kd t) → False := by
      intro t m hm hmt
      obtain ⟨n, hn⟩ := hmt.exists_nat_pow_eq
      have := keptPsi_pow_in h hnd m hm n
      rw [hn] at this
      exact (hspec t).1 (hnew _ this)
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact (hout b n0 hn0 hab').elim
    · exact (hout a n0 hn0 hab'.symm).elim
    · have hab'' : (keptPsi h).SameCycle (kd a) (kd b) := hab'
      obtain ⟨n, hn⟩ := hab''.exists_nat_pow_eq
      have := keptPsi_pow_out h L hLinv hnew (kd a) (hspec a).1 n
      rw [hn] at this
      have hs : φ.SameCycle (kd a).1 (kd b).1 := by
        rw [this.1]
        exact ⟨(n : ℤ), by simp [φ]⟩
      have : a.1 = b.1 := by
        rw [← (hspec a).2, ← (hspec b).2]
        exact Quotient.sound hs
      rw [Subtype.ext this]
  have step2 : Nat.card (Option T) ≤ Nat.card (CombinatorialMap.FaceQuotient (keptCM h)) :=
    Nat.card_le_card_of_injective i hi
  have hopt : Nat.card (Option T) = Nat.card T + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  unfold CombinatorialMap.numFaces
  simp only [← Nat.card_eq_fintype_card]
  omega

theorem card_kept_add (hRn : (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).Nodup) :
    Fintype.card (P.Kept M) + (2 * P.remE.length) = Fintype.card D := by
  classical
  have h1 : (Finset.univ.filter fun d => P.rem M d) =
      (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).toFinset := by
    ext d; simp [Plan.rem_iff_mem]
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D)) (fun d => P.rem M d)
  rw [h1, List.toFinset_card_of_nodup hRn] at h2
  have h3 : Fintype.card (P.Kept M) = (Finset.univ.filter fun d => ¬ P.rem M d).card := by
    rw [Fintype.card_subtype]
  simp only [List.length_append, List.length_map, Finset.card_univ] at h2
  omega

theorem two_mul_numEdges_kept (h : P.OK M)
    (hRn : (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).Nodup) :
    2 * (keptCM h).numEdges + 2 * P.remE.length = 2 * M.B.toCombinatorialMap.numEdges := by
  rw [CombinatorialMap.two_mul_numEdges, CombinatorialMap.two_mul_numEdges]
  exact card_kept_add hRn

/-- **Euler count.**  Under the cut data of the plan, the peeled map has Euler characteristic at least
`2`. -/
theorem two_le_eulerChar_kept (h : P.OK M) (hJ : Junc M P) (W : List D)
    (hW : ∀ d, P.rem M d → ¬ P.rem M (M.B.toCombinatorialMap.rot d) ∨ d ∈ W ∨
      M.B.toCombinatorialMap.rot d ∈ W)
    (L : D → Prop) (hLinv : ∀ d, L (M.B.toCombinatorialMap.faceSucc d) ↔ L d)
    (hrem : ∀ d, P.rem M d → L d) (hnew : ∀ d ∈ P.newOuter M, L d)
    (hnd : (P.newOuter M).Nodup) (hnk : ∀ d ∈ P.newOuter M, ¬ P.rem M d)
    (hne : P.newOuter M ≠ []) (reps : List D)
    (hreps : ∀ d, L d → ∃ r ∈ reps, M.B.toCombinatorialMap.faceSucc.SameCycle r d)
    (hRn : (P.remE ++ P.remE.map M.B.toCombinatorialMap.edgeInv).Nodup)
    (hcount : W.length + reps.length ≤ P.remE.length + 1)
    (hM : M.B.toCombinatorialMap.eulerChar = 2) : 2 ≤ (keptCM h).eulerChar := by
  have h1 := numVertices_le h hJ W hW
  have h2 := numFaces_le h L hLinv hrem hnew hnd hnk hne reps hreps
  have h3 := two_mul_numEdges_kept h hRn
  unfold CombinatorialMap.eulerChar at hM ⊢
  omega

end Plan

end QMap

end BipolarBusemann

end
