module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodBeadKSub
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Internal.Infinite.OrbitVtx

/-!
# Vertex ids of a map `KIso` to a state (packet G3, part 5e)

For `K : KIso S M` with `S` good, `vid K : MapVertex M → ℕ` sends the vertex of a dart to the vertex id
`S.vt` of the corresponding state dart.  It is injective (`vid_inj`), and on forward present darts
`vid K` of the tail (head) is the tail (head) of the state edge (`dart_edge`); every present state edge
is the edge of a forward dart (`dart_of_edge`).
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {S : KState} {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem kiso_rot_val (hs : KState.Good S) (K : KIso S M) (x : Fin N) :
    (K.e (M.rot x)).1 = ((KState.kmapCM S hs).rot ⟨(K.e x).1, (K.e x).2⟩).1 := by
  have h1 := leftNb_kiso hs K x
  have h2 := KState.leftNb_eq_rot hs ⟨(K.e x).1, (K.e x).2⟩
  exact Option.some.inj (h1.symm.trans h2)

theorem kiso_rot_pow_val (hs : KState.Good S) (K : KIso S M) (n : ℕ) (x : Fin N) :
    (K.e ((M.rot ^ n) x)).1 =
      (((KState.kmapCM S hs).rot ^ n) ⟨(K.e x).1, (K.e x).2⟩).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : (⟨(K.e ((M.rot ^ n) x)).1, (K.e ((M.rot ^ n) x)).2⟩ : Fin (2 * S.E.length)) =
        ((KState.kmapCM S hs).rot ^ n) ⟨(K.e x).1, (K.e x).2⟩ := Fin.ext ih
    rw [pow_succ', Equiv.Perm.mul_apply, kiso_rot_val hs K, hy, pow_succ', Equiv.Perm.mul_apply]

/-- The vertex id of a vertex of `M`. -/
def vid (hs : KState.Good S) (K : KIso S M) : MapVertex M → ℕ :=
  Quotient.lift (fun d => S.vt (K.e d).1) (by
    intro a b hab
    obtain ⟨n, rfl⟩ := (show M.toCombinatorialMap.rot.SameCycle a b from hab).exists_nat_pow_eq
    have key : ∀ n : ℕ, S.vt (K.e ((M.rot ^ n) a)).1 = S.vt (K.e a).1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, kiso_rot_val hs K]
        have := KState.Good.vt_rot hs ⟨(K.e ((M.rot ^ n) a)).1, (K.e ((M.rot ^ n) a)).2⟩
        exact this.trans ih
    exact (key n).symm)

theorem vid_tail (hs : KState.Good S) (K : KIso S M) (d : Fin N) :
    vid hs K (dartTailVertex M d) = S.vt (K.e d).1 := rfl

theorem vid_head (hs : KState.Good S) (K : KIso S M) (d : Fin N) :
    vid hs K (dartHeadVertex M d) = S.en (K.e d).1 := by
  change S.vt (K.e (M.edgeInv d)).1 = _
  rw [K.edgeInv, KState.vt_xor1]

theorem vid_inj (hs : KState.Good S) (K : KIso S M) {u v : MapVertex M}
    (h : vid hs K u = vid hs K v) : u = v := by
  induction u using Quotient.inductionOn with
  | _ a =>
    induction v using Quotient.inductionOn with
    | _ b =>
      have h' : S.vt (K.e a).1 = S.vt (K.e b).1 := h
      have hc := (KState.Good.vt_eq_iff hs (x := ⟨(K.e a).1, (K.e a).2⟩)
        (y := ⟨(K.e b).1, (K.e b).2⟩)).mp h'
      obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
      have hb : (M.rot ^ n) a = b := by
        apply K.e.injective
        apply Subtype.ext
        rw [kiso_rot_pow_val hs K n a, hn]
      exact Quotient.sound ⟨(n : ℤ), by rw [zpow_natCast]; exact hb⟩

end FinGeod

end BipolarBusemann

end
