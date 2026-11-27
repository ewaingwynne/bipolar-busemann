module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.PeelR15

/-!
# The face case: connectivity and planarity (packet K5c, part 16)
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

theorem fwd_kept : ∀ x ∈ fwd, ¬ (facePlan M l U fwd bwd.length).rem M x :=
  fun x hx => hh.newOuter_kept x (hh.mem_N_of_fwd hx)

theorem psi_fwd {x y : D} (hxy : Lin fwd x y) :
    (facePlan M l U fwd bwd.length).psi M x = y := by
  have hN : x ∈ (facePlan M l U fwd bwd.length).newOuter M := by
    obtain ⟨pre, suf, rfl⟩ := hxy
    exact hh.mem_N_of_fwd (by simp)
  have hl : Lin (U ++ fwd ++ (M.UR.drop bwd.length ++ M.LR.reverse.map M.B.toCombinatorialMap.edgeInv)) x y :=
    lin_append_left _ (lin_append_right U hxy)
  unfold Plan.psi
  rw [if_pos hN]
  exact hh.N_cycle.apply_of_lin hl

theorem kconn_chain (hOK : (facePlan M l U fwd bwd.length).OK M) :
    ∀ (suf pre : List D) (s0 : D), fwd = pre ++ suf → suf.head? = some s0 →
      ∀ x ∈ suf, Plan.KConnD hOK s0 x := by
  intro suf
  induction suf with
  | nil => intro pre s0 _ h; simp at h
  | cons a rest ih =>
    intro pre s0 hf hhd x hx
    have hs0 : a = s0 := by simpa using hhd
    subst hs0
    have hak : ¬ (facePlan M l U fwd bwd.length).rem M a := hh.fwd_kept a (by rw [hf]; simp)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hak, hak, Plan.KConn.refl _ _⟩
    · cases rest with
      | nil => simp at hx'
      | cons b rest' =>
        have hf' : fwd = (pre ++ [a]) ++ (b :: rest') := by rw [hf]; simp
        have h1 := ih (pre ++ [a]) b hf' (by simp) x hx'
        obtain ⟨hbk, hxk, h1⟩ := h1
        have hlin : Lin fwd a b := ⟨pre, rest', by rw [hf]⟩
        have hpsi := hh.psi_fwd hlin
        refine ⟨hak, hxk, ?_⟩
        have h2 : Plan.keptPsi hOK ⟨a, hak⟩ = ⟨b, hbk⟩ := Subtype.ext (by rw [Plan.keptPsi_val]; exact hpsi)
        have h3 := Plan.KConn.psi (h := hOK) ⟨a, hak⟩
        rw [h2] at h3
        exact h3.trans h1

theorem isConnected_kept (hOK : (facePlan M l U fwd bwd.length).OK M) :
    (Plan.keptCM hOK).IsConnected := by
  have hα := M.B.toCombinatorialMap.edgeInv_invol
  obtain ⟨fh, fl, xl, hfh, hfl, hxl, H⟩ := hh.junc_cases
  have hfhm : fh ∈ fwd := List.mem_of_mem_head? hfh
  have hflm : fl ∈ fwd := List.mem_of_getLast? hfl
  have hfhk := hh.fwd_kept fh hfhm
  have hflk := hh.fwd_kept fl hflm
  have hαfh : ¬ (facePlan M l U fwd bwd.length).rem M (M.B.toCombinatorialMap.edgeInv fh) :=
    fun hr => hfhk ((Plan.rem_edgeInv M _ fh).mp hr)
  have hchain : Plan.KConn hOK ⟨fh, hfhk⟩ ⟨fl, hflk⟩ := by
    have hc := hh.kconn_chain hOK fwd [] fh (List.nil_append fwd).symm hfh fl hflm
    obtain ⟨_, _, hc'⟩ := hc
    exact hc'
  refine Plan.isConnected_keptCM hOK hh.junc hh.isQ.planar.1 ⟨_, hαfh⟩ ?_
  intro e he
  have heN : e.1 ∈ (facePlan M l U fwd bwd.length).newOuter M := by
    by_contra hn
    have : (facePlan M l U fwd bwd.length).psi M e.1 = M.B.toCombinatorialMap.faceSucc e.1 := by
      unfold Plan.psi; rw [if_neg hn]
    exact (hOK.2.2.1 e.1 e.2) (this ▸ he)
  have hα_e : Plan.KConn hOK (Plan.keptAlpha M (facePlan M l U fwd bwd.length) e) e :=
    (Plan.KConn.alpha (h := hOK) e).symm
  have hα_fh : Plan.KConn hOK ⟨fh, hfhk⟩ ⟨_, hαfh⟩ := Plan.KConn.alpha (h := hOK) ⟨fh, hfhk⟩
  have hpk : ∀ x : Plan.Kept M (facePlan M l U fwd bwd.length), Plan.KConn hOK x (Plan.keptPsi hOK x) :=
    fun x => Plan.KConn.psi x
  rcases H e.1 heN with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · exact absurd (h1 ▸ he) (hOK.2.2.1 e.1 e.2)
  · have h2 : Plan.keptPsi hOK e = ⟨fh, hfhk⟩ := Subtype.ext (by rw [Plan.keptPsi_val]; exact h1)
    have := hpk e
    rw [h2] at this
    exact hα_e.trans (this.trans hα_fh)
  · have h2 : e = ⟨fl, hflk⟩ := Subtype.ext h1
    rw [h2] at hα_e ⊢
    have hαfl : Plan.KConn hOK ⟨fl, hflk⟩ (Plan.keptAlpha M (facePlan M l U fwd bwd.length) ⟨fl, hflk⟩) :=
      Plan.KConn.alpha ⟨fl, hflk⟩
    exact hαfl.symm.trans (hchain.symm.trans hα_fh)

theorem planar_kept (hOK : (facePlan M l U fwd bwd.length).OK M) : (Plan.keptCM hOK).IsPlanar := by
  obtain ⟨fh, hfh⟩ : ∃ fh, fwd.head? = some fh := ⟨_, List.head?_eq_head hh.fwd_ne⟩
  have hne : Nonempty (Plan.Kept M (facePlan M l U fwd bwd.length)) :=
    ⟨⟨fh, hh.fwd_kept fh (List.mem_of_mem_head? hfh)⟩⟩
  have hle := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected (Plan.keptCM hOK)
    (hh.isConnected_kept hOK)
  exact ⟨hh.isConnected_kept hOK, le_antisymm hle (hh.eulerChar_ge hOK)⟩

end FaceHyp



end QMap

end BipolarBusemann

end
