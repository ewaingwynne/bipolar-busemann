module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotPerm
public import BipolarBusemann.Internal.Section4.PlaneRotCorner
public import BipolarBusemann.Internal.Infinite.LocalOut
public import BipolarBusemann.Frozen.KMSW.KState_rotIter_opt

/-!
# The first-return rotation clause for the stage embedding (packet BH3)

For `EmbV s S π ψ` (the stage `s` of a start `n` embeds in the stage `S` of an earlier start), the first return
of the rotation of `S`, started at the image `pD π d` of a dart of `s`, to the set of images of darts of `s`, is
the image of `rot_s d`.  At darts that are not on the outer cycle of `s` this is the transport of the local
structure (`leftNb_transport`).  At the (at most two per vertex) outer-cycle darts it is the permutation
argument `arrange_firstRet`: the images of the darts at a vertex form chains in the rotation cycle of `S`,
joined through the gaps at the outer corners of `s`; the cycle cannot re-order two chains.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rotIter_eq_pow_bh3 {s : KState} (hs : Good s) (n : ℕ) (d : Fin (2 * s.E.length)) :
    s.rotIter? n d.1 = some (((kmapCM s hs).rot ^ n) d).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [KState.rotIter?, ih, Option.bind_some]
    rw [leftNb_eq_rot hs, pow_succ', Equiv.Perm.mul_apply]

/-- The first return of the rotation of `S` to the images of the darts of `s`, at an image dart. -/
theorem EmbV.rot_firstRet {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (h : EmbV s S π ψ) {d : ℕ} (hd : d < 2 * s.E.length) :
    ∃ m, 0 < m ∧ S.rotIter? m (pD π d) = (s.leftNb d).map (pD π) ∧
      ∀ j, 0 < j → j < m → ∀ z, S.rotIter? j (pD π d) = some z →
        ∀ w, w < 2 * s.E.length → z ≠ pD π w := by
  classical
  have hL : Loc s S π ψ := h.emb.loc
  have hw := hs.inv.wf
  let ι : Fin (2 * s.E.length) → Fin (2 * S.E.length) := fun x => ⟨pD π x.1, pD_lt h.emb.lt x.2⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    have h1 : pD π x.1 = pD π y.1 := congrArg Fin.val hxy
    have h2 := pD_mod π x.1
    have h3 := pD_mod π y.1
    have h4 : π (x.1 / 2) = π (y.1 / 2) := by
      rw [← pD_div π x.1, ← pD_div π y.1, h1]
    have h5 := h.einj _ _ (by have := x.2; omega) (by have := y.2; omega) h4
    apply Fin.ext
    rw [h1] at h2
    omega
  have hvt : ∀ x : Fin (2 * s.E.length), S.vt (ι x).1 = ψ (s.vt x.1) := fun x => vt_pD hL x.2
  have hvlt : ∀ x : Fin (2 * s.E.length), s.vt x.1 < s.nv := by
    intro x
    unfold vt
    split_ifs
    · exact (hw.edge_lt (by have := x.2; omega)).1
    · exact (hw.edge_lt (by have := x.2; omega)).2
  have hH1 : ∀ x, x ∉ {b : Fin (2 * s.E.length) | b.1 ∈ s.outerCycle} →
      (kmapCM S hS).rot (ι x) = ι ((kmapCM s hs).rot x) := by
    intro x hx
    have hno : x.1 ∉ s.outerCycle := hx
    have h1 := leftNb_transport hs hS hL x.2 hno
    have e1 := leftNb_eq_rot hs x
    have e2 := leftNb_eq_rot hS (ι x)
    rw [e1] at h1
    change S.leftNb (pD π x.1) = _ at e2
    rw [e2] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact Fin.ext h1
  have hH2 : ∀ x y, (kmapCM S hS).rot.SameCycle (ι x) (ι y) ↔ (kmapCM s hs).rot.SameCycle x y := by
    intro x y
    rw [← Good.vt_eq_iff hS, ← Good.vt_eq_iff hs, hvt, hvt]
    constructor
    · exact fun hxy => h.inj _ _ (hvlt x) (hvlt y) hxy
    · exact fun hxy => by rw [hxy]
  have hH3 : ∀ b₁ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ s.outerCycle},
      ∀ b₂ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ s.outerCycle},
      ∀ b₃ ∈ {b : Fin (2 * s.E.length) | b.1 ∈ s.outerCycle},
      (kmapCM s hs).rot.SameCycle b₁ b₂ → (kmapCM s hs).rot.SameCycle b₁ b₃ →
      b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by
    intro b₁ h₁ b₂ h₂ b₃ h₃ s12 s13
    have e2 := Good.vt_sameCycle hs s12
    have e3 := Good.vt_sameCycle hs s13
    rcases outer_three_bh3 hs hq h₁ h₂ h₃ e2 e3 with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  obtain ⟨m, hm0, hmeq, hmin⟩ := Internal.Section4.arrange_firstRet (kmapCM S hS).rot (kmapCM s hs).rot ι hι _ hH1 hH2 hH3
    ⟨d, hd⟩
  refine ⟨m, hm0, ?_, ?_⟩
  · have e1 := rotIter_eq_pow_bh3 hS m (ι ⟨d, hd⟩)
    have e2 := leftNb_eq_rot hs ⟨d, hd⟩
    change S.rotIter? m (pD π d) = _
    change S.rotIter? m (ι ⟨d, hd⟩).1 = _ at e1
    rw [e1, hmeq, e2]
    rfl
  · intro j hj hjm z hz w hw hzw
    have e1 := rotIter_eq_pow_bh3 hS j (ι ⟨d, hd⟩)
    change S.rotIter? j (pD π d) = some z at hz
    change S.rotIter? j (ι ⟨d, hd⟩).1 = _ at e1
    rw [hz] at e1
    have hz' := Option.some.inj e1
    exact hmin j hj hjm ⟨⟨w, hw⟩, Fin.ext (by rw [← hz']; exact hzw.symm)⟩

end KState

end BipolarBusemann

end
