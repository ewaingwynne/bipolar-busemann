module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm16Core
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# `thm_1_6`: assembly (packet B7, S16.4-S16.7)

Almost surely, with `ζ = shiftSeq ξ 0` and `u k = x_k`:

* `ae_isBusemann_exists`: `IsBusemann` has a solution (S16.3, `ae_busemann_const`; non-vacuous because the admissible
  sequence `eastVtx` exists, S16.5, `ae_east_admissible`);
* `ae_busemannExistsAlong`: conjunct 1 (S16.6);
* `ae_busemannAlong_busLim`: conjunct 2 (S16.7): the explicit measurable functional `busLim` of QB2 is the Busemann function
  (`busAlong_eq_of_isBusemann`: uniqueness given the admissible sequence `eastVtx`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- The family `x_k` as vertices of `HalfPlane ζ`. -/
def xkVtx (ζ : ℕ → Step) (k : ℤ) : HalfPlane ζ := hpOf ζ ((xk ζ k).getD 0)

theorem xk_xkVtx {ζ : ℕ → Step} (h : ∀ k : ℤ, ∃ v, xk ζ k = some v) (k : ℤ) :
    xk ζ k = some (hpNat (xkVtx ζ k)) := by
  obtain ⟨v, hv⟩ := h k
  simp only [xkVtx, hv, Option.getD_some]

/-- **S16.4, existence (non-vacuity).**  There is a Busemann function of `u`, given one admissible sequence. -/
theorem exists_isBusemann {ζ : ℕ → Step} (X : XDPKind) (u : ℤ → HalfPlane ζ)
    (hconst : ∀ k k' : ℤ, ∃ c : ℤ, ∀ w : ℕ+ → HalfPlane ζ, Admissible Set.univ u w →
      ∀ᶠ j in atTop, ∃ m n : ℕ,
        XDPKind.fin? (V := HalfPlane ζ) X (u k') (w j) = some m ∧
        XDPKind.fin? (V := HalfPlane ζ) X (u k) (w j) = some n ∧ (m : ℤ) - n = c)
    {w₀ : ℕ+ → HalfPlane ζ} (hw₀ : Admissible Set.univ u w₀) :
    ∃ U : ↥(Set.univ : Set ℤ) → ℤ, IsBusemann (V := HalfPlane ζ) X Set.univ (Set.mem_univ 0) u U := by
  choose c hc using fun k' : ℤ => hconst 0 k'
  refine ⟨fun k => c k.1, ?_, fun w hw k k' => ?_⟩
  · show c 0 = 0
    obtain ⟨j, m, n, hm, hn, hmn⟩ := (hc 0 w₀ hw₀).exists
    rw [hm] at hn
    have := Option.some.inj hn
    omega
  · filter_upwards [hc k.1 w hw, hc k'.1 w hw] with j ⟨m, n, hm, hn, hmn⟩ ⟨m', n', hm', hn', hmn'⟩
    rw [hn] at hn'
    have := Option.some.inj hn'
    refine ⟨m', m, hm', hm, ?_⟩
    show c k'.1 - c k.1 = _
    omega

/-- **S16.4, uniqueness.**  Two Busemann functions of `u` agree, given one admissible sequence. -/
theorem isBusemann_unique {ζ : ℕ → Step} {X : XDPKind} {u : ℤ → HalfPlane ζ} {w : ℕ+ → HalfPlane ζ}
    (hw : Admissible Set.univ u w) {U U' : ↥(Set.univ : Set ℤ) → ℤ}
    (hU : IsBusemann (V := HalfPlane ζ) X Set.univ (Set.mem_univ 0) u U)
    (hU' : IsBusemann (V := HalfPlane ζ) X Set.univ (Set.mem_univ 0) u U') : U = U' :=
  qb_isBusemann_unique hw hU hU'

/-- **Conjunct 1 (S16.6) and conjunct 2 (S16.7)**, almost surely, for the explicit functional `busLim`. -/
theorem ae_thm16 (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ,
    BusemannExistsAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) ∧
    BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => busLim X (shiftSeq ξ 0) k.1) := by
  filter_upwards [lemma_4_3_exists W, ae_busemann_const W X, ae_east_admissible W] with ξ hex hconst hadm
  set u : ℤ → HalfPlane (shiftSeq ξ 0) := xkVtx (shiftSeq ξ 0) with hudef
  have hu : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := xk_xkVtx hex
  have hA := hadm u hu
  obtain ⟨U, hU⟩ := exists_isBusemann X u (hconst u hu) hA
  refine ⟨⟨u, fun k _ => hu k, ⟨_, hA⟩, U, hU, fun U' hU' => ?_⟩, u, fun k _ => hu k, ?_⟩
  · have hU'' : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) X Set.univ (Set.mem_univ 0) u U' := hU'
    exact (isBusemann_unique hA hU hU'').symm
  · have := isBusemann_busAlong (e := eastVtx (shiftSeq ξ 0)) hA ⟨U, hU⟩
    convert this using 2
    rename_i k
    simp only [busLim, hu k.1, hu 0, Option.getD_some]

end BipolarBusemann.Internal.Section4

end
