module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18YVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 1.8, existence along `y_k` (packet B12a), part 3: assembly

Almost surely, with `ζ = shiftSeq ξ 0` and `u k = y_{k.toNat}`: the vertices `y_k` exist (Lemma 4.13 Property 2),
lie in `M̂_{0,∞}` (Lemma 4.2 containment), a Busemann function exists and is unique (`busemannExists_of_hatVtx`,
QB1 transported by BR2+), the right boundary `eastVtx` is an admissible sequence (non-vacuity, F2), and the
explicit measurable functional `busLimY` is the Busemann function.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver MeasureTheory BipolarBusemann.Internal.Quadrant

theorem ae_prop18_y (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ,
    BusemannExistsAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) ∧
    BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => busLimY X (shiftSeq ξ 0) k.1.toNat) := by
  filter_upwards [ae_y_vtx W, ae_east_admissible_tails W] with ξ hy hadm
  obtain ⟨hx, hv⟩ := hy
  let u : ℤ → HalfPlane (shiftSeq ξ 0) := fun k => hpOf (shiftSeq ξ 0) ((yVtx (shiftSeq ξ 0) k.toNat).getD 0)
  have hu : ∀ k : ℤ, yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) := fun k => by
    obtain ⟨w, hw, -, -⟩ := hv k.toNat
    simp only [u, hw, Option.getD_some]
  have hex := busemannExists_of_hatVtx hx X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) u fun k _ => by
    obtain ⟨w, hw, hh, -⟩ := hv k.toNat
    have := (hu k).symm.trans hw
    rw [Option.some.inj this]; exact hh
  have hA : Admissible (Set.Ici (0 : ℤ)) u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) :=
    hadm _ u fun k _ => by
      obtain ⟨w, hw, -, m, hm⟩ := hv k.toNat
      have := (hu k).symm.trans hw
      exact ⟨m, by rw [Option.some.inj this]; exact hm⟩
  refine ⟨⟨u, fun k _ => hu k, hex⟩, u, fun k _ => hu k, ?_⟩
  have := isBusemann_busAlong (e := eastVtx (shiftSeq ξ 0)) hA
    (let ⟨_, h2⟩ := hex; let ⟨U, hU, _⟩ := h2; ⟨U, hU⟩)
  convert this using 2
  rename_i k
  have h0 : yVtx (shiftSeq ξ 0) (0 : ℤ).toNat = some (hpNat (u 0)) := hu 0
  have hk := hu k.1
  simp only [busLimY, hk, h0, Option.getD_some]
  rfl

end BipolarBusemann.Internal.Section4

end
