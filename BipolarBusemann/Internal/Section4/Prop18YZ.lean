module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18YMain

/-!
# Proposition 1.8, existence along `z_k` (packet B12a), part 4: conditional on the existence of the `z_k`

`ae_prop18_z_of_exists` is a CONDITIONAL helper (distinct name; not the anchor provider).  Its hypothesis
`hz` is the single missing planar input: almost surely every vertex `z_k` of the leftmost path `β_{-1}^V` of
`M_{0,∞}` from `x_{-1}` exists (that `leftOutHalf (shiftSeq ξ 0)` stabilises along it).  Under `hz`, almost
surely the `z_k` are vertices of `M̂_{τ_{-1},∞}` (Lemma 4.2 containment, `hatVtx_zVtx`), tails of active edges,
a Busemann function exists and is unique (QB1 transported by BR2+), `eastVtx` is admissible, and `busLimZ` is the
Busemann function.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver MeasureTheory BipolarBusemann.Internal.Quadrant

/-- A vertex `z_k` followed by an existing `z_{k+1}` is the tail of an active edge. -/
theorem zVtx_tail_of_succ {ζ : ℕ → Step} {k w w' : ℕ} (h : zVtx ζ k = some w)
    (h' : zVtx ζ (k + 1) = some w') : ∃ m : ℕ, w = endId ζ m false := by
  obtain ⟨v, hv, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v', hv', h1'⟩ := Option.bind_eq_some_iff.mp h'
  have : v = v' := Option.some.inj (hv.symm.trans hv')
  subst this
  simp only [leftVtxHalf] at h1'
  obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h1'
  obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp h2
  have huw : u = w := Option.some.inj (hu.symm.trans h1)
  subst huw
  obtain ⟨⟨m, hm⟩, htail⟩ := leftOutHalf_spec ζ he
  rw [← hm, edgeEnd_lamId] at htail
  exact ⟨m, (Option.some.inj htail).symm⟩

/-- Conditional on the existence of all `z_k`: the Busemann function along `z_k` exists and is `busLimZ`. -/
theorem ae_prop18_z_of_exists (W : Weights) (X : XDPKind)
    (hz : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, (zVtx (shiftSeq ξ 0) k).isSome) : ∀ᵐ ξ ∂W.lawZ,
    BusemannExistsAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) ∧
    BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => busLimZ X (shiftSeq ξ 0) k.1.toNat) := by
  filter_upwards [hz, ae_hatCtx W, cmpCtx_ae W, ae_tauK_isSome W, ae_east_admissible_tails W]
    with ξ hz hctx hcmp htau hadm
  obtain ⟨n, hn⟩ := htau (-1)
  have hx := hctx (-1) n hn
  have hc := hcmp (-1) n hn
  have hex : ∀ k : ℕ, ∃ w, zVtx (shiftSeq ξ 0) k = some w := fun k => Option.isSome_iff_exists.1 (hz k)
  let u : ℤ → HalfPlane (shiftSeq ξ 0) := fun k => hpOf (shiftSeq ξ 0) ((zVtx (shiftSeq ξ 0) k.toNat).getD 0)
  have hu : ∀ k : ℤ, zVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) := fun k => by
    obtain ⟨w, hw⟩ := hex k.toNat
    simp only [u, hw, Option.getD_some]
  have hhat : ∀ k : ℤ, HatVtx ξ n (hpNat (u k)) := fun k => hatVtx_zVtx hc hn (hu k)
  have htail : ∀ k : ℤ, ∃ m : ℕ, hpNat (u k) = endId (shiftSeq ξ 0) m false := fun k => by
    obtain ⟨w', hw'⟩ := hex (k.toNat + 1)
    exact zVtx_tail_of_succ (hu k) hw'
  have hB := busemannExists_of_hatVtx hx X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) u fun k _ => hhat k
  have hA : Admissible (Set.Ici (0 : ℤ)) u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) :=
    hadm _ u fun k _ => htail k
  refine ⟨⟨u, fun k _ => hu k, hB⟩, u, fun k _ => hu k, ?_⟩
  have := isBusemann_busAlong (e := eastVtx (shiftSeq ξ 0)) hA
    (let ⟨_, h2⟩ := hB; let ⟨U, hU, _⟩ := h2; ⟨U, hU⟩)
  convert this using 2
  rename_i k
  have h0 : zVtx (shiftSeq ξ 0) (0 : ℤ).toNat = some (hpNat (u 0)) := hu 0
  have hk := hu k.1
  simp only [busLimZ, hk, h0, Option.getD_some]
  rfl

end BipolarBusemann.Internal.Section4

end
