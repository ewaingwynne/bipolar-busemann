module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma48Det
public import BipolarBusemann.Internal.Section4.CoalMainY

/-!
# Lemma 4.8 (packet B8b)

Almost surely, every Busemann function `U` along `{x_k}` (resp. `Y` along `{y_k}`) has
`U(k) - U(k-1) = θ_k - θ_k^-` (resp. `Y(k) - Y(k-1) = θ - θ^-`), where `(θ_k^-, θ_k)` is the pair of
coalescence numbers of the q-most geodesics from the two vertices.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

/-- **Lemma 4.8 for `x_k`.** -/
theorem ae_lemma48_x (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, ∃ θ : ℕ × ℕ, thetaX left X (shiftSeq ξ 0) k = some θ ∧
        U k - U (k - 1) = (θ.2 : ℤ) - θ.1 := by
  filter_upwards [ae_thetaX_spec W X left, ae_qgeod_coalesce W X left, ae_existsUnique_xk W X left,
    ae_tauK_isSome W] with ξ hspec hco hex htau U ⟨u, hu, hU⟩ k
  obtain ⟨n0, hn0⟩ := htau 0
  obtain ⟨x0, hx0, -⟩ := tauK_spec hn0
  obtain ⟨p0, hp0, -⟩ := hex 0 x0 hx0
  have hq : ∀ l ∈ (Set.univ : Set ℤ), ∃ (q : ℕ → ℕ) (a b : ℕ),
      IsInfGeodesic X (shiftSeq ξ 0) (hpNat (u l)) q ∧ ∀ t, p0 (t + a) = q (t + b) := by
    intro l _
    obtain ⟨q, hq, -⟩ := hex l (hpNat (u l)) (hu l (Set.mem_univ l))
    obtain ⟨a, b, hab⟩ := hco 0 l x0 _ p0 q hx0 (hu l (Set.mem_univ l)) hp0 hq
    exact ⟨q, a, b, hq.1, hab⟩
  obtain ⟨x, x', p, q, θ, hx, hx', hp, hq', hθ, hθ1, -⟩ := hspec k
  have e1 : x = hpNat (u (k - 1)) :=
    Option.some.inj (hx.symm.trans (hu (k - 1) (Set.mem_univ _)))
  have e2 : x' = hpNat (u k) := Option.some.inj (hx'.symm.trans (hu k (Set.mem_univ _)))
  subst e1; subst e2
  refine ⟨θ, hθ, ?_⟩
  obtain ⟨a, b, hab⟩ := hco 0 (k - 1) x0 _ p0 p hx0 hx hp0 hp
  exact busemann_diff_of_coalesce (k := ⟨k - 1, Set.mem_univ _⟩) (k' := ⟨k, Set.mem_univ _⟩) hU
    hp0.1 hq hp.1 hq'.1 ⟨a, b, hab⟩ hθ1

/-- **Lemma 4.8 for `y_k`.** -/
theorem ae_lemma48_y (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℕ → ℤ,
      BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y k.1.toNat) →
      ∀ k : ℕ, 1 ≤ k → ∃ (p q : ℕ → ℕ) (θ : ℕ × ℕ),
        qGeodY left X (shiftSeq ξ 0) (k - 1) = some p ∧ qGeodY left X (shiftSeq ξ 0) k = some q ∧
        coalescence? p q = some θ ∧ Y k - Y (k - 1) = (θ.2 : ℤ) - θ.1 := by
  filter_upwards [ae_thetaY_spec W X left, ae_qgeodY_coalesce W X left, ae_existsUnique_yk W X left,
    ae_y_vtx W] with ξ hspec hco hex hy Y ⟨u, hu, hU⟩ k hk
  obtain ⟨-, hv⟩ := hy
  obtain ⟨y0, hy0, -⟩ := hv 0
  obtain ⟨p0, hp0, -⟩ := hex 0 y0 hy0
  have hu' : ∀ l : ℤ, 0 ≤ l → yVtx (shiftSeq ξ 0) l.toNat = some (hpNat (u l)) :=
    fun l hl => hu l (Set.mem_Ici.2 hl)
  have hq : ∀ l ∈ (Set.Ici (0 : ℤ)), ∃ (q : ℕ → ℕ) (a b : ℕ),
      IsInfGeodesic X (shiftSeq ξ 0) (hpNat (u l)) q ∧ ∀ t, p0 (t + a) = q (t + b) := by
    intro l hl
    obtain ⟨q, hq, -⟩ := hex l.toNat (hpNat (u l)) (hu' l hl)
    obtain ⟨a, b, hab⟩ := hco 0 l.toNat y0 _ p0 q hy0 (hu' l hl) hp0 hq
    exact ⟨q, a, b, hq.1, hab⟩
  obtain ⟨p, q, θ, hp, hq', hθ⟩ := hspec k hk
  refine ⟨p, q, θ, hp, hq', hθ, ?_⟩
  obtain ⟨h1, -⟩ := coalescence_spec hθ
  have hk1 : ((k - 1 : ℕ) : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  have hk0 : ((k : ℕ) : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  have u1 := hu' ((k - 1 : ℕ) : ℤ) hk1
  have u2 := hu' ((k : ℕ) : ℤ) hk0
  simp only [Int.toNat_natCast] at u1 u2
  have hp1 := (qGeodFrom_spec (by
    unfold qGeodY at hp; rwa [u1, Option.bind_some] at hp)).1
  have hq1 := (qGeodFrom_spec (by
    unfold qGeodY at hq'; rwa [u2, Option.bind_some] at hq')).1
  obtain ⟨a, b, hab⟩ := hco 0 (k - 1) y0 _ p0 p hy0 u1 hp0 hp1
  have := busemann_diff_of_coalesce (k := ⟨((k - 1 : ℕ) : ℤ), hk1⟩) (k' := ⟨((k : ℕ) : ℤ), hk0⟩)
    hU hp0.1 hq hp1.1 hq1.1 ⟨a, b, hab⟩ h1
  simpa only [Int.toNat_natCast] using this

end BipolarBusemann.Internal.Section4

end
