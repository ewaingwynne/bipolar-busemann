module
import BipolarBusemann.Internal.Quadrant.InfGeodFrame
import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic
import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic
open BipolarBusemann

theorem path_le {u v : ℕ} (p : Quiver.Path u v) : u ≤ v := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => exact ih.trans e.down.down

def arr (u v : ℕ) (h : u ≤ v) : (u ⟶ v) := ULift.up (PLift.up h)

theorem loops (u : ℕ) : ∀ n : ℕ, ∃ p : Quiver.Path u u, p.length = n
  | 0 => ⟨Quiver.Path.nil, rfl⟩
  | n + 1 => by
    obtain ⟨p, hp⟩ := loops u n
    exact ⟨p.cons (arr u u le_rfl), by simp [hp]⟩

theorem not_dist (X : XDPKind) (u v : ℕ) :
    X.dist u v ≠ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro h
  cases X
  · by_cases huv : u ≤ v
    · obtain ⟨p, hp⟩ := loops u 3
      have h3 := DirectedDistances.length_le_ldp (p.comp (Quiver.Path.nil.cons (arr u v huv)))
      have h' : DirectedDistances.ldp u v = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [h', Quiver.Path.length_comp, hp] at h3
      simp at h3
      exact absurd h3 (by decide)
    · have : DirectedDistances.ldp u v = ⊥ := by
        unfold DirectedDistances.ldp
        apply iSup_eq_bot.mpr
        intro p
        exact absurd (path_le p) huv
      have h' : DirectedDistances.ldp u v = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [this] at h'
      exact absurd h' (by simp)
  · by_cases huv : u ≤ v
    · have h1 : DirectedDistances.sdp u v ≤ 1 := by
        by_cases e : u = v
        · subst e
          calc DirectedDistances.sdp u u ≤ ((Quiver.Path.nil : Quiver.Path u u).length : ℕ∞) :=
                DirectedDistances.sdp_le_length _
            _ ≤ 1 := by simp
        · calc DirectedDistances.sdp u v
              ≤ (((Quiver.Path.nil.cons (arr u v huv) : Quiver.Path u v)).length : ℕ∞) :=
                DirectedDistances.sdp_le_length _
            _ ≤ 1 := by simp
      have h' : (DirectedDistances.sdp u v : WithBot ℕ∞) = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      have h'' : DirectedDistances.sdp u v = 2 := by exact_mod_cast h'
      rw [h''] at h1
      exact absurd h1 (by decide)
    · have : DirectedDistances.sdp u v = ⊤ := by
        unfold DirectedDistances.sdp
        apply iInf_eq_top.mpr
        intro p
        exact absurd (path_le p) huv
      have h' : (DirectedDistances.sdp u v : WithBot ℕ∞) = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [this] at h'
      have h2 : (⊤ : ℕ∞) = 2 := by exact_mod_cast h'
      exact absurd h2 (by decide)

theorem not_isInfGeodesic (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) :
    ¬ IsInfGeodesic X ζ x p := by
  intro h
  obtain ⟨u, v, -, -, hd⟩ := h.2.2 0 1 (by omega)
  exact not_dist X u v hd

theorem lemma_3_6_false (μ : MeasureTheory.Measure (ℕ → Step)) [NeZero μ] (xdp : XDPKind) (left : Bool) :
    ¬ ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p := by
  intro h
  have := h.exists
  obtain ⟨ζ, hζ⟩ := this
  obtain ⟨p, hp, -⟩ := hζ (0 : ℕ)
  exact not_isInfGeodesic xdp ζ 0 p hp.1
#print axioms lemma_3_6_false
