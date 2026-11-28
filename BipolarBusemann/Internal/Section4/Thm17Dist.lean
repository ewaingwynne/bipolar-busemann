module

public import Mathlib
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# `thm_1_7_iii`: the distance step along one edge (packet III, S17.4)

For an edge `a ⟶ b` of a quiver and a vertex `w` with finite distances `XDP(b, w) = m` and `XDP(a, w) = n`:
in the LDP case `m + 1 ≤ n`, in the SDP case `n ≤ m + 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- **S17.4, distance step.**  Along one edge `a ⟶ b`: `LDP(a, w) ≥ 1 + LDP(b, w)` and `SDP(a, w) ≤ 1 + SDP(b, w)`. -/
theorem t17_dist_edge {V : Type*} [Quiver V] (X : XDPKind) {a b w : V} (e : a ⟶ b) {m n : ℕ}
    (hm : XDPKind.dist (V := V) X b w = (((m : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hn : XDPKind.dist (V := V) X a w = (((n : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    (X = XDPKind.ldp → m + 1 ≤ n) ∧ (X = XDPKind.sdp → n ≤ m + 1) := by
  cases X with
  | ldp =>
    refine ⟨fun _ => ?_, fun h => (by cases h)⟩
    have hm' : DirectedDistances.ldp b w = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := hm
    have hn' : DirectedDistances.ldp a w = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := hn
    rcases DirectedDistances.ldp_trichotomy b w with h | ⟨-, -, p, hp, -⟩ | ⟨-, h⟩
    · rw [h.2] at hm'; exact absurd hm' (by simp)
    · have hpm : p.length = m := by
        rw [hm'] at hp
        exact_mod_cast hp.symm
      have := DirectedDistances.length_le_ldp (e.toPath.comp p)
      rw [hn', Quiver.Path.length_comp, Quiver.Hom.toPath, Quiver.Path.length_cons,
        Quiver.Path.length_nil, hpm] at this
      have h2 : 0 + 1 + m ≤ n := by exact_mod_cast this
      omega
    · rw [h] at hm'
      exact absurd hm' (by simp only [← WithBot.coe_top, WithBot.coe_inj]; exact (ENat.natCast_ne_top m).symm)
  | sdp =>
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hm' : DirectedDistances.sdp b w = (m : ℕ∞) := by
      have : ((DirectedDistances.sdp b w : ℕ∞) : WithBot ℕ∞) = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := hm
      exact_mod_cast this
    have hn' : DirectedDistances.sdp a w = (n : ℕ∞) := by
      have : ((DirectedDistances.sdp a w : ℕ∞) : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := hn
      exact_mod_cast this
    have hr : Quiver.Reachable b w := by
      by_contra hr
      rw [DirectedDistances.sdp_eq_top_iff_not_reachable.mpr hr] at hm'
      exact absurd hm' (by simp)
    obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hr
    have := DirectedDistances.sdp_le_length (e.toPath.comp p)
    rw [hn', Quiver.Path.length_comp, Quiver.Hom.toPath, Quiver.Path.length_cons,
      Quiver.Path.length_nil] at this
    have hpm : p.length = m := by rw [hm'] at hp; exact_mod_cast hp
    rw [hpm] at this
    have h2 : n ≤ 0 + 1 + m := by exact_mod_cast this
    omega

end BipolarBusemann.Internal.Section4

end
