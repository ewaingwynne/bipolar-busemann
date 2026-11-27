module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RecoverStage
public import BipolarBusemann.Internal.LocalLimit.BallExhaust

/-!
# Face orbits are stable under the embedding of stages (packet LL-T3)

If a dart `x` of a stage `s` is not on the outer cycle, its whole `phi`-orbit is not on the outer cycle, and
an embedding `s ↪ S` (`Loc`) maps this orbit onto the `phi`-orbit of the image.  Hence the face orbit of the
image has length at most `orderOf (phiOf hs)`, independently of the larger stage `S`.  This gives the bound
`M` used for `Rule.readGood_of_orbits`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Transport

open KState Internal.LocalLimit.Ball

theorem phi_nonouter {s : KState} (hs : Good s) {x : Fin (2 * s.E.length)}
    (hx : x.1 ∉ s.outerCycle) : (phiOf hs x).1 ∉ s.outerCycle := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart hs x.2 hx
  have hcyc : faceCycle rl ∈ s.cycles := by
    simp only [cycles, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  have : (phiOf hs x).1 ∈ faceCycle rl := by
    rw [phiOf]
    exact CycPart.phiPerm_mem hs.perm hcyc x hdl
  exact outer_disjoint_face hs hrl this

/-- The dart map of an embedding, on `Fin`. -/
def embF {s S : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) (x : Fin (2 * s.E.length)) :
    Fin (2 * S.E.length) := ⟨pD π x.1, pD_lt h.lt x.2⟩

theorem phi_embF {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {x : Fin (2 * s.E.length)} (hx : x.1 ∉ s.outerCycle) :
    phiOf hS (embF h x) = embF h (phiOf hs x) := by
  obtain ⟨-, -, hphi, -⟩ := Loc.phi_transport hs hS h x.2 hx
  have h1 := phi?_eq hS (embF h x)
  have h2 := phi?_eq hs x
  have h3 : S.phi? (embF h x).1 = S.phi? (pD π x.1) := rfl
  rw [h3, hphi, h2] at h1
  simp only [Option.map_some] at h1
  exact Fin.ext (Option.some.inj h1).symm

theorem phi_iter_embF {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {x : Fin (2 * s.E.length)} (hx : x.1 ∉ s.outerCycle) (i : ℕ) :
    (⇑(phiOf hS))^[i] (embF h x) = embF h ((⇑(phiOf hs))^[i] x) ∧
      ((⇑(phiOf hs))^[i] x).1 ∉ s.outerCycle := by
  induction i with
  | zero => exact ⟨rfl, hx⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨?_, phi_nonouter hs ih.2⟩
    rw [ih.1]
    exact phi_embF hs hS h ih.2

/-- **Orbit bound.**  The `phi`-orbit of the image of a non-outer dart has at most `orderOf (phiOf hs)`
elements, listed by iterating `phi`. -/
theorem orbit_bound {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Loc s S π ψ)
    {x : Fin (2 * s.E.length)} (hx : x.1 ∉ s.outerCycle) {y : Fin (2 * S.E.length)}
    (hy : (phiOf hS).SameCycle (embF h x) y) :
    ∃ i < orderOf (phiOf hs), y = (⇑(phiOf hS))^[i] (embF h x) := by
  have hM : 0 < orderOf (phiOf hs) := orderOf_pos _
  obtain ⟨m, -, hm⟩ := hy.exists_pow_eq'
  have hper : Function.IsPeriodicPt (⇑(phiOf hS)) (orderOf (phiOf hs)) (embF h x) := by
    show (⇑(phiOf hS))^[orderOf (phiOf hs)] (embF h x) = embF h x
    rw [(phi_iter_embF hs hS h hx _).1]
    have : (⇑(phiOf hs))^[orderOf (phiOf hs)] x = x := by
      rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
    rw [this]
  refine ⟨m % orderOf (phiOf hs), Nat.mod_lt _ hM, ?_⟩
  rw [hper.iterate_mod_apply, ← hm, Equiv.Perm.iterate_eq_pow]

theorem root_not_outer (ξ : ℤ → Step) (K t : ℕ) (ht : t ≤ 2 * K)
    (hv : ∀ σ : Bool, IntV (winS ξ K) (endId (shiftSeq ξ (-(K : ℤ))) t σ)) :
    (rootK ξ K t).1 ∉ (winS ξ K).outerCycle ∧
      ((rootK ξ K t).1 ^^^ 1) ∉ (winS ξ K).outerCycle := by
  have hr : (rootK ξ K t).1 = 2 * lamId (shiftSeq ξ (-(K : ℤ))) t := by
    rw [rootK_eq ξ ht]; rfl
  constructor
  · apply (hv false).not_outer
    rw [hr]
    show (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).vt _ = _
    rw [vt_fwd, endId_eq_edge_ends (shiftSeq ξ (-(K : ℤ))) ht false]
    rfl
  · apply (hv true).not_outer
    rw [hr, xor1_even]
    show (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).vt _ = _
    rw [vt_bwd, endId_eq_edge_ends (shiftSeq ξ (-(K : ℤ))) ht true]
    rfl

theorem planeA_phiPerm (ξ : ℤ → Step) (K : ℕ) :
    (planeA ξ K).phiPerm = phiOf (good_stage ξ (-(K : ℤ)) (2 * K)) := by
  rw [← kmapCM_faceSucc]
  rfl

theorem planeA_edgeInv_val (ξ : ℤ → Step) (K : ℕ) (d : Fin (2 * (winS ξ K).E.length)) :
    ((planeA ξ K).edgeInv d).1 = d.1 ^^^ 1 := rfl

theorem embF_root {ξ : ℤ → Step} {K0 K : ℕ} (hK : K0 ≤ K) {π ψ : ℕ → ℕ}
    (h : Loc (winS ξ K0) (winS ξ K) π ψ)
    (hlam : ∀ t ≤ 2 * K0, π (lamId (shiftSeq ξ (-(K0 : ℤ))) t) =
      lamId (shiftSeq ξ (-(K : ℤ))) (((-(K0 : ℤ)) - -(K : ℤ)).toNat + t))
    {t : ℕ} (ht : t ≤ 2 * K0) : embF h (rootK ξ K0 t) = rootK ξ K (t + (K - K0)) := by
  apply Fin.ext
  have h1 : (rootK ξ K0 t).1 = 2 * lamId (shiftSeq ξ (-(K0 : ℤ))) t := by
    rw [rootK_eq ξ ht]; rfl
  have h2 : (rootK ξ K (t + (K - K0))).1 = 2 * lamId (shiftSeq ξ (-(K : ℤ))) (t + (K - K0)) := by
    rw [rootK_eq ξ (show t + (K - K0) ≤ 2 * K by omega)]; rfl
  show pD π (rootK ξ K0 t).1 = _
  rw [h1, h2, pD_fwd, hlam t ht]
  congr 2
  omega

theorem embF_edgeInv {ξ : ℤ → Step} {K0 K : ℕ} {π ψ : ℕ → ℕ} (h : Loc (winS ξ K0) (winS ξ K) π ψ)
    (x : Fin (2 * (winS ξ K0).E.length)) :
    embF h ((planeA ξ K0).edgeInv x) = (planeA ξ K).edgeInv (embF h x) := by
  apply Fin.ext
  show pD π ((planeA ξ K0).edgeInv x).1 = ((planeA ξ K).edgeInv (embF h x)).1
  rw [planeA_edgeInv_val, planeA_edgeInv_val]
  exact pD_xor1 π x.1

/-- **Stability of the read sets.**  On `VertexExh`, there are `ρ` and `K₁` such that for every window
`K ≥ K₁` with an interior radius-`ρ` ball, everything read along the chain of `k` moves from `λ_0` lies
in the radius-`ρ` ball. -/
theorem readGood_stable {ξ : ℤ → Step} (hV : VertexExh ξ) (fw : Bool) (k : ℕ) :
    ∃ ρ K₁ : ℕ, k + 2 ≤ K₁ ∧ ∀ K, K₁ ≤ K → ξ ∈ GEv K ρ → ∀ i ≤ k,
      Rule.ReadGood (planeA ξ K) ρ (rootK ξ K (jf fw K i)) := by
  obtain ⟨K2, hK2⟩ := bounded_forall
    (P := fun i σ K => IntV (winS ξ K) (endId (shiftSeq ξ (-(K : ℤ))) (jf fw K i) σ))
    (fun i σ => by
      cases fw
      · obtain ⟨K₀, hK₀⟩ := hV.large (-(i : ℤ)) σ
        refine ⟨max K₀ i, fun K hK => ?_⟩
        have := hK₀ K (le_trans (le_max_left _ _) hK)
        have hi : i ≤ K := le_trans (le_max_right _ _) hK
        have e : (-(i : ℤ) + K).toNat = jf false K i := by simp [jf]; omega
        rw [e] at this
        exact this
      · obtain ⟨K₀, hK₀⟩ := hV.large (i : ℤ) σ
        refine ⟨K₀, fun K hK => ?_⟩
        have := hK₀ K hK
        have e : ((i : ℤ) + K).toNat = jf true K i := by simp [jf]; omega
        rw [e] at this
        exact this) k
  set K0 := max K2 (k + 2) with hK0
  set M := orderOf (phiOf (good_stage ξ (-(K0 : ℤ)) (2 * K0))) with hM
  refine ⟨(k + 1) * (M + 2), K0, le_max_right _ _, fun K hK hG i hi => ?_⟩
  have hKk : k + 2 ≤ K := le_trans (le_max_right _ _) hK
  have hGS := planeA_GS_iff ξ K _ hG
  obtain ⟨π, ψ, hL, -, hlam⟩ := exists_loc_embed ξ (a := -(K0 : ℤ)) (a' := -(K : ℤ))
    (k := 2 * K0) (k' := 2 * K) (by omega) (by omega)
  have hG0 := good_stage ξ (-(K0 : ℤ)) (2 * K0)
  have hGK := good_stage ξ (-(K : ℤ)) (2 * K)
  have orb : ∀ i ≤ k,
      (∀ y, (planeA ξ K).phiPerm.SameCycle ((planeA ξ K).edgeInv (rootK ξ K (jf fw K i))) y →
        ∃ j < M, y = (⇑(planeA ξ K).phiPerm)^[j] ((planeA ξ K).edgeInv (rootK ξ K (jf fw K i)))) ∧
      (∀ y, (planeA ξ K).phiPerm.SameCycle (rootK ξ K (jf fw K i)) y →
        ∃ j < M, y = (⇑(planeA ξ K).phiPerm)^[j] (rootK ξ K (jf fw K i))) := by
    intro i hi
    have ht : jf fw K0 i ≤ 2 * K0 := by cases fw <;> simp [jf] <;> omega
    have hv : ∀ σ, IntV (winS ξ K0) (endId (shiftSeq ξ (-(K0 : ℤ))) (jf fw K0 i) σ) :=
      fun σ => hK2 i hi σ K0 (le_max_left _ _)
    obtain ⟨hx1, hx2⟩ := root_not_outer ξ K0 _ ht hv
    have hd : embF hL (rootK ξ K0 (jf fw K0 i)) = rootK ξ K (jf fw K i) := by
      rw [embF_root hK hL hlam ht]
      congr 1
      cases fw <;> simp [jf] <;> omega
    rw [planeA_phiPerm]
    constructor
    · intro y hy
      have e := embF_edgeInv hL (rootK ξ K0 (jf fw K0 i))
      rw [hd] at e
      rw [← e] at hy ⊢
      exact orbit_bound hG0 hGK hL (x := (planeA ξ K0).edgeInv (rootK ξ K0 (jf fw K0 i)))
        (by rw [planeA_edgeInv_val]; exact hx2) hy
    · intro y hy
      rw [← hd] at hy ⊢
      exact orbit_bound hG0 hGK hL hx1 hy
  have hreach : ∀ i ≤ k, Rule.iter fw (planeA ξ K) i = some (rootK ξ K (jf fw K i)) ∧
      rootK ξ K (jf fw K i) ∈ (planeA ξ K).Reach (i * (M + 2)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hj : jf fw K 0 = K := by cases fw <;> simp [jf]
      rw [hj]
      exact ⟨rfl, root_mem_Reach (planeA ξ K) _⟩
    | succ i ih =>
      intro hik
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hrg : Rule.ReadGood (planeA ξ K) ((i + 1) * (M + 2)) (rootK ξ K (jf fw K i)) := by
        have := Rule.readGood_of_orbits (planeA ξ K) h2 (orb i (by omega)).1 (orb i (by omega)).2
        have e : i * (M + 2) + M + 2 = (i + 1) * (M + 2) := by ring
        rwa [e] at this
      have hrg' := hrg.mono (show (i + 1) * (M + 2) ≤ (k + 1) * (M + 2) from
        Nat.mul_le_mul_right _ (by omega))
      have hmv := mv_core hGS (show i < k by omega) hKk fw hrg'
      refine ⟨?_, ?_⟩
      · show (Rule.iter fw (planeA ξ K) i).bind _ = _
        rw [h1]
        exact hmv
      · rcases Rule.mvOf_mem fw _ hmv with hv | ⟨x, hx, hxe⟩
        · exact (hrg _ hv).1
        · rw [hxe]; exact (hrg x hx).2
  have h2 := (hreach i hi).2
  have hrg : Rule.ReadGood (planeA ξ K) ((i + 1) * (M + 2)) (rootK ξ K (jf fw K i)) := by
    have := Rule.readGood_of_orbits (planeA ξ K) h2 (orb i hi).1 (orb i hi).2
    have e : i * (M + 2) + M + 2 = (i + 1) * (M + 2) := by ring
    rwa [e] at this
  exact hrg.mono (Nat.mul_le_mul_right _ (by omega))

end Transport

end BipolarBusemann

end
