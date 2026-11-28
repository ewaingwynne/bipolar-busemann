module

public import Mathlib
public import BipolarBusemann.Internal.Transport.PartIsoBall
public import BipolarBusemann.Internal.Transport.MirrorBall
public import BipolarBusemann.Internal.Mirror.Local
public import BipolarBusemann.Internal.LocalLimit.BallExhaust
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Internal.Boundary.TimesEmb
public import BipolarBusemann.Frozen.Infinite.planeEdgeTime

/-!
# Window partial isomorphisms for the mirror transport (packet LL-T4c1, part 1)

* `dartLab`, `winRF`: the label `(t, σ)` of a dart of the window map `winRF ξ K` (the map `m_{-K,K}` of the
  plane sequence `ξ`, rooted at the tail dart of `λ_0`);
* `partIso_of_loc`: a local embedding of stages is a `PartIso` of the flagged rotation systems (the proof of
  `ballCls_kRF_eq_of_loc`, packaged);
* `locDart_mem_reach`: the embedding maps `Reach` into `Reach` (no interiority needed);
* `WinEmb`, `exists_winEmb`: the compatibility of windows `K ≤ K1` (radii, reaches and labels);
* `exists_window_partIso`: for two plane sequences with mirror balls, a `PartIso` between the mirrored window
  maps.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The label `(t, σ)` of the dart `d` of the stage map `m_{a,a+k}`: the time `t` of its edge and
`σ = true` for the reverse dart. -/
def dartLab (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (d : ℕ) : Option (ℤ × Bool) :=
  (planeEdgeTime ξ a k (d / 2)).map fun t => (t, d % 2 == 1)

/-- The window map `m_{-K,K}` of `ξ` as a rooted flagged rotation system, rooted at the dart of `λ_0`. -/
abbrev winRF (ξ : ℤ → Step) (K : ℕ) :=
  kRF (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)
    (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega))

/-- **A local embedding of stages is a partial isomorphism** of the radius-`r` balls, as soon as all darts
of `Reach r` are interior. -/
theorem partIso_of_loc {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ}
    (h : Loc s S π ψ) (hinj : InjPres s π) (r0 : Fin (2 * s.E.length))
    (r0' : Fin (2 * S.E.length)) (hroot : r0'.1 = pD π r0.1) (r : ℕ)
    (hint : ∀ d ∈ (kRF s hs r0).Reach r, IntV s (s.vt d.1)) :
    PartIso (kRF s hs r0) (kRF S hS r0') r (locDart h) := by
  have hpres : ∀ {d : Fin (2 * s.E.length)}, d ∈ (kRF s hs r0).Keep r →
      (s.edge (d.1 / 2)).missing = false := fun hd => keep_present hs r0 r hint hd
  have hdiv : ∀ d : Fin (2 * s.E.length), (pD π d.1) / 2 = π (d.1 / 2) := fun d => pD_div π d.1
  refine ⟨?_, ?_, ?_, ?_, ?_, Fin.ext hroot.symm⟩
  · intro d1 hd1 d2 hd2 heq
    have h1 : pD π d1.1 = pD π d2.1 := congrArg Fin.val heq
    have e1 : (s.edge (d1.1 / 2)).missing = false := hpres hd1
    have e2 : (s.edge (d2.1 / 2)).missing = false := hpres hd2
    have h3 := pD_mod π d1.1
    have h4 := pD_mod π d2.1
    have h5 : π (d1.1 / 2) = π (d2.1 / 2) := by rw [← pD_div π d1.1, ← pD_div π d2.1, h1]
    have h6 := hinj _ _ (by have := d1.2; omega) (by have := d2.2; omega) e1 e2 h5
    apply Fin.ext
    rw [h1] at h3
    omega
  · intro d hd
    have hno := (hint d hd).not_outer rfl
    have := leftNb_transport hs hS h d.2 hno
    have e1 := kRF_leftNb hs r0 d
    have e2 : S.leftNb (pD π d.1) = some ((kRF S hS r0').rot (locDart h d)).1 :=
      kRF_leftNb hS r0' (locDart h d)
    rw [e1] at this
    simp only [Option.map_some] at this
    rw [e2] at this
    exact Fin.ext (Option.some.inj this).symm
  · intro d _
    exact Fin.ext (by show pD π (d.1 ^^^ 1) = pD π d.1 ^^^ 1; exact pD_xor1 π d.1)
  · intro d hd
    show (S.edge (pD π d.1 / 2)).missing = (s.edge (d.1 / 2)).missing
    rw [hdiv d, hpres hd]
    exact h.pres _ (by have := d.2; omega) (hpres hd)
  · intro d hd
    have hm := hpres hd
    have hm' : (S.edge (π (d.1 / 2))).missing = false := h.pres _ (by have := d.2; omega) hm
    show decide (pD π d.1 % 2 = 0 ∧ (S.edge (pD π d.1 / 2)).missing = false) =
      decide (d.1 % 2 = 0 ∧ (s.edge (d.1 / 2)).missing = false)
    rw [pD_mod, hdiv d, hm, hm']

/-- Two darts of a good state lie on one rotation orbit of `kRF` iff they have the same vertex id. -/
theorem kRF_sameCycle_iff {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    (x y : Fin (2 * s.E.length)) : (kRF s hs r0).rot.SameCycle x y ↔ s.vt x.1 = s.vt y.1 :=
  (Good.vt_eq_iff hs).symm

/-- **The embedding maps `Reach` into `Reach`**: no interiority is needed, since the vertex ids are
transported by `ψ` and `Reach` is read on vertices. -/
theorem locDart_mem_reach {s S : KState} (hs : Good s) (hS : Good S) {π ψ : ℕ → ℕ}
    (h : Loc s S π ψ) (r0 : Fin (2 * s.E.length)) (r0' : Fin (2 * S.E.length))
    (hroot : r0'.1 = pD π r0.1) :
    ∀ (j : ℕ) {d : Fin (2 * s.E.length)}, d ∈ (kRF s hs r0).Reach j →
      locDart h d ∈ (kRF S hS r0').Reach j := by
  intro j
  induction j with
  | zero =>
    intro d hd
    change (kRF S hS r0').rot.SameCycle (kRF S hS r0').root (locDart h d)
    change (kRF s hs r0).rot.SameCycle (kRF s hs r0).root d at hd
    rw [kRF_sameCycle_iff] at hd ⊢
    show S.vt r0'.1 = S.vt (pD π d.1)
    rw [vt_pD h d.2, hroot, vt_pD h r0.2]
    exact congrArg ψ hd
  | succ j ih =>
    intro d hd
    rcases hd with hd | ⟨e, he, hc⟩
    · exact Or.inl (ih hd)
    · refine Or.inr ⟨locDart h e, ih he, ?_⟩
      rw [kRF_sameCycle_iff] at hc ⊢
      have hc' : s.vt (e.1 ^^^ 1) = s.vt d.1 := hc
      show S.vt (pD π e.1 ^^^ 1) = S.vt (pD π d.1)
      rw [← pD_xor1, vt_pD h (xor1_lt e.2), vt_pD h d.2, hc']

/-- `K ≤ K1`: the window map `m_{-K,K}` embeds into `m_{-K1,K1}`, compatibly with radii, reaches and
labels. -/
structure WinEmb (ξ : ℤ → Step) (K K1 : ℕ)
    (ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage ξ (-(K1 : ℤ)) (2 * K1)).E.length)) : Prop where
  partIso : ∀ r, ξ ∈ GEv K r → PartIso (winRF ξ K) (winRF ξ K1) r ι
  reach : ∀ (r : ℕ) (d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)),
    d ∈ (winRF ξ K).Reach r → ι d ∈ (winRF ξ K1).Reach r
  label : ∀ (d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)) (l : ℤ × Bool),
    dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some l → dartLab ξ (-(K1 : ℤ)) (2 * K1) (ι d).1 = some l

/-- Non-vacuity, and the main compatibility fact: windows `K ≤ K1` are related by a `WinEmb`. -/
theorem exists_winEmb (ξ : ℤ → Step) {K K1 : ℕ} (hK : K ≤ K1) : ∃ ι, WinEmb ξ K K1 ι := by
  obtain ⟨π, ψ, hL, hinj, hlam⟩ := exists_loc_embed ξ (a := -(K : ℤ)) (a' := -(K1 : ℤ))
    (k := 2 * K) (k' := 2 * K1) (by omega) (by omega)
  have hroot : (rootFin (shiftSeq ξ (-(K1 : ℤ))) (2 * K1) K1 (by omega)).1 =
      pD π (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)).1 := by
    show 2 * lamId (shiftSeq ξ (-(K1 : ℤ))) K1 = pD π (2 * lamId (shiftSeq ξ (-(K : ℤ))) K)
    rw [pD_fwd, hlam K (by omega)]
    have e : ((-(K : ℤ)) - -(K1 : ℤ)).toNat + K = K1 := by omega
    rw [e]
  refine ⟨locDart hL, ?_, ?_, ?_⟩
  · intro r hG
    exact partIso_of_loc (good_stage ξ _ _) (good_stage ξ _ _) hL hinj _ _ hroot r
      ((GS_stage_iff ξ _ K r).2 hG)
  · intro r d hd
    exact locDart_mem_reach (good_stage ξ _ _) (good_stage ξ _ _) hL _ _ hroot r hd
  · intro d l hl
    unfold dartLab at hl ⊢
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨i, hi, rfl⟩ := exists_of_planeEdgeTime ht
    obtain ⟨hik, hlamid⟩ := edgeTime_some _ hi
    have h1 : (locDart hL d).1 / 2 =
        lamId (shiftSeq ξ (-(K1 : ℤ))) (((-(K : ℤ)) - -(K1 : ℤ)).toNat + i) := by
      show pD π d.1 / 2 = _
      rw [pD_div, ← hlam i hik, hlamid]
    have h2 : edgeTime (shiftSeq ξ (-(K1 : ℤ))) (2 * K1) ((locDart hL d).1 / 2) =
        some (((-(K : ℤ)) - -(K1 : ℤ)).toNat + i) := by
      rw [h1]; exact edgeTime_lamId _ (by omega)
    rw [planeEdgeTime_of_some h2]
    simp only [Option.map_some]
    have h3 : (locDart hL d).1 % 2 = d.1 % 2 := pD_mod π d.1
    rw [h3]
    congr 2
    omega

/-- **Window partial isomorphism.**  If `ξ` has the ball `x` and `η` the ball `x.mirror`, on the windows
`ξ ∈ GEv K r`, `η ∈ GEv K' r` the mirrored window map of `ξ` is partially isomorphic to that of `η`. -/
theorem exists_window_partIso {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {K K' r : ℕ} (hK : ξ ∈ GEv K r) (hK' : η ∈ GEv K' r) :
    ∃ ι, PartIso (winRF ξ K).mirror (winRF η K') r ι := by
  have e1 : x.ball r = ballCls (winRF ξ K) r :=
    (ballOfPlane_ball_eq ξ hK h1).trans (BS_stage_eq ξ (-(K : ℤ)) K r).symm
  have e2 : x.mirror.ball r = ballCls (winRF η K') r :=
    (ballOfPlane_ball_eq η hK' h2).trans (BS_stage_eq η (-(K' : ℤ)) K' r).symm
  refine exists_partIso_of_ballCls_eq ?_
  rw [← e2, LocalMap.ball_mirror, e1, ballCls_mirror]

end BipolarBusemann

end
