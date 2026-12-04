module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AChain2

/-!
# `h1`, Stage A: the downward assembly from a root on the shared path (packet H1-B)

`restrPartIso_glue_ulchain_root_flagged`: as `restrPartIso_glue_ulchain_flagged`, but the root dart is the forward dart
of the last shared edge `P[|P| - 1]` (for Stage A with `β_n(1) = λ'_0`: the root edge is the old active edge `λ_n`, the
last edge of `T.UL`).  Then `f₂` fixes the root dart for free (`RestrSpec.root`), and no hypothesis about the first return
from the root is needed: the fixed darts propagate down `P` by injectivity of the first return.  The case `|P| = 1`
is included.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

theorem restrPartIso_glue_ulchain_root_flagged {T S S' : KState} {D D' X X' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r R : ℕ} (P : List ℕ) (hP : 1 ≤ P.length)
    (hR : r + P.length + 1 ≤ R) (hPlt : ∀ e ∈ P, e < T.E.length)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ P)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ P))
    (hρ0 : ρ = 2 * P[P.length - 1]'(by omega)) (hρ0' : ρ' = 2 * P[P.length - 1]'(by omega))
    (hch : ∀ i (hi : i + 1 < P.length), StageNext S D (2 * P[i]'(by omega) + 1) (2 * P[i + 1]))
    (hch' : ∀ i (hi : i + 1 < P.length), StageNext S' D' (2 * P[i]'(by omega) + 1) (2 * P[i + 1]))
    (hanc : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ P ∧ T.vt s = T.vt d)
    (hflag : ∀ e, e < T.E.length → e ∉ P →
      ((e ∈ X' ∨ (S'.E[e]?.map ERec.missing) = some true) ↔ (e ∈ X ∨ (S.E[e]?.map ERec.missing) = some true))) :
    RestrPartIso r S S' ({e | e < T.E.length} ∪ D) X ({e | e < T.E.length} ∪ D') X' ρ ρ'
      (fun d => if d < 2 * T.E.length then d else f₂ d) := by
  classical
  have Sp := restrSpec_of_restrPartIso h₂
  have hρ : SideReachId S D X ρ 0 ρ := by
    obtain ⟨N0, -, A0, -, K0, -, -, -, -⟩ := h₂
    exact SideReachId.root K0
  have hle := G.le
  have hle' := G'.le
  have hPS : ∀ (i : ℕ) (hi : i < P.length), 2 * P[i] + 1 < 2 * S.E.length := fun i hi => by
    have := hPlt _ (List.getElem_mem hi); omega
  have hPD : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ D := fun i hi =>
    (hSh _ (hPlt _ (List.getElem_mem hi))).2 (List.getElem_mem hi)
  have hPD' : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ D' := fun i hi =>
    (hSh' _ (hPlt _ (List.getElem_mem hi))).2 (List.getElem_mem hi)
  -- the forward darts, from the root downwards
  have key : ∀ k j (hj : j + 1 + k = P.length),
      SideReachId S D X ρ k (2 * P[j]'(by omega)) ∧ f₂ (2 * P[j]'(by omega)) = 2 * P[j]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hjeq : j = P.length - 1 := by omega
      subst hjeq
      refine ⟨by rw [← hρ0]; exact hρ, ?_⟩
      rw [← hρ0, Sp.root, hρ0', hρ0]
    | succ k ih =>
      intro j hj
      obtain ⟨hr, hf⟩ := ih (j + 1) (by omega)
      have hjl : j + 1 < P.length := by omega
      have hjl' : j < P.length := by omega
      obtain ⟨m, -, hm, -⟩ := hch j hjl
      obtain ⟨t, ht⟩ := rotIter_back G.gS (hPS j hjl') hm
      have hrj : SideReachId S D X ρ k (2 * P[j]'(by omega) + 1) :=
        hr.orbit ht (hPS j hjl') (by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD j hjl')
      have hfS : f₂ (2 * P[j]'(by omega) + 1) = 2 * P[j]'(by omega) + 1 := by
        have h1 := Sp.next _ (hrj.mono (by omega)) _ (hch j hjl)
        rw [hf] at h1
        refine StageNext.inj_of_mem G'.gS ?_ ?_ h1 (hch' j hjl)
        · exact Sp.mem _ (hrj.mono (by omega))
        · exact ⟨by have := hPlt _ (List.getElem_mem hjl'); omega,
            by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD' j hjl'⟩
      refine ⟨?_, ?_⟩
      · have := hrj.xor; rw [xor1_odd] at this; exact this
      · have := Sp.inv _ (hrj.mono (by omega))
        rwa [xor1_odd, hfS, xor1_odd] at this
  have key2 : ∀ j (hj : j < P.length),
      (SideReachId S D X ρ P.length (2 * P[j]) ∧ f₂ (2 * P[j]) = 2 * P[j]) ∧
      (SideReachId S D X ρ P.length (2 * P[j] + 1) ∧ f₂ (2 * P[j] + 1) = 2 * P[j] + 1) := by
    intro j hj
    obtain ⟨hr, hf⟩ := key (P.length - 1 - j) j (by omega)
    refine ⟨⟨hr.mono (by omega), hf⟩, ?_, ?_⟩
    · have := hr.xor; rw [xor1_even] at this; exact this.mono (by omega)
    · have := Sp.inv _ (hr.mono (by omega))
      rwa [xor1_even, hf, xor1_even] at this
  have hflagF : ∀ e, e < T.E.length →
      ((e ∈ X' ∨ (S'.E[e]?.map ERec.missing) = some true) ↔ (e ∈ X ∨ (S.E[e]?.map ERec.missing) = some true)) := by
    intro e he
    by_cases hmem : e ∈ P
    · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
      obtain ⟨⟨hr, hf⟩, -⟩ := key2 i hi
      have := Sp.miss (2 * P[i]) (hr.mono (by omega))
      rw [hf, show 2 * P[i] / 2 = P[i] by omega, hie] at this
      exact this
    · exact hflag e he hmem
  refine restrPartIso_glue_flagged (Sh := {e | e ∈ P}) (M := P.length) G G' hR h₂ hSh hSh' ?_ hanc hflagF
  intro d hd hdP
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hdP
  obtain ⟨hev, hod⟩ := key2 i hi
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · have hc : P[i] = c := by omega
    rw [← hc]; exact hev
  · have hc : P[i] = c := by omega
    rw [← hc]; exact hod

end KState

end BipolarBusemann

end
