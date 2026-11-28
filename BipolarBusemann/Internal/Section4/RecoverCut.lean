module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverStage
public import BipolarBusemann.Internal.Transport.RecoverLoc
public import BipolarBusemann.Internal.Transport.RuleStage
public import BipolarBusemann.Internal.Transport.RulePhi
public import BipolarBusemann.Internal.Transport.RuleNxt
public import BipolarBusemann.Internal.Infinite.LamId

/-!
# Half-plane recovery (packet W1): faces at a cut stage

At a cut stage `m` (`UR = LL = []`) the external face is `fwd(UL) ++ bwd(rev LR)`.

* `phi_fwd_of_outer`: if the forward dart of `λ_j`, `j < m`, lies on the external face, `phi` of it is again a
  forward dart (it is followed by the next edge of `UL`);
* `phi_bwd_of_outer`: if the reverse dart of `λ_j`, `j ≥ 1`, lies on the external face, `phi` of it is a reverse
  dart (it is followed by the previous edge of `LR`);
* `orbit_bound_half`: a face orbit disjoint from the external face of the stage `m₀` has the same shape in
  every later stage, so its length is bounded by `orderOf (KState.phiOf ·)` of the stage `m₀`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Transport

variable {ζ : ℕ → Step} {m : ℕ}

theorem outerCycle_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) :
    (stageN ζ m).outerCycle =
      (stageN ζ m).UL.map (2 * ·) ++ (stageN ζ m).LR.reverse.map (2 * · + 1) := by
  obtain ⟨-, hUR, hLL, -⟩ := lemma_3_8_second hL hA
  simp [KState.outerCycle, hUR, hLL]

theorem outer_nodup (s : KState) (hs : KState.Good s) : s.outerCycle.Nodup := by
  have hnd := KState.rl_nodup hs.inv
  have hmem : s.outerCycle ∈ s.cycles := by simp [KState.cycles]
  exact (List.nodup_flatten.mp hnd).1 _ hmem

theorem phi?_outer (s : KState) (hs : KState.Good s) {d : ℕ} (hd : d ∈ s.outerCycle) :
    s.phi? d = some (CycPart.nxt s.outerCycle d) :=
  KState.rl_phi?_of_mem (KState.rl_nodup hs.inv) (by simp [KState.cycles]) hd

theorem lamId_zero (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, KState.active]

theorem phi_fwd_of_outer (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) {j : ℕ} (hj : j < m)
    (h : 2 * lamId ζ j ∈ (stageN ζ m).outerCycle) :
    ((stageN ζ m).phi? (2 * lamId ζ j)).getD 0 % 2 = 0 := by
  have hout := outerCycle_cut hL hA
  have hnd := outer_nodup _ (KState.good_stageN ζ m)
  rw [hout] at h
  have hmemUL : lamId ζ j ∈ (stageN ζ m).UL := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
      have : e = lamId ζ j := by omega
      rwa [← this]
    · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
      omega
  have hne : (stageN ζ m).UL ≠ [] := List.ne_nil_of_mem hmemUL
  have hlast := UL_last_active hne
  obtain ⟨X, T, hXT⟩ := List.append_of_mem hmemUL
  have hT : T ≠ [] := by
    intro hT
    rw [hT] at hXT
    rw [hXT] at hlast
    simp at hlast
    exact KState.lamId_ne_of_lt ζ hj (by simpa [lamId] using hlast)
  obtain ⟨b, Y, rfl⟩ := List.exists_cons_of_ne_nil hT
  have hnxt : CycPart.nxt (stageN ζ m).outerCycle (2 * lamId ζ j) = 2 * b := by
    refine CycPart.rl_nxt_pair hnd (X := X.map (2 * ·)) (Y := Y.map (2 * ·) ++
      (stageN ζ m).LR.reverse.map (2 * · + 1)) ?_
    rw [hout, hXT]
    simp
  have := phi?_outer _ (KState.good_stageN ζ m) (hout ▸ h : 2 * lamId ζ j ∈ (stageN ζ m).outerCycle)
  rw [this, hnxt]
  simp

theorem phi_bwd_of_outer (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) {j : ℕ} (hj : 0 < j)
    (h : 2 * lamId ζ j + 1 ∈ (stageN ζ m).outerCycle) :
    ((stageN ζ m).phi? (2 * lamId ζ j + 1)).getD 0 % 2 = 1 := by
  have hout := outerCycle_cut hL hA
  have hnd := outer_nodup _ (KState.good_stageN ζ m)
  have hLR := (KState.rl_stageN_inv ζ m).2.1
  rw [hout] at h
  have hmemLR : lamId ζ j ∈ (stageN ζ m).LR := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
      omega
    · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
      have : e = lamId ζ j := by omega
      rw [← this]
      simpa using he
  have hne := KState.lamId_ne_of_lt ζ hj
  rw [lamId_zero] at hne
  generalize hLRdef : (stageN ζ m).LR = LR at hLR hmemLR
  cases LR with
  | nil => simp at hLR
  | cons h0 T =>
    have h0' : h0 = 0 := by simpa using hLR
    subst h0'
    have hmemT : lamId ζ j ∈ T := by
      rcases List.mem_cons.mp hmemLR with h | h
      · exact absurd h.symm hne
      · exact h
    obtain ⟨X, Y, hXY⟩ := List.append_of_mem hmemT
    have hZ : X.reverse ++ [0] ≠ [] := by simp
    obtain ⟨b, Z, hbZ⟩ := List.exists_cons_of_ne_nil hZ
    have hrev : (stageN ζ m).LR.reverse = Y.reverse ++ lamId ζ j :: b :: Z := by
      rw [hLRdef, hXY]
      simp only [List.reverse_cons, List.reverse_append]
      have : X.reverse ++ [0] = b :: Z := hbZ
      simp only [List.append_assoc, List.cons_append]
      rw [List.nil_append, this]
    have hnxt : CycPart.nxt (stageN ζ m).outerCycle (2 * lamId ζ j + 1) = 2 * b + 1 := by
      refine CycPart.rl_nxt_pair hnd (X := (stageN ζ m).UL.map (2 * ·) ++
        Y.reverse.map (2 * · + 1)) (Y := Z.map (2 * · + 1)) ?_
      rw [hout, hrev]
      simp
    have := phi?_outer _ (KState.good_stageN ζ m)
      (hout ▸ h : 2 * lamId ζ j + 1 ∈ (stageN ζ m).outerCycle)
    rw [this, hnxt]
    simp

theorem halfA_phiPerm {s : KState} (hs : KState.Good s) (r0 : Fin (2 * s.E.length)) :
    (kRF s hs r0).phiPerm = KState.phiOf hs := by
  rw [← KState.kmapCM_faceSucc]
  rfl

/-- **Orbit bound.**  A face orbit disjoint from the external face of the stage `m₀` is the same in every later
stage `k`, so its length is bounded by the order of `phi` of the stage `m₀`. -/
theorem orbit_bound_half (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m₀ : ℕ} (hA : ζ ∈ quadA (m₀ + 1))
    (hB : ζ ∈ quadB (m₀ + 1)) {k : ℕ} (hk : m₀ ≤ k) {d : Fin (2 * (stageN ζ k).E.length)}
    (hd : d.1 < 2 * (m₀ + 1)) (hno : d.1 ∉ (stageN ζ m₀).outerCycle) {y : Fin (2 * (stageN ζ k).E.length)}
    (hy : (KState.phiOf (KState.good_stageN ζ k)).SameCycle d y) :
    ∃ i < orderOf (KState.phiOf (KState.good_stageN ζ m₀)),
      y = (⇑(KState.phiOf (KState.good_stageN ζ k)))^[i] d := by
  have h0 := KState.good_stageN ζ m₀
  have hk' := KState.good_stageN ζ k
  have hE0 := E_length_at_cut hL hA
  have d0lt : d.1 < 2 * (stageN ζ m₀).E.length := by omega
  set d0 : Fin (2 * (stageN ζ m₀).E.length) := ⟨d.1, d0lt⟩ with hd0
  have claim : ∀ i, ((⇑(KState.phiOf hk'))^[i] d).1 = ((⇑(KState.phiOf h0))^[i] d0).1 ∧
      ((⇑(KState.phiOf h0))^[i] d0).1 ∉ (stageN ζ m₀).outerCycle := by
    intro i
    induction i with
    | zero => exact ⟨rfl, hno⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨?_, phi_nonouter h0 h2⟩
      set x := (⇑(KState.phiOf hk'))^[i] d with hx
      set y0 := (⇑(KState.phiOf h0))^[i] d0 with hy0
      have hxlt : x.1 < 2 * (m₀ + 1) := by
        rw [h1]; have := y0.2; omega
      have hper := phi_persist hL hA hk hxlt (h1 ▸ h2)
      have e1 := KState.phi?_eq hk' x
      have e2 := KState.phi?_eq h0 y0
      have e3 : x.1 = y0.1 := h1
      rw [hper.2, e3, e2] at e1
      exact (Option.some.inj e1).symm
  have hM : 0 < orderOf (KState.phiOf h0) := orderOf_pos _
  obtain ⟨n, -, hn⟩ := hy.exists_pow_eq'
  have hper : Function.IsPeriodicPt (⇑(KState.phiOf hk')) (orderOf (KState.phiOf h0)) d := by
    show (⇑(KState.phiOf hk'))^[orderOf (KState.phiOf h0)] d = d
    apply Fin.ext
    rw [(claim _).1]
    have : (⇑(KState.phiOf h0))^[orderOf (KState.phiOf h0)] d0 = d0 := by
      rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
    rw [this]
  refine ⟨n % orderOf (KState.phiOf h0), Nat.mod_lt _ hM, ?_⟩
  rw [hper.iterate_mod_apply, ← hn, Equiv.Perm.iterate_eq_pow]

end BipolarBusemann.Internal.Section4.Recover

end

end
