module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Stub

/-!
# `h2`: the rotation at the root vertex `x = λ_n^-` of a west time (packet BALLDET-F, round 4)

`T = stageN ζ n` with `T.UL = [T.active]`, `x` the tail of the old active edge, `S = stageN ζ (n + j)` a later stage
in which `x` is frozen.

* `ssV_stage`: the lower-left boundary vertices of a later stage are those of `T` and new vertices; those of `T`
  persist.  Hence `x` stays on the lower-left boundary and no present edge ends at `x` (`no_present_head`).
* `top_at_ssV`: an old dart at a vertex of the lower-left boundary of `S` whose orbit meets a top dart of `T`: that
  top dart is the forward dart of the old active edge.
* `sector_clear`: **the sector between the old active edge and a new dart `ρ` at `x`.**  Let `Q` be a set of edges
  containing the new lower-left stubs, such that from a dart of `Q` at `x` off the outer cycle the rotation
  successor is again a dart of `Q` and is not `ρ` (`hQadv`).  Then no dart of `Q` occurs in the rotation orbit of the
  forward dart of the old active edge before `ρ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Infrastructure.Walk Relation

theorem ssV_stepEast_eq {s : KState} (hi : Inv s) : ssV s.stepEast = ssV s := by
  have hw := hi.wf
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hw.ne
  have hends : ∀ e, e < s.E.length → (s.stepEast.edge e).tail = (s.edge e).tail ∧
      (s.stepEast.edge e).head = (s.edge e).head := fun e he => step_edge_ends s hi Step.east he
  have hUL0 : s.stepEast.UL.headD 0 = s.UL.headD 0 ∧ s.stepEast.LL = s.LL := by
    cases hUR : s.UR with
    | nil =>
      obtain ⟨-, hUL, -, -, hLL, -⟩ := stepEast_nil_fields s hUR
      exact ⟨by simp [hUL, hl], hLL⟩
    | cons e0 UR' =>
      obtain ⟨-, hUL, -, -, hLL, -⟩ := stepEast_cons_fields s e0 UR' hUR
      exact ⟨by simp [hUL, hl], hLL⟩
  rw [ssV_eq, ssV_eq]
  have ha0 : a0 s.stepEast = a0 s := by
    unfold a0; rw [hUL0.1, (hends _ (hw.ul_lt _ (by simp [hl]))).1]
  rw [ha0, hUL0.2]
  congr 1
  exact List.map_congr_left fun e he => (hends e (hw.ll_lt e he)).2

/-- the lower-left boundary vertices along a run -/
theorem ssV_stage (ζ : ℕ → Step) (n : ℕ) : ∀ m, n ≤ m →
    (∀ v ∈ ssV (stageN ζ n), v ∈ ssV (stageN ζ m)) ∧
    (∀ v ∈ ssV (stageN ζ m), v ∈ ssV (stageN ζ n) ∨ (stageN ζ n).nv ≤ v) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨fun v h => h, fun v h => Or.inl h⟩
  | succ m hm ih =>
    have hi := (good_stageN ζ m).inv
    have hnv := nv_stageN_mono ζ hm
    rw [stageN_succ413]
    rcases hz : ζ m with _ | ⟨x, y⟩
    · have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
      rw [hstep, ssV_stepEast_eq hi]
      exact ih
    · have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
      rw [hstep, ssV_stepFace hi]
      refine ⟨fun v h => List.mem_append_right _ (ih.1 v h), fun v h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        right; omega
      · exact ih.2 v h

variable {ζ : ℕ → Step} {n j : ℕ}

/-- the tail of the old active edge of a west time stays on the lower-left boundary: no present edge ends there -/
theorem no_present_head (hW : (stageN ζ n).UL = [(stageN ζ n).active]) {e : ℕ}
    (he : e < (stageN ζ (n + j)).E.length) (hp : ((stageN ζ (n + j)).edge e).missing = false) :
    ((stageN ζ (n + j)).edge e).head ≠ ((stageN ζ n).edge (stageN ζ n).active).tail := by
  intro h
  have hx : ((stageN ζ n).edge (stageN ζ n).active).tail ∈ ssV (stageN ζ n) := by
    rw [ssV_eq]
    refine List.mem_cons.2 (Or.inl ?_)
    unfold a0
    rw [hW]; rfl
  have := (ssV_stage ζ n (n + j) (Nat.le_add_right n j)).1 _ hx
  exact (good_stageN ζ (n + j)).inv.src_pres e he hp (h ▸ this)

/-- a top dart of `T` at a vertex of the lower-left boundary of `S` is the forward dart of the old active edge -/
theorem top_at_ssV (hW : (stageN ζ n).UL = [(stageN ζ n).active]) {d₀ : ℕ} (hd₀ : IsTop (stageN ζ n) d₀)
    (hv : (stageN ζ n).vt d₀ ∈ ssV (stageN ζ (n + j))) : d₀ = 2 * (stageN ζ n).active := by
  have hT := good_stageN ζ n
  have hlt := IsTop.lt hT hd₀
  have hvT : (stageN ζ n).vt d₀ ∈ ssV (stageN ζ n) := by
    rcases (ssV_stage ζ n (n + j) (Nat.le_add_right n j)).2 _ hv with h | h
    · exact h
    · exfalso
      have hlt' : (stageN ζ n).vt d₀ < (stageN ζ n).nv := by
        have hE := hT.inv.wf.vlt ((stageN ζ n).E[d₀ / 2]'(by omega)) (List.getElem_mem _)
        rw [← edge_of_lt _ (show d₀ / 2 < (stageN ζ n).E.length by omega)] at hE
        unfold vt
        split_ifs
        · exact hE.1
        · exact hE.2
      omega
  rcases hd₀ with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl
  · rw [hW] at he
    have : e = (stageN ζ n).active := by simpa using he
    rw [this]
  · exfalso
    rw [vt_fwd] at hvT
    have h1 : ((stageN ζ n).edge e).tail ∈ urV (stageN ζ n) := by
      have : ((stageN ζ n).edge e).tail ∈ (urV (stageN ζ n)).dropLast := by
        rw [← hT.inv.ur_chain]; exact List.mem_map_of_mem he
      exact List.mem_of_mem_dropLast this
    exact hT.inv.ur_ss _ h1 hvT
  · exfalso
    rw [vt_bwd, head_lastLR_eq_tz hT] at hvT
    have h1 : tz (stageN ζ n) ∈ urV (stageN ζ n) := by
      unfold tz
      rw [urV_eq_map, List.getLast?_eq_getLast_of_ne_nil (by simp)]
      exact List.getLast_mem _
    exact hT.inv.ur_ss _ h1 hvT

/-- **The sector between the old active edge and a new dart at the root vertex.** -/
theorem sector_clear {k0 : ℕ} (hW : (stageN ζ n).UL = [(stageN ζ n).active])
    (hfz : p41Fz (stageN ζ k0) ((stageN ζ n).edge (stageN ζ n).active).tail) (hK : k0 ≤ n + j)
    (Q : Set ℕ) {ρ : ℕ} (hρnew : 2 * (stageN ζ n).E.length ≤ ρ)
    (hρLL : ∀ a ∈ (stageN ζ (n + j)).LL, ρ ≠ 2 * a)
    (hQLL : ∀ a ∈ (stageN ζ (n + j)).LL, (stageN ζ n).E.length ≤ a → a ∈ Q)
    (hQadv : ∀ u : Fin (2 * (stageN ζ (n + j)).E.length),
      (stageN ζ (n + j)).vt u.1 = ((stageN ζ n).edge (stageN ζ n).active).tail → u.1 / 2 ∈ Q → u.1 ≠ ρ →
      u.1 ∉ (stageN ζ (n + j)).outerCycle →
      ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot u).1 / 2 ∈ Q ∧
        ((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot u).1 ≠ ρ)
    (dS : Fin (2 * (stageN ζ (n + j)).E.length)) (hdS : dS.1 = 2 * (stageN ζ n).active) {p : ℕ}
    (hp : (((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot ^ p) dS).1 = ρ)
    (hpmin : ∀ i, i < p → (((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot ^ i) dS).1 ≠ ρ) :
    ∀ c, c < p → (((kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot ^ c) dS).1 / 2 ∉ Q := by
  classical
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hSS := sameStart_stageN ζ n j
  have hGS := glueSys_stage ζ n j
  have hfzK := p41_fz_stageN ζ hK hfz
  set σ := (kmapCM (stageN ζ (n + j)) hS).rot with hσ
  set x := ((stageN ζ n).edge (stageN ζ n).active).tail with hx
  have hal := mem_L_lt hT (List.mem_cons_self (a := (stageN ζ n).active) (l := (stageN ζ n).UR))
  have hatop : IsTop (stageN ζ n) dS.1 := by
    rw [hdS]; exact Or.inl ⟨_, hT.inv.wf.active_mem, rfl⟩
  have hvd : (stageN ζ (n + j)).vt dS.1 = x := by
    rw [hdS, hSS.vt_eq hal, vt_fwd]
  have hvu : ∀ c, (stageN ζ (n + j)).vt ((σ ^ c) dS).1 = x := fun c => by
    rw [← hvd]
    exact (Good.vt_sameCycle hS (x := dS) (y := (σ ^ c) dS) ⟨(c : ℤ), by rw [zpow_natCast]⟩).symm
  intro c
  induction hpc : p - c using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    intro hcp huQ
    set u := (σ ^ c) dS with hu
    have hune : u.1 ≠ ρ := hpmin c hcp
    have hsucc : (σ ^ (c + 1)) dS = σ u := by rw [hu, pow_succ', Equiv.Perm.mul_apply]
    -- the successor is a dart of `Q` different from `ρ`: contradiction
    have fin : (σ u).1 / 2 ∈ Q → (σ u).1 ≠ ρ → False := by
      intro h1 h2
      rcases Nat.lt_or_ge (c + 1) p with h | h
      · exact ih (p - (c + 1)) (by omega) (c + 1) rfl h (by rw [hsucc]; exact h1)
      · have : c + 1 = p := by omega
        rw [← this, hsucc] at hp
        exact h2 hp
    by_cases hout : u.1 ∈ (stageN ζ (n + j)).outerCycle
    · rcases mem_outerCycle_iff.1 hout with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · have h2 := hvu c
        rw [← hu, h, vt_fwd] at h2
        exact hfzK.2 (Or.inl ⟨a, ha, Or.inl h2⟩)
      · have h2 := hvu c
        rw [← hu, h, vt_fwd] at h2
        exact hfzK.2 (Or.inr (Or.inl ⟨a, ha, Or.inl h2⟩))
      · have h2 := hvu c
        rw [← hu, h, vt_bwd] at h2
        exact no_present_head hW (hS.inv.wf.lr_lt a ha) (hS.inv.wf.lr a ha) h2
      · -- the reverse dart of a lower-left stub: the successor is across the outer face
        set z := σ u with hz
        have h1 := phi_xor_eq_rot_inv hS z
        have e1 : (kmapCM (stageN ζ (n + j)) hS).rot⁻¹ z = u := by rw [hz]; simp [hσ]
        rw [e1] at h1
        have hscφ : (phiOf hS).SameCycle u ⟨z.1 ^^^ 1, xor1_lt z.2⟩ :=
          (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h1⟩)
        have hzo : z.1 ^^^ 1 ∈ (stageN ζ (n + j)).outerCycle :=
          CycPart.mem_of_sameCycle hS.perm (outerCycle_mem_cycles _) hout hscφ
        have hvz : (stageN ζ (n + j)).vt z.1 = x := by rw [← hsucc]; exact hvu (c + 1)
        have hzold_or : z.1 < 2 * (stageN ζ n).E.length ∨
            ∃ a', a' ∈ (stageN ζ (n + j)).LL ∧ (stageN ζ n).E.length ≤ a' ∧ z.1 = 2 * a' := by
          rcases mem_outerCycle_iff.1 hzo with ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩ | ⟨a', ha', h'⟩
          · exfalso
            have hza : z.1 = 2 * a' + 1 := by
              have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_even] at this; exact this
            rw [hza, vt_bwd] at hvz
            exact hfzK.2 (Or.inl ⟨a', ha', Or.inr hvz⟩)
          · exfalso
            have hza : z.1 = 2 * a' + 1 := by
              have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_even] at this; exact this
            rw [hza, vt_bwd] at hvz
            exact hfzK.2 (Or.inr (Or.inl ⟨a', ha', Or.inr hvz⟩))
          · have hza : z.1 = 2 * a' := by
              have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_odd] at this; exact this
            rcases LR_created (n + j) a' ha' with h0 | ⟨t, ht, hzt, hUR, hat, hlam⟩
            · left
              have := hT.E_pos
              omega
            · exfalso
              obtain ⟨t', h1', h2', h3', h4'⟩ : ∃ t', t' < n + j ∧ a' < (stageN ζ (t' + 1)).E.length ∧
                  ((stageN ζ (t' + 1)).edge a').tail = ((stageN ζ t').edge (stageN ζ t').active).head ∧
                  True := by
                refine ⟨t, ht, ?_, ?_, trivial⟩
                · rw [← hlam]; exact KState.lamId_lt ζ (t + 1)
                · have hstep : (stageN ζ t).step Step.east = (stageN ζ t).stepEast := rfl
                  have hE : (stageN ζ (t + 1)).E = (stageN ζ t).E ++
                      [⟨((stageN ζ t).edge (stageN ζ t).active).head, (stageN ζ t).nv, false⟩] := by
                    rw [stageN_succ413, hzt, hstep, (stepEast_nil_fields _ hUR).1]
                  rw [hat, edge_def, hE]
                  simp
              have hact_lt := (good_stageN ζ t').inv.wf.ul_lt _ (good_stageN ζ t').inv.wf.active_mem
              have hact_p := (good_stageN ζ t').inv.wf.ul _ (good_stageN ζ t').inv.wf.active_mem
              have hlt2 : (stageN ζ t').active < (stageN ζ (n + j)).E.length :=
                lt_of_lt_of_le hact_lt (stageN_E_mono ζ (by omega))
              have hp2 := stageN_present ζ (show t' ≤ n + j by omega) hact_lt hact_p
              apply no_present_head hW hlt2 hp2
              rw [(stageN_edge_ends ζ (show t' ≤ n + j by omega) hact_lt).2, ← h3',
                ← (stageN_edge_ends ζ (show t' + 1 ≤ n + j by omega) h2').1, ← vt_fwd, ← hza]
              exact hvz
          · have hza : z.1 = 2 * a' := by
              have := congrArg (· ^^^ 1) h'; simp only [xor1_xor1, xor1_odd] at this; exact this
            by_cases hnew : (stageN ζ n).E.length ≤ a'
            · exact Or.inr ⟨a', ha', hnew, hza⟩
            · left; omega
        rcases hzold_or with hzold | ⟨a', ha', hnew, hza⟩
        · -- old successor: the orbit stays old until it is back at the top dart, before `ρ`
          rcases Nat.lt_or_ge (c + 1) p with h' | h'
          · rcases hGS.old_orbit (y := z) hzold (p - (c + 1)) with ⟨i, hi, hTop⟩ | hO
            · have hzi : (σ ^ i) z = (σ ^ (c + 1 + i)) dS := by
                rw [← hsucc, ← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
              rw [hzi] at hTop
              have heq : (σ ^ (c + 1 + i)) dS = dS :=
                hGS.uniq _ _ hTop hatop (Equiv.Perm.SameCycle.symm ⟨((c + 1 + i : ℕ) : ℤ), by rw [zpow_natCast]⟩)
              have : (σ ^ (p - (c + 1 + i))) dS = (σ ^ p) dS := by
                have : (σ ^ p) dS = (σ ^ (p - (c + 1 + i))) ((σ ^ (c + 1 + i)) dS) := by
                  rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
                rw [this, heq]
              exact hpmin (p - (c + 1 + i)) (by omega) (by rw [this]; exact hp)
            · have hzi : (σ ^ (p - (c + 1))) z = (σ ^ p) dS := by
                rw [← hsucc, ← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
              rw [hzi] at hO
              have : ((σ ^ p) dS).1 < 2 * (stageN ζ n).E.length := hO
              omega
          · have : c + 1 = p := by omega
            rw [← this, hsucc] at hp
            have : z.1 = ρ := hp
            omega
        · exact fin (by rw [hza, show 2 * a' / 2 = a' by omega]; exact hQLL a' ha' hnew)
            (by rw [hza]; exact fun h => hρLL a' ha' h.symm)
    · obtain ⟨h1, h2⟩ := hQadv u (hvu c) huQ hune hout
      exact fin h1 h2

end BipolarBusemann.Internal.Section4

end
