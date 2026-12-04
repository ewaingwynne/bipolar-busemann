module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1AChain

/-!
# `h1`, Stage A: the chain in later stages and the downward assembly (packet H1-pre)

* `stage_chain_next_ul`: **the T.UL analogue of `stage_chain_next`**: in every later stage `S` and for every piece
  `D` whose old edges are the edges of `T.UL`, the first return of `S` to `D` from the reverse dart of `UL[i]` is the
  forward dart of `UL[i+1]`.
* `StageNext.inj_of_mem`: the first return to a set of darts is injective on that set.
* `restrPartIso_glue_ulchain_flagged`: the assembly of the flagged glue when the shared edges are `T.UL`, read
  downwards from the root.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

/-- **The chain hypotheses of the downward assembly, for the real stages.** -/
theorem stage_chain_next_ul (ζ : ℕ → Step) (n j : ℕ) (hUR : (stageN ζ n).UR = []) {D : Set ℕ}
    (hSh : ∀ e, e < (stageN ζ n).E.length → (e ∈ D ↔ e ∈ (stageN ζ n).UL)) {i : ℕ}
    (hi : i + 1 < (stageN ζ n).UL.length) :
    StageNext (stageN ζ (n + j)) D (2 * (stageN ζ n).UL[i]'(by omega) + 1) (2 * (stageN ζ n).UL[i + 1]) := by
  have hT := good_stageN ζ n
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  obtain ⟨a, ha, hr, hnp, hnt⟩ := ul_chain_rot hT hUR hi
  have hiL : i < (stageN ζ n).UL.length := by omega
  have hsl := ul_lt_E hT (List.getElem_mem hiL)
  have hs : 2 * (stageN ζ n).UL[i] + 1 < 2 * (stageN ζ n).E.length := by omega
  have he'L : (stageN ζ n).UL[i + 1] ∈ (stageN ζ n).UL := List.getElem_mem hi
  have htl := ul_lt_E hT he'L
  have hS : ∀ b, b ≤ a → (stageN ζ (n + j)).rotIter? b _ = (stageN ζ n).rotIter? b _ := fun b hb =>
    rotIter_stage_eq ζ n j hs b fun c hc => hnt c (by omega)
  refine ⟨a, ha, by rw [hS a le_rfl, hr], by omega, ?_, ?_⟩
  · have : 2 * (stageN ζ n).UL[i + 1] / 2 = (stageN ζ n).UL[i + 1] := by omega
    rw [this]
    exact (hSh _ (by omega)).2 he'L
  · intro b hb hba z hz hzD
    rw [hS b hba.le] at hz
    have hzl := (Internal.Quadrant.rotIter_vt hT b _ hs z hz).1
    exact hnp b hb hba z hz ((hSh _ (by omega)).1 hzD.2)

/-- **The first return to a set of darts is injective on that set.** -/
theorem StageNext.inj_of_mem {s : KState} (hs : Good s) {D : Set ℕ} {a b y : ℕ}
    (ha : a < 2 * s.E.length ∧ a / 2 ∈ D) (hb : b < 2 * s.E.length ∧ b / 2 ∈ D)
    (h : StageNext s D a y) (h' : StageNext s D b y) : a = b := by
  obtain ⟨m, hm, hr, -, -, hmin⟩ := h
  obtain ⟨m', hm', hr', -, -, hmin'⟩ := h'
  set P := (kmapCM s hs).rot with hP
  have hA : s.rotIter? m a = some ((P ^ m) ⟨a, ha.1⟩).1 := rotIter_eq_pow_bh3 hs m ⟨a, ha.1⟩
  have hB : s.rotIter? m' b = some ((P ^ m') ⟨b, hb.1⟩).1 := rotIter_eq_pow_bh3 hs m' ⟨b, hb.1⟩
  rw [hA] at hr
  rw [hB] at hr'
  have hy : (P ^ m) ⟨a, ha.1⟩ = (P ^ m') ⟨b, hb.1⟩ := Fin.ext (by
    have := Option.some.inj hr; have := Option.some.inj hr'; omega)
  -- cancel the common power
  have key : ∀ (u v : Fin (2 * s.E.length)) (p q : ℕ), p ≤ q → (P ^ p) u = (P ^ q) v →
      u = (P ^ (q - p)) v := by
    intro u v p q hpq h
    have : (P ^ p) u = (P ^ p) ((P ^ (q - p)) v) := by
      rw [h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hpq]
    exact (P ^ p).injective this
  rcases le_total m m' with hle | hle
  · have hu := key _ _ m m' hle hy
    by_cases heq : m' - m = 0
    · have : m' = m := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at hu
      exact congrArg Fin.val hu
    · exfalso
      have hz : s.rotIter? (m' - m) b = some ((P ^ (m' - m)) ⟨b, hb.1⟩).1 :=
        rotIter_eq_pow_bh3 hs _ ⟨b, hb.1⟩
      refine hmin' (m' - m) (by omega) (by omega) _ hz ?_
      rw [← hu]
      exact ha
  · have hu := key _ _ m' m hle hy.symm
    by_cases heq : m - m' = 0
    · have : m = m' := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at hu
      exact (congrArg Fin.val hu).symm
    · exfalso
      have hz : s.rotIter? (m - m') a = some ((P ^ (m - m')) ⟨a, ha.1⟩).1 :=
        rotIter_eq_pow_bh3 hs _ ⟨a, ha.1⟩
      refine hmin (m - m') (by omega) (by omega) _ hz ?_
      rw [← hu]
      exact hb

/-- if `b` is reached from `a` by the rotation, then `a` is reached from `b` -/
theorem rotIter_back {s : KState} (hs : Good s) {a b m : ℕ} (ha : a < 2 * s.E.length)
    (h : s.rotIter? m a = some b) : ∃ t, s.rotIter? t b = some a := by
  have hA := rotIter_eq_pow_bh3 hs m ⟨a, ha⟩
  rw [hA] at h
  have hb := Option.some.inj h
  have hsc : (kmapCM s hs).rot.SameCycle ⟨a, ha⟩ ((((kmapCM s hs).rot ^ m) ⟨a, ha⟩)) :=
    ⟨(m : ℤ), by rw [zpow_natCast]⟩
  obtain ⟨t, ht⟩ := hsc.symm.exists_nat_pow_eq
  refine ⟨t, ?_⟩
  have hb' : (((kmapCM s hs).rot ^ m) ⟨a, ha⟩).1 = b := hb
  have hbl : b < 2 * s.E.length := hb' ▸ (((kmapCM s hs).rot ^ m) ⟨a, ha⟩).2
  have : s.rotIter? t b = some (((kmapCM s hs).rot ^ t) ⟨b, hbl⟩).1 := rotIter_eq_pow_bh3 hs t ⟨b, hbl⟩
  rw [this]
  have hfin : (((kmapCM s hs).rot ^ m) ⟨a, ha⟩) = ⟨b, hbl⟩ := Fin.ext hb'
  rw [← hfin, ht]

/-- **The downward assembly.**  The shared edges are the edges of a list `P` (for Stage A: `T.UL`, a directed path
that ends at the old active edge), the chain steps are first returns from the reverse dart of `P[i]` to the forward
dart of `P[i+1]`, and the first return from the root is the reverse dart of `P[|P| - 2]`.  The darts of `P` are then
fixed by `f₂`: the fixed darts propagate from the root downwards, by injectivity of the first return.  The flags of
the shared edges are compared by the piece isomorphism `h₂` itself (at the fixed darts); `hflag` is only needed for the
old edges that are not shared. -/
theorem restrPartIso_glue_ulchain_flagged {T S S' : KState} {D D' X X' : Set ℕ} (G : GlueNext T S D)
    (G' : GlueNext T S' D') {ρ ρ' : ℕ} {f₂ : ℕ → ℕ} {r R : ℕ} (P : List ℕ) (hP : 2 ≤ P.length)
    (hR : r + P.length + 1 ≤ R) (hPlt : ∀ e ∈ P, e < T.E.length)
    (h₂ : RestrPartIso R S S' D X D' X' ρ ρ' f₂)
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ P)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ P))
    (h0 : StageNext S D ρ (2 * P[P.length - 2]'(by omega) + 1))
    (h0' : StageNext S' D' ρ' (2 * P[P.length - 2]'(by omega) + 1))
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
  -- the reverse darts, from the root downwards
  have key : ∀ k j (hj : j + 2 + k = P.length),
      SideReachId S D X ρ k (2 * P[j]'(by omega) + 1) ∧ f₂ (2 * P[j]'(by omega) + 1) = 2 * P[j]'(by omega) + 1 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hjeq : j = P.length - 2 := by omega
      subst hjeq
      refine ⟨hρ.next h0, ?_⟩
      have h1 := Sp.next ρ (hρ.mono (Nat.zero_le _)) _ h0
      rw [Sp.root] at h1
      exact h1.unique h0'
    | succ k ih =>
      intro j hj
      obtain ⟨hr, hf⟩ := ih (j + 1) (by omega)
      have hrN : SideReachId S D X ρ (k + 1) (2 * P[j + 1]'(by omega)) := by
        have := hr.xor; rwa [xor1_odd] at this
      have hfN : f₂ (2 * P[j + 1]'(by omega)) = 2 * P[j + 1]'(by omega) := by
        have := Sp.inv _ (hr.mono (by omega))
        rwa [xor1_odd, hf, xor1_odd] at this
      -- the dart `2 * P[j] + 1` is on the rotation cycle of `2 * P[j+1]` in `S`
      have hjl : j + 1 < P.length := by omega
      have hjl' : j < P.length := by omega
      obtain ⟨m, -, hm, -⟩ := hch j hjl
      obtain ⟨t, ht⟩ := rotIter_back G.gS (hPS j hjl') hm
      have hrj : SideReachId S D X ρ (k + 1) (2 * P[j]'(by omega) + 1) :=
        hrN.orbit ht (hPS j hjl') (by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD j hjl')
      refine ⟨hrj, ?_⟩
      have h1 := Sp.next _ (hrj.mono (by omega)) _ (hch j hjl)
      rw [hfN] at h1
      refine StageNext.inj_of_mem G'.gS ?_ ?_ h1 (hch' j hjl)
      · exact Sp.mem _ (hrj.mono (by omega))
      · exact ⟨by have := hPlt _ (List.getElem_mem hjl'); omega, by rw [show (2 * P[j] + 1) / 2 = P[j] by omega]; exact hPD' j hjl'⟩
  -- all the darts of shared edges
  have key2 : ∀ j (hj : j < P.length),
      (SideReachId S D X ρ P.length (2 * P[j]) ∧ f₂ (2 * P[j]) = 2 * P[j]) ∧
      (SideReachId S D X ρ P.length (2 * P[j] + 1) ∧ f₂ (2 * P[j] + 1) = 2 * P[j] + 1) := by
    intro j hj
    by_cases hj2 : j + 2 ≤ P.length
    · obtain ⟨hr, hf⟩ := key (P.length - 2 - j) j (by omega)
      refine ⟨⟨?_, ?_⟩, hr.mono (by omega), hf⟩
      · have := hr.xor; rw [xor1_odd] at this; exact this.mono (by omega)
      · have := Sp.inv _ (hr.mono (by omega))
        rwa [xor1_odd, hf, xor1_odd] at this
    · have hjl : j = P.length - 1 := by omega
      obtain ⟨hr, hf⟩ := key 0 (P.length - 2) (by omega)
      have hstep : StageNext S D (2 * P[P.length - 2]'(by omega) + 1) (2 * P[P.length - 1]'(by omega)) := by
        have := hch (P.length - 2) (by omega)
        have e1 : P.length - 2 + 1 = P.length - 1 := by omega
        simpa only [e1] using this
      have hstep' : StageNext S' D' (2 * P[P.length - 2]'(by omega) + 1) (2 * P[P.length - 1]'(by omega)) := by
        have := hch' (P.length - 2) (by omega)
        have e1 : P.length - 2 + 1 = P.length - 1 := by omega
        simpa only [e1] using this
      subst hjl
      have hrN : SideReachId S D X ρ 0 (2 * P[P.length - 1]'(by omega)) := hr.next hstep
      have hfN : f₂ (2 * P[P.length - 1]'(by omega)) = 2 * P[P.length - 1]'(by omega) := by
        have h1 := Sp.next _ (hr.mono (by omega)) _ hstep
        rw [hf] at h1
        exact h1.unique hstep'
      refine ⟨⟨hrN.mono (by omega), hfN⟩, ?_, ?_⟩
      · have := hrN.xor; rw [xor1_even] at this; exact this.mono (by omega)
      · have := Sp.inv _ (hrN.mono (by omega))
        rwa [xor1_even, hfN, xor1_even] at this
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
