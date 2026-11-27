module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.QExtraFace

/-!
# Acyclicity of the completed graph of a reachable state (packet K4a)

`PRall s` is the relation "there is an edge, present or missing, from the vertex id `a` to the vertex id `b`".
For a reachable state it has no directed cycle: along every edge the class
`0` (on the lower-left chain `ssV`), `1` (elsewhere), `2` (on the upper-right chain `urV`) is monotone;
a cycle stays in one class, and in each class the edges are the `LL` chain, the present edges, or the `UR`
chain respectively, which are acyclic.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The directed graph of all edges (present or missing) on the vertex ids of a state. -/
def PRall (s : KState) (a b : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).tail = a ∧ (s.edge e).head = b

theorem chain_acyc {vs : List ℕ} (hnd : vs.Nodup) {R : ℕ → ℕ → Prop}
    (hR : ∀ x y, R x y → ∃ i, ∃ h : i + 1 < vs.length, vs[i]'(by omega) = x ∧ vs[i + 1] = y) :
    ∀ v, ¬ Relation.TransGen R v v := by
  have key : ∀ x y, Relation.TransGen R x y →
      ∃ i j, ∃ (hi : i < vs.length) (hj : j < vs.length), i < j ∧ vs[i] = x ∧ vs[j] = y := by
    intro x y h
    induction h with
    | single h =>
      obtain ⟨i, hi, h1, h2⟩ := hR _ _ h
      exact ⟨i, i + 1, by omega, hi, by omega, h1, h2⟩
    | tail _ h ih =>
      obtain ⟨i, j, hi, hj, hij, h1, h2⟩ := ih
      obtain ⟨k, hk, k1, k2⟩ := hR _ _ h
      have : k = j := (hnd.getElem_inj_iff).mp (by rw [k1, h2])
      subst this
      exact ⟨i, k + 1, hi, hk, by omega, h1, k2⟩
  intro v hv
  obtain ⟨i, j, hi, hj, hij, h1, h2⟩ := key v v hv
  have : i = j := (hnd.getElem_inj_iff).mp (by rw [h1, h2])
  omega

theorem mono_cycle {R : ℕ → ℕ → Prop} (p : ℕ → ℕ) (hp : ∀ x y, R x y → p x ≤ p y) {v : ℕ}
    (hv : Relation.TransGen R v v) :
    Relation.TransGen (fun x y => R x y ∧ p x = p y) v v := by
  have tg : ∀ a b, Relation.TransGen R a b → p a ≤ p b := by
    intro a b h
    induction h with
    | single h => exact hp _ _ h
    | tail _ h ih => exact ih.trans (hp _ _ h)
  have key : ∀ w, Relation.TransGen R v w → Relation.TransGen R w v →
      Relation.TransGen (fun x y => R x y ∧ p x = p y) v w ∧ p v = p w := by
    intro w h
    induction h with
    | single h =>
      intro hb
      have h1 := hp _ _ h
      have h2 := tg _ _ hb
      exact ⟨Relation.TransGen.single ⟨h, by omega⟩, by omega⟩
    | @tail b c hvb hbc ih =>
      intro hcv
      obtain ⟨ih1, ih2⟩ := ih (Relation.TransGen.head hbc hcv)
      have h1 := hp _ _ hbc
      have h2 := tg _ _ hcv
      exact ⟨ih1.tail ⟨hbc, by omega⟩, by omega⟩
  exact (key v hv hv).1

theorem FW.tail_getElem {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b) :
    ∀ i (hi : i < l.length),
      (s.edge l[i]).tail = (a :: l.map (fun e => (s.edge e).head))[i]'(by simp; omega) := by
  induction l generalizing a with
  | nil => intro i hi; simp at hi
  | cons e l ih =>
    rw [FW_cons_iff] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih h.2 i (by simpa using hi)
      simpa using this

/-- The class of a vertex id: `0` on the lower-left chain, `2` on the upper-right chain, `1` elsewhere. -/
noncomputable def vcls (s : KState) (v : ℕ) : ℕ := by
  classical
  exact if v ∈ ssV s then 0 else if v ∈ urV s then 2 else 1

theorem vcls_eq_zero {s : KState} {v : ℕ} : vcls s v = 0 ↔ v ∈ ssV s := by
  classical
  unfold vcls; split_ifs <;> simp_all

theorem vcls_eq_two {s : KState} {v : ℕ} (hdis : ∀ v, v ∈ urV s → v ∉ ssV s) :
    vcls s v = 2 ↔ v ∈ urV s := by
  classical
  unfold vcls
  by_cases h1 : v ∈ ssV s
  · simp only [h1, if_true]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h1 (hdis v h)⟩
  · by_cases h2 : v ∈ urV s <;> simp [h1, h2]

theorem vcls_eq_one {s : KState} {v : ℕ} : vcls s v = 1 ↔ (v ∉ ssV s ∧ v ∉ urV s) := by
  classical
  unfold vcls; split_ifs <;> simp_all

theorem LL_pos {s : KState} (hg : Good s) {e : ℕ} (he : e ∈ s.LL) :
    ∃ i, ∃ h : i + 1 < (ssV s).length, (ssV s)[i]'(by omega) = (s.edge e).tail ∧
      (ssV s)[i + 1] = (s.edge e).head := by
  obtain ⟨a0', t1, t2, b, h1, h2, h3, h4⟩ := hg.geo.ex
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hne := hg.inv.wf.ne
  have ha : a0 s = a0' := by
    have := FW.tail_getElem h1 0 (List.length_pos_iff.mpr hne)
    obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
    simp only [hl] at this
    simpa [a0, hl] using this
  have hlen : (ssV s).length = s.LL.length + 1 := by simp [ssV]
  refine ⟨i, by omega, ?_, ?_⟩
  · have := FW.tail_getElem h3 i hi
    rw [this]
    simp only [ssV_eq, ha]
  · simp [ssV_eq]

theorem UR_pos {s : KState} (hi : Inv s) {e : ℕ} (he : e ∈ s.UR) :
    ∃ i, ∃ h : i + 1 < (urV s).length, (urV s)[i]'(by omega) = (s.edge e).tail ∧
      (urV s)[i + 1] = (s.edge e).head := by
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp he
  have hlen : (urV s).length = s.UR.length + 1 := by simp [urV]
  refine ⟨i, by omega, ?_, by simp [urV]⟩
  have h1 := hi.ur_chain
  have h2 : (s.UR.map (fun e => (s.edge e).tail))[i]'(by simpa using hi') =
      ((urV s).dropLast)[i]'(by rw [← h1]; simpa using hi') := by
    simp [h1]
  simpa [List.getElem_dropLast] using h2.symm

theorem acycAll {s : KState} (hg : Good s) (hq : QExtra s) :
    ∀ v, ¬ Relation.TransGen (PRall s) v v := by
  have hi := hg.inv
  have hcls : ∀ e < s.E.length, ((s.edge e).missing = false) ∨ e ∈ s.UR ∨ e ∈ s.LL := by
    intro e he
    by_cases hm : (s.edge e).missing = false
    · exact Or.inl hm
    · rcases hg.geo.miss e he (by simpa using hm) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hURt : ∀ e ∈ s.UR, (s.edge e).tail ∈ urV s ∧ (s.edge e).head ∈ urV s :=
    fun e he => ⟨hi.tail_mem_urV he, Inv.head_mem_urV he⟩
  have hLLt : ∀ e ∈ s.LL, (s.edge e).tail ∈ ssV s ∧ (s.edge e).head ∈ ssV s :=
    fun e he => hi.src_ll e he
  have hdis : ∀ v, v ∈ urV s → v ∉ ssV s := hi.ur_ss
  have hcases : ∀ v, vcls s v = 0 ∨ vcls s v = 1 ∨ vcls s v = 2 := by
    intro v; unfold vcls; split_ifs <;> simp
  have hmono : ∀ x y, PRall s x y → vcls s x ≤ vcls s y := by
    rintro x y ⟨e, he, rfl, rfl⟩
    rcases hcls e he with hm | hu | hl
    · have h1 : vcls s (s.edge e).head ≠ 0 := fun h =>
        hi.src_pres e he hm (vcls_eq_zero.mp h)
      have h2 : vcls s (s.edge e).tail ≠ 2 := fun h =>
        hi.snk_pres e he hm ((vcls_eq_two hdis).mp h)
      have := hcases (s.edge e).tail
      have := hcases (s.edge e).head
      omega
    · obtain ⟨t1', t2'⟩ := hURt e hu
      rw [(vcls_eq_two hdis).mpr t1', (vcls_eq_two hdis).mpr t2']
    · obtain ⟨t1', t2'⟩ := hLLt e hl
      rw [vcls_eq_zero.mpr t1']
      exact Nat.zero_le _
  intro v hv
  have hv' := mono_cycle (vcls s) hmono hv
  -- all vertices of the cycle have the class of `v`
  have hconst : ∀ w, Relation.TransGen (fun x y => PRall s x y ∧ vcls s x = vcls s y) v w →
      vcls s w = vcls s v ∧
        Relation.TransGen (fun x y => PRall s x y ∧ vcls s x = vcls s y ∧ vcls s x = vcls s v) v w := by
    intro w h
    induction h with
    | single h => exact ⟨h.2.symm, Relation.TransGen.single ⟨h.1, h.2, rfl⟩⟩
    | tail _ h ih =>
      refine ⟨by rw [← h.2, ih.1], ih.2.tail ⟨h.1, h.2, ih.1⟩⟩
  have hv3 := (hconst v hv').2
  rcases hcases v with h0 | h1 | h2
  · -- lower-left chain
    have hS : ∀ x y, (PRall s x y ∧ vcls s x = vcls s y ∧ vcls s x = vcls s v) →
        ∃ i, ∃ h : i + 1 < (ssV s).length, (ssV s)[i]'(by omega) = x ∧ (ssV s)[i + 1] = y := by
      rintro x y ⟨⟨e, he, rfl, rfl⟩, hxy, hxv⟩
      have hxS : (s.edge e).tail ∈ ssV s := vcls_eq_zero.mp (by omega)
      have hyS : (s.edge e).head ∈ ssV s := vcls_eq_zero.mp (by omega)
      have hel : e ∈ s.LL := by
        rcases hcls e he with hm | hu | hl
        · exact absurd hyS (hi.src_pres e he hm)
        · exact absurd hxS (hdis _ (hURt e hu).1)
        · exact hl
      exact LL_pos hg hel
    exact chain_acyc hq.ssnd hS v hv3
  · -- present edges
    have hP : ∀ x y, (PRall s x y ∧ vcls s x = vcls s y ∧ vcls s x = vcls s v) → PR s x y := by
      rintro x y ⟨⟨e, he, rfl, rfl⟩, hxy, hxv⟩
      have hx := vcls_eq_one.mp (by omega : vcls s (s.edge e).tail = 1)
      refine ⟨e, he, ?_, rfl, rfl⟩
      rcases hcls e he with hm | hu | hl
      · exact hm
      · exact absurd (hURt e hu).1 hx.2
      · exact absurd (hLLt e hl).1 hx.1
    exact hg.acyc v (Relation.TransGen.mono hP _ _ hv3)
  · -- upper-right chain
    have hU : ∀ x y, (PRall s x y ∧ vcls s x = vcls s y ∧ vcls s x = vcls s v) →
        ∃ i, ∃ h : i + 1 < (urV s).length, (urV s)[i]'(by omega) = x ∧ (urV s)[i + 1] = y := by
      rintro x y ⟨⟨e, he, rfl, rfl⟩, hxy, hxv⟩
      have hxU : (s.edge e).tail ∈ urV s := (vcls_eq_two hdis).mp (by omega)
      have hel : e ∈ s.UR := by
        rcases hcls e he with hm | hu | hl
        · exact absurd hxU (hi.snk_pres e he hm)
        · exact hu
        · exact absurd (hLLt e hl).1 (hdis _ hxU)
      exact UR_pos hi hel
    exact chain_acyc hi.ur_nodup hU v hv3

end KState

end BipolarBusemann

end
