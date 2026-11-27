module

public import Mathlib
public import BipolarBusemann.Infrastructure.Arith.Schur
public import BipolarBusemann.Infrastructure.Arith.LatticeWalk

/-!
# The exact-length connector in `ℤ²` (generic form)

For a step set `S` (with vectors `v : ι → ℤ × ℤ`) such that every step lies on a closed walk
(`ClosedThrough`), `S` is non-empty, and two steps have linearly independent vectors, there are a
finite `A₀ ⊆ S` and `C₀ : ℕ` such that every `g` of the lattice `G = lattice v S` is a sum of
**exactly** `T` steps of `A₀` whenever `C₀ (‖g‖ + 1) ≤ T` and `T ≡ ρ g (mod p)`
(`exists_connector`).

Proof: (1) `g = r + α u + β w` with `r` in a finite box (Euclidean division by the determinant) and
`|α|, |β| ≤ C ‖g‖`; (2) negative multiples of `u, w` are realised by the closed walks through them;
(3) the length `T₀` of this walk is `≡ ρ g`, and `T₀ ≤ C₂ (‖g‖+1)`; (4) the remaining length `T - T₀`
is a multiple of the period `≥ F₀` (Schur, `Schur.lean`), hence a closed-walk length in `A₀`.
-/

@[expose] public section

namespace BipolarBusemann.Infrastructure.Arith

variable {ι : Type*} {v : ι → ℤ × ℤ}

/-- The sup norm of an integer vector, as a natural number. -/
def supNat (g : ℤ × ℤ) : ℕ := max g.1.natAbs g.2.natAbs

theorem natAbs_fst_le_supNat (g : ℤ × ℤ) : g.1.natAbs ≤ supNat g := le_max_left _ _

theorem natAbs_snd_le_supNat (g : ℤ × ℤ) : g.2.natAbs ≤ supNat g := le_max_right _ _

/-- Integer multiples of a step `a` that lies on the closed walk `ℓ`, with a linear length bound. -/
theorem exists_zsmul_walk (a : ι) (ℓ : List ι) (hℓ : v a + (ℓ.map v).sum = 0) (z : ℤ) :
    ∃ l : List ι, (∀ x ∈ l, x = a ∨ x ∈ ℓ) ∧ l.length ≤ (1 + ℓ.length) * z.natAbs ∧
      (l.map v).sum = z • v a := by
  have hs : (ℓ.map v).sum = -v a := eq_neg_of_add_eq_zero_right hℓ
  rcases le_total 0 z with hz | hz
  · refine ⟨List.replicate z.toNat a, fun x hx => Or.inl (List.eq_of_mem_replicate hx), ?_, ?_⟩
    · simp only [List.length_replicate]
      have : z.toNat = z.natAbs := by omega
      rw [this]; exact Nat.le_mul_of_pos_left _ (by omega)
    · have hz' : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
      conv_rhs => rw [hz', natCast_zsmul]
      simp [List.sum_replicate]
  · refine ⟨(List.replicate z.natAbs ℓ).flatten, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨l', hl', hx'⟩ := List.mem_flatten.1 hx
      rw [List.eq_of_mem_replicate hl'] at hx'
      exact Or.inr hx'
    · simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      calc z.natAbs * ℓ.length = ℓ.length * z.natAbs := mul_comm _ _
        _ ≤ (1 + ℓ.length) * z.natAbs := by rw [add_mul, one_mul]; exact Nat.le_add_left _ _
    · have : z = -(z.natAbs : ℤ) := by omega
      simp only [List.map_flatten, List.map_map, List.sum_flatten]
      have h2 : (List.map ((fun l => (List.map v l).sum)) (List.replicate z.natAbs ℓ)).sum
          = z.natAbs • (-v a) := by simp [hs, List.sum_replicate]
      conv_rhs => rw [this]
      simp only [Function.comp_def] at *
      rw [h2]
      simp

/-- Cramer's identity: `Δ q = (q × w) u + (u × q) w` with `Δ = u × w`. -/
theorem cramer_identity (u w q : ℤ × ℤ) :
    (u.1 * w.2 - u.2 * w.1) • q =
      (q.1 * w.2 - q.2 * w.1) • u + (u.1 * q.2 - u.2 * q.1) • w := by
  ext <;> simp <;> ring

/-- The decomposition `g = r + α u + β w` with `r` in the box `[0, |Δ|)²`. -/
theorem decomp (u w g : ℤ × ℤ) :
    g = ((g.1 % (u.1 * w.2 - u.2 * w.1), g.2 % (u.1 * w.2 - u.2 * w.1)) : ℤ × ℤ)
      + ((g.1 / (u.1 * w.2 - u.2 * w.1)) * w.2 - (g.2 / (u.1 * w.2 - u.2 * w.1)) * w.1) • u
      + (u.1 * (g.2 / (u.1 * w.2 - u.2 * w.1)) - u.2 * (g.1 / (u.1 * w.2 - u.2 * w.1))) • w := by
  set Δ := u.1 * w.2 - u.2 * w.1 with hΔdef
  have h := cramer_identity u w (g.1 / Δ, g.2 / Δ)
  have e1 := Int.mul_ediv_add_emod g.1 Δ
  have e2 := Int.mul_ediv_add_emod g.2 Δ
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith

theorem natAbs_coeff_le (u w g : ℤ × ℤ) :
    ((g.1 / (u.1 * w.2 - u.2 * w.1)) * w.2 - (g.2 / (u.1 * w.2 - u.2 * w.1)) * w.1).natAbs ≤
      supNat g * (w.2.natAbs + w.1.natAbs) ∧
    (u.1 * (g.2 / (u.1 * w.2 - u.2 * w.1)) - u.2 * (g.1 / (u.1 * w.2 - u.2 * w.1))).natAbs ≤
      supNat g * (u.1.natAbs + u.2.natAbs) := by
  set Δ := u.1 * w.2 - u.2 * w.1
  have q1 : (g.1 / Δ).natAbs ≤ supNat g := (Int.natAbs_ediv_le_natAbs _ _).trans (natAbs_fst_le_supNat g)
  have q2 : (g.2 / Δ).natAbs ≤ supNat g := (Int.natAbs_ediv_le_natAbs _ _).trans (natAbs_snd_le_supNat g)
  constructor
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul q1 le_rfl) (Nat.mul_le_mul q2 le_rfl) |>.trans_eq (by ring)
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul le_rfl q2) (Nat.mul_le_mul le_rfl q1) |>.trans_eq (by ring)

/-- **The exact-length connector (generic form).**  Under `ClosedThrough v S`, non-emptiness and a
non-degenerate pair of steps, there are a finite `A₀ ⊆ S` and `C₀` such that every `g` in the
lattice is a sum of exactly `T` steps of `A₀` as soon as `C₀ (‖g‖ + 1) ≤ T` and `T ≡ ρ g (mod p)`. -/
theorem exists_connector {S : Set ι} (hC : ClosedThrough v S) (hne : S.Nonempty)
    (hrank : ∃ s ∈ S, ∃ t ∈ S, (v s).1 * (v t).2 - (v s).2 * (v t).1 ≠ 0) :
    ∃ (A₀ : Set ι) (C₀ : ℕ), A₀.Finite ∧ A₀ ⊆ S ∧
      ∀ (g : ℤ × ℤ) (hg : g ∈ lattice v S) (T : ℕ), C₀ * (supNat g + 1) ≤ T →
        (T : ZMod (period v S)) = rho hC ⟨g, hg⟩ → SumWalk v A₀ T g := by
  classical
  obtain ⟨s₀, hs₀, t₀, ht₀, hΔ⟩ := hrank
  set u := v s₀ with hu
  set w := v t₀ with hw
  set Δ := u.1 * w.2 - u.2 * w.1 with hΔdef
  obtain ⟨ℓu, hℓu1, hℓu2⟩ := hC s₀ hs₀
  obtain ⟨ℓw, hℓw1, hℓw2⟩ := hC t₀ ht₀
  have hex : ∀ r : ℤ × ℤ, ∃ l : List ι,
      r ∈ lattice v S → (∀ x ∈ l, x ∈ S) ∧ (l.map v).sum = r := by
    intro r
    by_cases h : r ∈ lattice v S
    · obtain ⟨l, h1, h2⟩ := exists_list_of_mem_lattice hC h
      exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose lr hlr using hex
  obtain ⟨F, hF1, hF2⟩ := exists_finset_gcd_eq_period (v := v) S
  have hex2 : ∀ n : ℕ, ∃ l : List ι,
      (0 < n ∧ SumWalk v S n 0) → l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ (l.map v).sum = 0 := by
    intro n
    by_cases h : 0 < n ∧ SumWalk v S n 0
    · obtain ⟨l, h1, h2, h3⟩ := h.2
      exact ⟨l, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose cl hcl using hex2
  let Rbox : Finset (ℤ × ℤ) := (Finset.Ico 0 |Δ| ×ˢ Finset.Ico 0 |Δ|).filter (· ∈ lattice v S)
  let A₁ : Set ι := {s₀, t₀} ∪ {x | x ∈ ℓu} ∪ {x | x ∈ ℓw} ∪ ⋃ r ∈ Rbox, {x | x ∈ lr r}
  let A₂ : Set ι := ⋃ n ∈ F, {x | x ∈ cl n}
  have hA₁fin : A₁.Finite :=
    (((Set.toFinite _).union (List.finite_toSet ℓu)).union (List.finite_toSet ℓw)).union
      (Set.Finite.biUnion (Finset.finite_toSet Rbox) fun r _ => List.finite_toSet (lr r))
  have hA₂fin : A₂.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet F) fun n _ => List.finite_toSet (cl n)
  have hA₁S : A₁ ⊆ S := by
    intro x hx
    simp only [A₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion] at hx
    rcases hx with ((((rfl | rfl) | hx) | hx) | ⟨r, hr, hx⟩)
    · exact hs₀
    · exact ht₀
    · exact hℓu1 x hx
    · exact hℓw1 x hx
    · exact (hlr r (Finset.mem_filter.1 hr).2).1 x hx
  have hA₂S : A₂ ⊆ S := by
    intro x hx
    simp only [A₂, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨n, hn, hx⟩ := hx
    exact (hcl n (hF1 n hn)).2.1 x hx
  -- Schur threshold
  have hp : 0 < period v S := period_pos hC hne
  have hFpos : ∃ x ∈ F, 0 < x := by
    by_contra hcon
    push Not at hcon
    have : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      exact absurd (hF1 n hn).1 (not_lt.2 (hcon n hn))
    rw [this, Finset.gcd_empty] at hF2
    omega
  obtain ⟨F₀, hF₀⟩ := exists_forall_ge_mem_closure F hFpos
  let N : AddSubmonoid ℕ :=
    { carrier := {n | SumWalk v (A₁ ∪ A₂) n 0}
      zero_mem' := sumWalk_zero _
      add_mem' := fun {a b} ha hb => by simpa using SumWalk.add ha hb }
  have hclosed : ∀ n ≥ F₀, period v S ∣ n → SumWalk v (A₁ ∪ A₂) n 0 := by
    intro n hn hd
    have hmem := hF₀ n hn (by rw [hF2]; exact hd)
    have hle : AddSubmonoid.closure (F : Set ℕ) ≤ N := by
      rw [AddSubmonoid.closure_le]
      intro n hn
      obtain ⟨h1, h2, h3⟩ := hcl n (hF1 n hn)
      refine ⟨cl n, h1, fun x hx => Or.inr ?_, h3⟩
      simp only [A₂, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨n, hn, hx⟩
    exact hle hmem
  -- the constants
  let K₁ : ℕ := 1 + max ℓu.length ℓw.length
  let K₂ : ℕ := ∑ r ∈ Rbox, (lr r).length
  let Kv : ℕ := u.1.natAbs + u.2.natAbs + w.1.natAbs + w.2.natAbs
  refine ⟨A₁ ∪ A₂, (K₂ + K₁ * Kv) + F₀, hA₁fin.union hA₂fin, Set.union_subset hA₁S hA₂S, ?_⟩
  intro g hg T hT hρ
  set M := supNat g with hM
  -- the decomposition
  set α : ℤ := (g.1 / Δ) * w.2 - (g.2 / Δ) * w.1 with hα
  set β : ℤ := u.1 * (g.2 / Δ) - u.2 * (g.1 / Δ) with hβ
  set r : ℤ × ℤ := (g.1 % Δ, g.2 % Δ) with hr
  have hdec : g = r + α • u + β • w := decomp u w g
  obtain ⟨hαb, hβb⟩ := natAbs_coeff_le u w g
  have hsum1 : r + (α • u + β • w) = g := by rw [← add_assoc]; exact hdec.symm
  have hrG : r ∈ lattice v S := by
    rw [eq_sub_of_add_eq hsum1]
    exact sub_mem hg (add_mem (zsmul_mem (mem_lattice_of_mem hs₀) α)
      (zsmul_mem (mem_lattice_of_mem ht₀) β))
  have hrbox : r ∈ Rbox := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩,
      Finset.mem_Ico.2 ⟨?_, ?_⟩⟩, hrG⟩
    · exact Int.emod_nonneg g.1 hΔ
    · have := Int.emod_lt g.1 hΔ; rwa [Int.natCast_natAbs] at this
    · exact Int.emod_nonneg g.2 hΔ
    · have := Int.emod_lt g.2 hΔ; rwa [Int.natCast_natAbs] at this
  obtain ⟨hlr1, hlr2⟩ := hlr r hrG
  obtain ⟨lα, hα1, hα2, hα3⟩ := exists_zsmul_walk s₀ ℓu hℓu2 α
  obtain ⟨lβ, hβ1, hβ2, hβ3⟩ := exists_zsmul_walk t₀ ℓw hℓw2 β
  have hwalk : SumWalk v (A₁ ∪ A₂) (lr r ++ lα ++ lβ).length g := by
    refine ⟨lr r ++ lα ++ lβ, rfl, ?_, ?_⟩
    · intro x hx
      refine Or.inl ?_
      simp only [List.mem_append] at hx
      simp only [A₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      rcases hx with (hx | hx) | hx
      · exact Or.inr ⟨r, hrbox, hx⟩
      · rcases hα1 x hx with rfl | hx
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inr hx))
      · rcases hβ1 x hx with rfl | hx
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inl (Or.inr hx)
    · simp only [List.map_append, List.sum_append, hlr2, hα3, hβ3]
      rw [add_assoc]; exact hsum1
  set T₀ := (lr r ++ lα ++ lβ).length with hT₀
  -- the length bound
  have hlen : T₀ ≤ (K₂ + K₁ * Kv) * (M + 1) := by
    have e1 : (lr r).length ≤ K₂ :=
      Finset.single_le_sum (f := fun r => (lr r).length) (fun _ _ => Nat.zero_le _) hrbox
    have k1 : 1 + ℓu.length ≤ K₁ := by omega
    have k2 : 1 + ℓw.length ≤ K₁ := by omega
    have e2 : lα.length ≤ K₁ * (M * (w.2.natAbs + w.1.natAbs)) :=
      hα2.trans (Nat.mul_le_mul k1 hαb)
    have e3 : lβ.length ≤ K₁ * (M * (u.1.natAbs + u.2.natAbs)) :=
      hβ2.trans (Nat.mul_le_mul k2 hβb)
    have : T₀ = (lr r).length + lα.length + lβ.length := by simp only [hT₀, List.length_append, add_assoc]
    rw [this]
    have e4 : K₁ * (M * (w.2.natAbs + w.1.natAbs)) + K₁ * (M * (u.1.natAbs + u.2.natAbs))
        = K₁ * Kv * M := by simp only [Kv]; ring
    calc (lr r).length + lα.length + lβ.length ≤ K₂ + K₁ * Kv * M := by omega
      _ ≤ (K₂ + K₁ * Kv) * (M + 1) := by nlinarith [Nat.zero_le K₂, Nat.zero_le (K₁ * Kv * M)]
  -- the residue of the short walk
  have hSW : SumWalk v S T₀ g := hwalk.mono (Set.union_subset hA₁S hA₂S)
  have hρ0 : rho hC ⟨g, hg⟩ = (T₀ : ZMod (period v S)) := rho_eq_of_sumWalk hC hSW
  have hTT : T₀ + F₀ ≤ T := by
    have : F₀ ≤ F₀ * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : ((K₂ + K₁ * Kv) + F₀) * (M + 1) = (K₂ + K₁ * Kv) * (M + 1) + F₀ * (M + 1) := by ring
    omega
  have hdvd : period v S ∣ T - T₀ := by
    have h3 : (T : ZMod (period v S)) = (T₀ : ZMod (period v S)) := hρ.trans hρ0
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), h3, sub_self]
  have hcw := hclosed (T - T₀) (by omega) hdvd
  have := hwalk.add hcw
  rw [add_zero, show T₀ + (T - T₀) = T by omega] at this
  exact this

end BipolarBusemann.Infrastructure.Arith
