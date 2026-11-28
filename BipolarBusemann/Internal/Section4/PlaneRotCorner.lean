module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneInj
public import BipolarBusemann.Internal.KMSW.QExtraFace

/-!
# At most two outer corners at a vertex of a stage (packet BH3)

The outer cycle of a stage consists of the forward darts of the edges of the directed path `UL ++ UR` and the
backward darts of the edges of the directed path `LL ++ LR`.  A directed path has distinct vertices, so a vertex
is the tail of at most one edge of `UL ++ UR` and the head of at most one edge of `LL ++ LR`: at most two darts of
the outer cycle start at a given vertex (`outer_three_bh3`).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The heads of the edges of a forward path of present edges in an acyclic state are pairwise distinct. -/
theorem fw_heads_nodup {s : KState} (hac : Acyc s) {a b : ℕ} {l : List ℕ} (h : s.FW a l b)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) :
    (l.map fun e => (s.edge e).head).Nodup := by
  induction l generalizing a with
  | nil => simp
  | cons e0 l ih =>
    rw [FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hl' : ∀ f ∈ l, f < s.E.length ∧ (s.edge f).missing = false :=
      fun f hf => hl f (by simp [hf])
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h2 hl'⟩
    intro hmem
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hmem
    have hr := fw_reach h2 hl' f hf
    have hpr : PR s (s.edge f).tail (s.edge f).head :=
      ⟨f, (hl' f hf).1, (hl' f hf).2, rfl, rfl⟩
    have hc := Relation.TransGen.tail' hr hpr
    rw [hfe] at hc
    exact hac _ hc

theorem Good.LR_heads_nodup {S : KState} (hS : Good S) :
    (S.LR.map fun e => (S.edge e).head).Nodup := by
  obtain ⟨a0, t1, t2, b, -, -, -, h4⟩ := hS.geo.ex
  exact fw_heads_nodup hS.acyc h4 fun e he => ⟨hS.inv.wf.lr_lt e he, by simpa using hS.inv.wf.lr e he⟩

/-- Two forward darts of the outer cycle at the same vertex coincide. -/
theorem outer_fwd_uniq {s : KState} (hs : Good s) {a a' : ℕ} (ha : a ∈ s.UL ++ s.UR)
    (ha' : a' ∈ s.UL ++ s.UR) (h : (s.edge a).tail = (s.edge a').tail) : a = a' := by
  have hw := hs.inv.wf
  have hURt : (s.UR.map fun e => (s.edge e).tail).Nodup := by
    rw [hs.inv.ur_chain]
    exact hs.inv.ur_nodup.sublist (List.dropLast_sublist _)
  have hdis : ∀ x ∈ s.UL.map (fun e => (s.edge e).tail), ∀ y ∈ s.UR.map (fun e => (s.edge e).tail), x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    have hy' : (s.edge f).tail ∈ urV s := by
      have : (s.edge f).tail ∈ (urV s).dropLast := by rw [← hs.inv.ur_chain]; exact List.mem_map_of_mem hf
      exact List.mem_of_mem_dropLast this
    exact hs.inv.snk_pres e (hw.ul_lt e he) (hw.ul e he) (hxy ▸ hy')
  have hnd : ((s.UL ++ s.UR).map fun e => (s.edge e).tail).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hs.UL_tails_nodup, hURt, hdis⟩
  exact List.inj_on_of_nodup_map hnd ha ha' h

/-- Two backward darts of the outer cycle at the same vertex coincide. -/
theorem outer_bwd_uniq {s : KState} (hs : Good s) (hq : QExtra s) {a a' : ℕ} (ha : a ∈ s.LR ++ s.LL)
    (ha' : a' ∈ s.LR ++ s.LL) (h : (s.edge a).head = (s.edge a').head) : a = a' := by
  have hw := hs.inv.wf
  have hLLh : (s.LL.map fun e => (s.edge e).head).Nodup := by
    have := hq.ssnd
    rw [ssV_eq, List.nodup_cons] at this
    exact this.2
  have hdis : ∀ x ∈ s.LR.map (fun e => (s.edge e).head), ∀ y ∈ s.LL.map (fun e => (s.edge e).head), x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    have : (s.edge f).head ∈ ssV s := by
      rw [ssV_eq]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
    exact hs.inv.src_pres e (hw.lr_lt e he) (hw.lr e he) (hxy ▸ this)
  have hnd : ((s.LR ++ s.LL).map fun e => (s.edge e).head).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hs.LR_heads_nodup, hLLh, hdis⟩
  exact List.inj_on_of_nodup_map hnd ha ha' h

/-- At most two darts of the outer cycle start at a given vertex. -/
theorem outer_three_bh3 {s : KState} (hs : Good s) (hq : QExtra s) {d₁ d₂ d₃ : ℕ} (h₁ : d₁ ∈ s.outerCycle)
    (h₂ : d₂ ∈ s.outerCycle) (h₃ : d₃ ∈ s.outerCycle) (e₂ : s.vt d₁ = s.vt d₂) (e₃ : s.vt d₁ = s.vt d₃) :
    d₁ = d₂ ∨ d₁ = d₃ ∨ d₂ = d₃ := by
  have key : ∀ {x y : ℕ}, x ∈ s.outerCycle → y ∈ s.outerCycle → s.vt x = s.vt y → x % 2 = y % 2 → x = y := by
    intro x y hx hy hxy hpar
    rw [mem_outerCycle_iff] at hx hy
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases hy with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ <;>
    first
    | (exfalso; omega)
    | (rw [vt_fwd, vt_fwd] at hxy
       have := outer_fwd_uniq hs (by simp [ha]) (by simp [ha']) hxy
       rw [this])
    | (rw [vt_bwd, vt_bwd] at hxy
       have := outer_bwd_uniq hs hq (by simp [ha]) (by simp [ha']) hxy
       rw [this])
  by_cases p12 : d₁ % 2 = d₂ % 2
  · exact Or.inl (key h₁ h₂ e₂ p12)
  · by_cases p13 : d₁ % 2 = d₃ % 2
    · exact Or.inr (Or.inl (key h₁ h₃ e₃ p13))
    · exact Or.inr (Or.inr (key h₂ h₃ (e₂.symm.trans e₃) (by omega)))

end KState

end BipolarBusemann

end
