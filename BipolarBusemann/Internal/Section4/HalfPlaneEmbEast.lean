module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.EmbEast

/-!
# Half-plane dictionary: the east step of the stage embedding, with the vertex map exposed (packet BH1)

A copy of the proof of `KState.Emb.stepEast` whose conclusion also records the vertex map `ψ'`:
it is unchanged on old vertices, and the vertex created by an east step of the smaller stage is sent to
the head of the first upper-right edge of the larger stage, or to its new vertex.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem Emb.stepEastV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (h : Emb s S π ψ) :
    ∃ π' ψ', Emb s.stepEast S.stepEast π' ψ' ∧ (∀ e < s.E.length, π' e = π e) ∧
      (∀ v < s.nv, ψ' v = ψ v) ∧
      (∀ f R, S.UR = f :: R → s.UR = [] → ψ' s.nv = (S.edge f).head) ∧
      (S.UR = [] → ψ' s.nv = S.nv) ∧
      (∀ f R, S.UR = f :: R → s.UR = [] → π' s.E.length = f) ∧
      (S.UR = [] → π' s.E.length = S.E.length) := by
  have hw := hs.inv.wf
  have hW := hS.inv.wf
  obtain ⟨P, hP⟩ := h.ul
  obtain ⟨Q, hQ⟩ := h.ur
  obtain ⟨F, hF⟩ := h.faces
  have hact := h.active_eq hw
  have hactlt : s.active < s.E.length := hw.lt _ (by simp [hw.active_mem])
  have hheadS : (S.edge S.active).head = ψ (s.edge s.active).head := by
    rw [hact]; exact h.head _ hactlt
  have hlt_s : ∀ e ∈ s.UL, e < s.E.length := fun e he => hw.lt e (by simp [he])
  have hfaces_lt : ∀ rl ∈ s.faces, ∀ e ∈ rl.1 ++ rl.2, e < s.E.length :=
    fun rl hrl => WfP.face_lt hw hrl
  cases hUR : s.UR with
  | cons e UR' =>
    rw [hUR] at hQ
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
    have hSUR : S.UR = π e :: (UR'.map π ++ Q) := by rw [hQ]; simp
    obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_cons_fields S (π e) _ hSUR
    obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
    obtain ⟨hth2, hmiss2, hlen2, hem2⟩ := stepEast_cons_edge hW hSUR
    refine ⟨π, ψ, ⟨⟨P, ?_⟩, ⟨Q, ?_⟩, ⟨F, ?_⟩, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl,
      fun f R _ h0 => by simp at h0,
      fun h0 => by rw [hSUR] at h0; simp at h0,
      fun f R _ h0 => by simp at h0,
      fun h0 => by rw [hSUR] at h0; simp at h0⟩
    · rw [hUL2, hP, hUL]; simp
    · rw [hUR2, hUR']
    · rw [hfa2, hfa, hF]
    · intro f hf; rw [hlen] at hf; rw [hlen2]; exact h.lt f hf
    · intro f hf; rw [hlen] at hf; rw [(hth2 _).1, (hth f).1]; exact h.tail f hf
    · intro f hf; rw [hlen] at hf; rw [(hth2 _).2, (hth f).2]; exact h.head f hf
    · intro f hf hm
      rw [hlen] at hf
      by_cases hfe : f = e
      · subst hfe; rw [hem2]
      · have hm' : (s.edge f).missing = false := by rw [← hmiss f hfe]; exact hm
        have := h.pres f hf hm'
        by_cases hpe : π f = π e
        · rw [hpe, hem2]
        · rw [hmiss2 _ hpe]; exact this
  | nil =>
    rw [hUR] at hQ
    simp only [List.map_nil, List.nil_append] at hQ
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
    have hs' : s.stepEast.E = s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩] := hE
    have hnew : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
      have := edge_of_E_append_new s s.stepEast _ hs' (i := 0) (by simp)
      simpa using this
    have hold : ∀ f < s.E.length, s.stepEast.edge f = s.edge f :=
      fun f hf => edge_of_E_append s s.stepEast _ hs' hf
    have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hs']; simp
    cases hQ' : Q with
    | cons f Q' =>
      rw [hQ'] at hQ
      obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_cons_fields S f Q' hQ
      obtain ⟨hth2, hmiss2, hlen2, hem2⟩ := stepEast_cons_edge hW hQ
      have hfS : f < S.E.length := hW.lt f (by simp [hQ])
      have htl : (S.edge f).tail = (S.edge S.active).head := hS.inv.ur_head_tail hQ
      let π' : ℕ → ℕ := fun e' => if e' = s.E.length then f else π e'
      let ψ' : ℕ → ℕ := fun v => if v = s.nv then (S.edge f).head else ψ v
      have hπ' : ∀ e' < s.E.length, π' e' = π e' := fun e' he' => by
        simp [π', Nat.ne_of_lt he']
      have hπn : π' s.E.length = f := by simp [π']
      have hψ' : ∀ v < s.nv, ψ' v = ψ v := fun v hv => by simp [ψ', Nat.ne_of_lt hv]
      have hψn : ψ' s.nv = (S.edge f).head := by simp [ψ']
      refine ⟨π', ψ', ⟨⟨P, ?_⟩, ⟨Q', ?_⟩, ⟨F, ?_⟩, ?_, ?_, ?_, ?_⟩, hπ', hψ',
        fun f' R' h1 _ => by rw [hQ] at h1; obtain ⟨rfl, -⟩ := List.cons.inj h1; exact hψn,
        fun h0 => by rw [hQ] at h0; simp at h0,
        fun f' R' h1 _ => by rw [hQ] at h1; obtain ⟨rfl, -⟩ := List.cons.inj h1; exact hπn,
        fun h0 => by rw [hQ] at h0; simp at h0⟩
      · rw [hUL2, hP, hUL, List.map_append, map_congr_lt hπ' hlt_s]; simp [hπn]
      · rw [hUR2, hUR']; simp
      · rw [hfa2, hfa, hF, mapFace_congr hπ' hfaces_lt]
      · intro e' he'
        rw [hlen] at he'
        rw [hlen2]
        by_cases hee : e' = s.E.length
        · subst hee; rw [hπn]; exact hfS
        · rw [hπ' e' (by omega)]; exact h.lt e' (by omega)
      · intro e' he'
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee
          rw [hπn, hnew, (hth2 f).1, htl, hheadS]
          exact (hψ' _ (hw.edge_lt hactlt).2).symm
        · have hlt' : e' < s.E.length := by omega
          rw [hπ' e' hlt', (hth2 _).1, hold e' hlt', h.tail e' hlt', hψ' _ (hw.edge_lt hlt').1]
      · intro e' he'
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee
          rw [hπn, hnew, (hth2 f).2, hψn]
        · have hlt' : e' < s.E.length := by omega
          rw [hπ' e' hlt', (hth2 _).2, hold e' hlt', h.head e' hlt', hψ' _ (hw.edge_lt hlt').2]
      · intro e' he' hm
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee; rw [hπn, hem2]
        · have hlt' : e' < s.E.length := by omega
          rw [hold e' hlt'] at hm
          have := h.pres e' hlt' hm
          rw [hπ' e' hlt']
          by_cases hpe : π e' = f
          · rw [hpe, hem2]
          · rw [hmiss2 _ hpe]; exact this
    | nil =>
      rw [hQ'] at hQ
      obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_nil_fields S hQ
      have hs2 : S.stepEast.E = S.E ++ [⟨(S.edge S.active).head, S.nv, false⟩] := hE2
      have hnew2 : S.stepEast.edge S.E.length = ⟨(S.edge S.active).head, S.nv, false⟩ := by
        have := edge_of_E_append_new S S.stepEast _ hs2 (i := 0) (by simp)
        simpa using this
      have hold2 : ∀ f < S.E.length, S.stepEast.edge f = S.edge f :=
        fun f hf => edge_of_E_append S S.stepEast _ hs2 hf
      have hlen2 : S.stepEast.E.length = S.E.length + 1 := by rw [hs2]; simp
      let π' : ℕ → ℕ := fun e' => if e' = s.E.length then S.E.length else π e'
      let ψ' : ℕ → ℕ := fun v => if v = s.nv then S.nv else ψ v
      have hπ' : ∀ e' < s.E.length, π' e' = π e' := fun e' he' => by
        simp [π', Nat.ne_of_lt he']
      have hπn : π' s.E.length = S.E.length := by simp [π']
      have hψ' : ∀ v < s.nv, ψ' v = ψ v := fun v hv => by simp [ψ', Nat.ne_of_lt hv]
      have hψn : ψ' s.nv = S.nv := by simp [ψ']
      refine ⟨π', ψ', ⟨⟨P, ?_⟩, ⟨[], ?_⟩, ⟨F, ?_⟩, ?_, ?_, ?_, ?_⟩, hπ', hψ',
        fun f' R' h1 _ => by rw [hQ] at h1; simp at h1, fun _ => hψn,
        fun f' R' h1 _ => by rw [hQ] at h1; simp at h1, fun _ => hπn⟩
      · rw [hUL2, hP, hUL, List.map_append, map_congr_lt hπ' hlt_s]; simp [hπn]
      · rw [hUR2, hUR']; simp
      · rw [hfa2, hfa, hF, mapFace_congr hπ' hfaces_lt]
      · intro e' he'
        rw [hlen] at he'
        rw [hlen2]
        by_cases hee : e' = s.E.length
        · subst hee; rw [hπn]; omega
        · rw [hπ' e' (by omega)]; have := h.lt e' (by omega); omega
      · intro e' he'
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee
          rw [hπn, hnew2, hnew, hheadS, hψ' _ (hw.edge_lt hactlt).2]
        · have hlt' : e' < s.E.length := by omega
          rw [hπ' e' hlt', hold2 _ (h.lt e' hlt'), hold e' hlt', h.tail e' hlt',
            hψ' _ (hw.edge_lt hlt').1]
      · intro e' he'
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee
          rw [hπn, hnew2, hnew, hψn]
        · have hlt' : e' < s.E.length := by omega
          rw [hπ' e' hlt', hold2 _ (h.lt e' hlt'), hold e' hlt', h.head e' hlt',
            hψ' _ (hw.edge_lt hlt').2]
      · intro e' he' hm
        rw [hlen] at he'
        by_cases hee : e' = s.E.length
        · subst hee; rw [hπn, hnew2]
        · have hlt' : e' < s.E.length := by omega
          rw [hold e' hlt'] at hm
          rw [hπ' e' hlt', hold2 _ (h.lt e' hlt')]
          exact h.pres e' hlt' hm

end KState

end BipolarBusemann

end
