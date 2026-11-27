module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureMap
public import BipolarBusemann.Internal.KMSW.GeoAcyc
public import BipolarBusemann.Internal.Infinite.EmbRun
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx
public import BipolarBusemann.Frozen.Infinite.eastVtx

/-!
# Quadrant map: the left and right boundaries are infinite simple paths (packet G0)

Under `L̂ ≥ 0`, infinitely many times of `A_n ∩ B_n` (hence `L̂ → ∞` and `inf R̂ = -∞`): for every `i`
the `i`-th edge of the left boundary (`ulEntry`) and of the right boundary (`lrEntry`) exists, is an
active edge, consecutive edges are head-to-tail chained, vertices are pairwise distinct (the stages
are acyclic), both boundaries start at the source `0`, and `λ̂_0` is the first edge of the right
boundary.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- Tails along a chain of present edges of an acyclic stage are strictly ordered by reachability. -/
theorem tails_transGen {s : KState} (l : List ℕ)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false)
    (hch : ∀ i a b, l[i]? = some a → l[i+1]? = some b → (s.edge a).head = (s.edge b).tail) :
    ∀ (i' i a a' : ℕ), i < i' → l[i]? = some a → l[i']? = some a' →
      Relation.TransGen (KState.PR s) (s.edge a).tail (s.edge a').tail := by
  intro i'
  induction i' with
  | zero => intro i a a' h; omega
  | succ i' ih =>
    intro i a a' hi ha ha'
    have hlen : i' < l.length := by
      have := (List.getElem?_eq_some_iff.mp ha').1; omega
    set b := l[i'] with hb
    have hb' : l[i']? = some b := List.getElem?_eq_getElem hlen
    have hpr : KState.PR s (s.edge b).tail (s.edge a').tail := by
      refine ⟨b, (hl b (List.mem_of_getElem? hb')).1, (hl b (List.mem_of_getElem? hb')).2, rfl, ?_⟩
      exact hch i' b a' hb' ha'
    rcases Nat.lt_or_ge i i' with h | h
    · exact (ih i a b h ha hb').tail hpr
    · have : i = i' := by omega
      subst this
      rw [hb'] at ha
      rw [← Option.some.inj ha]
      exact Relation.TransGen.single hpr

theorem tails_inj {s : KState} (hac : KState.Acyc s) (l : List ℕ)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false)
    (hch : ∀ i a b, l[i]? = some a → l[i+1]? = some b → (s.edge a).head = (s.edge b).tail)
    {i i' a a' : ℕ} (ha : l[i]? = some a) (ha' : l[i']? = some a')
    (h : (s.edge a).tail = (s.edge a').tail) : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := tails_transGen l hl hch i' i a a' hlt ha ha'
    rw [h] at this
    exact hac _ this
  · have := tails_transGen l hl hch i i' a' a hlt ha' ha
    rw [← h] at this
    exact hac _ this

theorem LR_length_stageN (ζ : ℕ → Step) (k : ℕ) :
    ((stageN ζ k).LR.length : ℤ) = - walkMin (fun j => (ZwalkN ζ j).2) k + 1 := by
  have key := lemma_2_7_lengths_list ((List.range k).map ζ)
  rw [← stageN_eq_runSteps] at key
  have hlen : ((List.range k).map ζ).length = k := by simp
  rw [hlen] at key
  have hR : ∀ j ≤ k, Rw ((List.range k).map ζ) j = (ZwalkN ζ j).2 := by
    intro j hj; unfold Rw; rw [partSum_range _ _ _ hj]
  rw [walkMin_congr hR] at key
  exact key.2.1

theorem walkMin_le (f : ℕ → ℤ) {j n : ℕ} (h : j ≤ n) : walkMin f n ≤ f j :=
  Finset.inf'_le f (by simp; omega)

/-! ### Left boundary -/

theorem ulEntry_stage {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {n : ℕ} (hB : ζ ∈ quadB n)
    {t : ℕ} (ht : (t : ℤ) < (ZwalkN ζ n).1) :
    ∃ e, (stageN ζ n).UL[t]? = some e ∧ ulEntry ζ t = some e := by
  have hlen := (lengths_nonneg hL n).2
  have hlt : t < (stageN ζ n).UL.length := by omega
  exact ⟨_, List.getElem?_eq_getElem hlt, ulEntry_eq ζ hL hB ht (List.getElem?_eq_getElem hlt)⟩

/-- Data of the left boundary at a stage `n` with `B_n`: the first `L̂(n)` entries. -/
theorem leftBdy_stage {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {n : ℕ} (hB : ζ ∈ quadB n)
    {t : ℕ} (ht : (t : ℤ) < (ZwalkN ζ n).1) :
    ∃ e, (stageN ζ n).UL[t]? = some e ∧ ulEntry ζ t = some e ∧ IsActiveEdge ζ e ∧
      e < (stageN ζ n).E.length ∧ ((stageN ζ n).edge e).missing = false ∧
      leftBdyVtx ζ t = some ((stageN ζ n).edge e).tail ∧
      leftBdyVtx ζ (t + 1) = some ((stageN ζ n).edge e).head ∧
      edgeEnd ζ e false = some ((stageN ζ n).edge e).tail ∧
      edgeEnd ζ e true = some ((stageN ζ n).edge e).head := by
  have hS := inv_stageN ζ n
  have hq := qinv_stageN ζ n
  obtain ⟨e, he, hue⟩ := ulEntry_stage hL hB ht
  have hmem : e ∈ (stageN ζ n).UL := List.mem_of_getElem? he
  have helt : e < (stageN ζ n).E.length := hS.wf.lt e (by simp [hmem])
  have hmiss := hS.wf.ul e hmem
  have htail : edgeEnd ζ e false = some ((stageN ζ n).edge e).tail := by
    rw [edgeEnd_eq ζ helt false]; simp
  have hhead : edgeEnd ζ e true = some ((stageN ζ n).edge e).head := by
    rw [edgeEnd_eq ζ helt true]; simp
  refine ⟨e, he, hue, (isActiveEdge_iff ζ e).mpr ⟨n, helt, hmiss⟩, helt, hmiss, ?_, ?_, htail, hhead⟩
  · rcases t with _ | t0
    · have := (hS.L0 0 e he).mpr ⟨rfl, LL_nil hL n⟩
      rw [this]; simp [leftBdyVtx, endId_zero_false]
    · obtain ⟨e0, he0, hue0⟩ := ulEntry_stage hL hB (t := t0) (by omega)
      have hch := hq.ulchain t0 e0 e he0 he
      simp only [leftBdyVtx, hue0, Option.bind_some]
      rw [edgeEnd_eq ζ (hS.wf.lt e0 (by simp [List.mem_of_getElem? he0])) true]
      simp [hch]
  · simp only [leftBdyVtx, hue, Option.bind_some, hhead]

/-- The `n`-th stage chosen with `L̂(n) ≥ K` and `B_n`. -/
theorem exists_stage_L_ge {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) (K : ℕ) :
    ∃ n, ζ ∈ quadB n ∧ (K : ℤ) ≤ (ZwalkN ζ n).1 := by
  obtain ⟨n, -, -, hB, hK⟩ := exists_cutTime_L_ge hL hinf K
  exact ⟨n, hB, hK⟩

/-- The left boundary is an infinite path of active edges starting at the source `0`. -/
theorem leftBdy_path {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) (i : ℕ) :
    ∃ e v w, ulEntry ζ i = some e ∧ IsActiveEdge ζ e ∧ leftBdyVtx ζ i = some v ∧
      leftBdyVtx ζ (i + 1) = some w ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w := by
  obtain ⟨n, hB, hK⟩ := exists_stage_L_ge hL hinf (i + 1)
  obtain ⟨e, -, hue, hact, -, -, hv, hw, he1, he2⟩ := leftBdy_stage hL hB (t := i) (by omega)
  exact ⟨e, _, _, hue, hact, hv, hw, he1, he2⟩

theorem leftBdy_zero (ζ : ℕ → Step) : leftBdyVtx ζ 0 = some 0 := by
  simp [leftBdyVtx, endId_zero_false]

/-- The vertices of the left boundary are pairwise distinct. -/
theorem leftBdy_inj {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hinf : {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite) {i i' v : ℕ}
    (h : leftBdyVtx ζ i = some v) (h' : leftBdyVtx ζ i' = some v) : i = i' := by
  obtain ⟨n, hB, hK⟩ := exists_stage_L_ge hL hinf (max i i' + 1)
  obtain ⟨e, he, -, -, helt, hmiss, hv, -⟩ := leftBdy_stage hL hB (t := i) (by omega)
  obtain ⟨e', he', -, -, helt', hmiss', hv', -⟩ := leftBdy_stage hL hB (t := i') (by omega)
  have hS := inv_stageN ζ n
  have hq := qinv_stageN ζ n
  refine tails_inj (KState.good_stageN ζ n).acyc (stageN ζ n).UL
    (fun f hf => ⟨hS.wf.lt f (by simp [hf]), hS.wf.ul f hf⟩) hq.ulchain he he' ?_
  rw [h] at hv
  rw [h'] at hv'
  exact (Option.some.inj hv).symm.trans (Option.some.inj hv')

/-! ### Right boundary -/

theorem lrEntry_zero (ζ : ℕ → Step) : lrEntry ζ 0 = some (lamId ζ 0) := by
  have h := lrEntry_eq ζ (m := 0) (i := 0) (by simp [stageN, KState.init])
  rw [h]
  simp [stageN, KState.init, lamId, KState.active]

theorem eastVtx_zero (ζ : ℕ → Step) : eastVtx ζ 0 = some 0 := by
  simp [eastVtx, endId_zero_false]

theorem rightBdy_stage {ζ : ℕ → Step} {n : ℕ} {t : ℕ} (ht : t < (stageN ζ n).LR.length) :
    ∃ e, (stageN ζ n).LR[t]? = some e ∧ lrEntry ζ t = some e ∧ IsActiveEdge ζ e ∧
      e < (stageN ζ n).E.length ∧ ((stageN ζ n).edge e).missing = false ∧
      eastVtx ζ t = some ((stageN ζ n).edge e).tail ∧
      eastVtx ζ (t + 1) = some ((stageN ζ n).edge e).head ∧
      edgeEnd ζ e false = some ((stageN ζ n).edge e).tail ∧
      edgeEnd ζ e true = some ((stageN ζ n).edge e).head := by
  have hS := inv_stageN ζ n
  have hq := qinv2_stageN ζ n
  have hue : lrEntry ζ t = some (stageN ζ n).LR[t] := lrEntry_eq ζ ht
  set e := (stageN ζ n).LR[t] with hedef
  have he : (stageN ζ n).LR[t]? = some e := List.getElem?_eq_getElem ht
  have hmem : e ∈ (stageN ζ n).LR := List.getElem_mem ht
  have helt : e < (stageN ζ n).E.length := hS.wf.lt e (by simp [hmem])
  have hmiss := hS.wf.lr e hmem
  have htail : edgeEnd ζ e false = some ((stageN ζ n).edge e).tail := by
    rw [edgeEnd_eq ζ helt false]; simp
  have hhead : edgeEnd ζ e true = some ((stageN ζ n).edge e).head := by
    rw [edgeEnd_eq ζ helt true]; simp
  refine ⟨e, he, hue, (isActiveEdge_iff ζ e).mpr ⟨n, helt, hmiss⟩, helt, hmiss, ?_, ?_, htail, hhead⟩
  · rcases t with _ | t0
    · have h0 : (stageN ζ n).LR[0]? = some 0 := by
        have := lemma_2_7_mono_LR ζ (Nat.zero_le n)
        obtain ⟨l, hl⟩ := this
        simp [stageN, KState.init] at hl
        rw [← hl]; simp
      have he0 : e = 0 := by rw [he] at h0; exact Option.some.inj h0
      obtain ⟨-, h2, -⟩ := stageN_edge_old ζ (Nat.zero_le n) (show 0 < (stageN ζ 0).E.length by
        simp [stageN, KState.init])
      rw [he0, h2]
      simp [eastVtx, endId_zero_false, stageN, KState.init, KState.edge]
    · have ht0 : t0 < (stageN ζ n).LR.length := by omega
      have hue0 : lrEntry ζ t0 = some (stageN ζ n).LR[t0] := lrEntry_eq ζ ht0
      have hch := hq.lrchain t0 _ e (List.getElem?_eq_getElem ht0) he
      simp only [eastVtx, hue0, Option.bind_some]
      rw [edgeEnd_eq ζ (hS.wf.lt _ (by simp [List.getElem_mem ht0])) true]
      simp [hch]
  · simp only [eastVtx, hue, Option.bind_some, hhead]

theorem exists_stage_LR_ge {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (K : ℕ) :
    ∃ n, K + 1 ≤ (stageN ζ n).LR.length := by
  obtain ⟨n, hn⟩ := hR (-(K : ℤ))
  refine ⟨n, ?_⟩
  have h1 := LR_length_stageN ζ n
  have h2 := walkMin_le (fun j => (ZwalkN ζ j).2) (le_refl n)
  omega

/-- The right boundary is an infinite path of active edges starting at the source `0`. -/
theorem rightBdy_path {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (i : ℕ) :
    ∃ e v w, lrEntry ζ i = some e ∧ IsActiveEdge ζ e ∧ eastVtx ζ i = some v ∧
      eastVtx ζ (i + 1) = some w ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w := by
  obtain ⟨n, hn⟩ := exists_stage_LR_ge hR i
  obtain ⟨e, -, hue, hact, -, -, hv, hw, he1, he2⟩ := rightBdy_stage (ζ := ζ) (n := n) (t := i) (by omega)
  exact ⟨e, _, _, hue, hact, hv, hw, he1, he2⟩

/-- The vertices of the right boundary are pairwise distinct. -/
theorem rightBdy_inj {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) {i i' v : ℕ}
    (h : eastVtx ζ i = some v) (h' : eastVtx ζ i' = some v) : i = i' := by
  obtain ⟨n, hn⟩ := exists_stage_LR_ge hR (max i i')
  obtain ⟨e, he, -, -, helt, hmiss, hv, -⟩ := rightBdy_stage (ζ := ζ) (n := n) (t := i) (by omega)
  obtain ⟨e', he', -, -, helt', hmiss', hv', -⟩ := rightBdy_stage (ζ := ζ) (n := n) (t := i') (by omega)
  have hS := inv_stageN ζ n
  have hq := qinv2_stageN ζ n
  refine tails_inj (KState.good_stageN ζ n).acyc (stageN ζ n).LR
    (fun f hf => ⟨hS.wf.lt f (by simp [hf]), hS.wf.lr f hf⟩) hq.lrchain he he' ?_
  rw [h] at hv
  rw [h'] at hv'
  exact (Option.some.inj hv).symm.trans (Option.some.inj hv')

end BipolarBusemann.Internal.Quadrant

end
