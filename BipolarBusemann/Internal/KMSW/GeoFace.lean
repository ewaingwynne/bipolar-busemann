module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoEast
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.KMSW.Lengths

/-!
# KMSW procedure: the geometric invariant `Geo` under `stepFace`, and along runs
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- A forward path through consecutive edge ids `c, c+1, ...` along a vertex sequence `f`. -/
theorem FW.range_chain (s : KState) (c n : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < n, (s.edge (c + i)).tail = f i ∧ (s.edge (c + i)).head = f (i + 1)) :
    s.FW (f 0) ((List.range n).map (c + ·)) (f n) := by
  induction n with
  | zero => simp [FW_nil_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, FW_append_iff]
    refine ⟨f n, ih (fun i hi => h i (by omega)), ?_⟩
    simp only [List.map_cons, List.map_nil]
    rw [FW_singleton_iff]
    exact ⟨(h n (by omega)).1, (h n (by omega)).2⟩

theorem Geo.stepFace {s : KState} (hi : Inv s) (hg : Geo s) (x y : ℕ) : Geo (s.stepFace x y) := by
  have hw := hi.wf
  have hUL0 := hw.ne
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => face_old s x y hf
  have hnR := fun i (hi : i < fm s x) => face_nR s x y hi
  have hlam := face_lam s x y
  have hmR := fun i (hi : i < y) => face_mR s x y hi
  have hlen := face_len s x y
  have hUL' := stepFace_UL s x y
  have hUR' := stepFace_UR s x y
  have hLR' := stepFace_LR s x y
  have hLL' := stepFace_LL s x y
  have hnv' := stepFace_nv s x y
  have hfa' := stepFace_faces s x y
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  have hmj : 0 < fm s x → fj s x = 0 := faceM_pos
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  have htold : ft s = t1 := FW.head_active hUL0 h1
  -- decompose `UL`
  obtain ⟨c0, rest, hdrop⟩ : ∃ c0 rest, s.UL.drop (fj s x) = c0 :: rest :=
    ⟨s.UL[fj s x], s.UL.drop (fj s x + 1), List.drop_eq_getElem_cons hjk⟩
  have hfu : fu s x = (s.edge c0).tail := by
    unfold fu; rw [hdrop]; rfl
  have h1' := h1
  rw [← List.take_append_drop (fj s x) s.UL, FW_append_iff, hdrop] at h1'
  obtain ⟨cc, hcc1, hcc2⟩ := h1'
  rw [FW_cons_iff] at hcc2
  have hcc : cc = fu s x := by rw [hfu]; exact hcc2.1.symm
  subst hcc
  have hlamE : (s.stepFace x y).edge (s.E.length + fm s x) =
      ⟨if 0 < fm s x then s.nv else fu s x, if 0 < y then s.nv + fm s x else ft s, false⟩ := by
    rw [hlam]; rfl
  have hcongr : ∀ {l : List ℕ} {a b : ℕ}, (∀ e ∈ l, e < s.E.length) →
      ((s.stepFace x y).FW a l b ↔ s.FW a l b) := by
    intro l a b hl
    exact FW.congr (fun e he => by rw [hold e (hl e he)]; exact ⟨rfl, rfl⟩)
  have hULtake : ∀ e ∈ s.UL.take (fj s x), e < s.E.length :=
    fun e he => hw.ul_lt e (List.mem_of_mem_take he)
  have hULdrop : ∀ e ∈ s.UL.drop (fj s x), e < s.E.length :=
    fun e he => hw.ul_lt e (List.mem_of_mem_drop he)
  -- the new vertex chains
  have hnRchain : ∀ _ : 0 < fm s x, (s.stepFace x y).FW s.nv
      ((List.range (fm s x)).map (s.E.length + ·)) (fu s x) := by
    intro hm
    have := FW.range_chain (s.stepFace x y) s.E.length (fm s x)
      (fun i => if i < fm s x then s.nv + i else fu s x) (fun i hi => by
        rw [hnR i hi]
        refine ⟨by simp [hi], ?_⟩
        by_cases h' : i + 1 < fm s x <;> simp [h'] <;> omega)
    simpa [hm] using this
  have hmRchain : (s.stepFace x y).FW (if 0 < y then s.nv + fm s x else ft s)
      ((List.range y).map (s.E.length + fm s x + 1 + ·)) (ft s) := by
    by_cases hy : 0 < y
    · have := FW.range_chain (s.stepFace x y) (s.E.length + fm s x + 1) y
        (fun i => if i < y then s.nv + fm s x + i else ft s) (fun i hi => by
          rw [hmR i hi]
          refine ⟨by simp [hi], ?_⟩
          by_cases h' : i + 1 < y <;> simp [h'] <;> omega)
      simpa [hy] using this
    · have : y = 0 := by omega
      subst this; simp [FW_nil_iff]
  have hlamFW : ∀ a b, (s.stepFace x y).FW a [s.E.length + fm s x] b ↔
      (a = if 0 < fm s x then s.nv else fu s x) ∧ (b = if 0 < y then s.nv + fm s x else ft s) := by
    intro a b
    rw [FW_singleton_iff, hlamE]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  -- the start vertex of the new face
  have hnRsf : (s.stepFace x y).FW (if 0 < fm s x then s.nv else fu s x)
      ((List.range (fm s x)).map (s.E.length + ·)) (fu s x) := by
    by_cases hm : 0 < fm s x
    · simpa [hm] using hnRchain hm
    · have : fm s x = 0 := by omega
      simp [this, FW_nil_iff]
  have hdropFW : (s.stepFace x y).FW (fu s x) (s.UL.drop (fj s x)) (ft s) := by
    rw [hcongr hULdrop, hdrop, htold, FW_cons_iff]
    exact ⟨hcc2.1, hcc2.2⟩
  have hex : ∃ a0' t1' t2' b', (s.stepFace x y).FW a0' (s.stepFace x y).UL t1' ∧
      (s.stepFace x y).FW t1' (s.stepFace x y).UR t2' ∧
      (s.stepFace x y).FW a0' (s.stepFace x y).LL b' ∧ (s.stepFace x y).FW b' (s.stepFace x y).LR t2' := by
    refine ⟨if 0 < fm s x then s.nv else a0, if 0 < y then s.nv + fm s x else ft s, t2, b, ?_, ?_, ?_, ?_⟩
    · rw [hUL', FW_append_iff]
      by_cases hm : 0 < fm s x
      · have hj0 := hmj hm
        refine ⟨s.nv, ?_, ?_⟩
        · rw [hj0, List.take_zero]; simp [hm, FW_nil_iff]
        · rw [hlamFW]; exact ⟨by simp [hm], rfl⟩
      · refine ⟨fu s x, ?_, ?_⟩
        · simp only [hm, ite_false]; exact (hcongr hULtake).mpr hcc1
        · rw [hlamFW]; exact ⟨by simp [hm], rfl⟩
    · rw [hUR', FW_append_iff]
      refine ⟨ft s, hmRchain, ?_⟩
      rw [htold]; exact (hcongr hw.ur_lt).mpr h2
    · rw [hLL', FW_append_iff]
      by_cases hm : 0 < fm s x
      · have hj0 := hmj hm
        have ha0 : a0 = fu s x := by
          rw [hj0] at hcc1; simpa [FW_nil_iff] using hcc1
        refine ⟨fu s x, by simpa [hm] using hnRchain hm, ?_⟩
        rw [← ha0]; exact (hcongr hw.ll_lt).mpr h3
      · have : fm s x = 0 := by omega
        refine ⟨a0, by simp [this, FW_nil_iff], (hcongr hw.ll_lt).mpr h3⟩
    · rw [hLR']; exact (hcongr hw.lr_lt).mpr h4
  refine ⟨hex, ?_, ?_, ?_, ?_, ?_⟩
  · intro rl hrl
    rw [hfa'] at hrl
    rcases List.mem_append.mp hrl with hrl | hrl
    · obtain ⟨a, t, ha, hb⟩ := hg.faces rl hrl
      have hlt := hw.face_lt hrl
      exact ⟨a, t, (hcongr (fun e he => hlt e (by simp [he]))).mpr ha,
        (hcongr (fun e he => hlt e (by simp [he]))).mpr hb⟩
    · rw [List.mem_singleton] at hrl
      subst hrl
      refine ⟨if 0 < fm s x then s.nv else fu s x, ft s, ?_, ?_⟩
      · simp only
        rw [FW_append_iff]; exact ⟨fu s x, hnRsf, hdropFW⟩
      · simp only [List.map_cons] 
        rw [FW_cons_iff, hlamE]
        refine ⟨rfl, ?_⟩
        simpa using hmRchain
  · intro rl hrl
    rw [hfa'] at hrl
    rcases List.mem_append.mp hrl with hrl | hrl
    · exact hg.faceNe rl hrl
    · rw [List.mem_singleton] at hrl
      subst hrl
      simp only [ne_eq, List.append_eq_nil_iff, not_and]
      intro _ hd
      rw [hdrop] at hd; simp at hd
  · intro f hf hm
    rw [hlen] at hf
    by_cases hfo : f < s.E.length
    · rw [hold f hfo] at hm
      rcases hg.miss f hfo hm with h | h
      · left; rw [hUR']; exact List.mem_append_right _ h
      · right; rw [hLL']; exact List.mem_append_right _ h
    · by_cases hf2 : f < s.E.length + fm s x
      · right; rw [hLL', List.mem_append]; left
        exact List.mem_map.mpr ⟨f - s.E.length, List.mem_range.mpr (by omega), by omega⟩
      · by_cases hf3 : f = s.E.length + fm s x
        · subst hf3; rw [hlamE] at hm; simp at hm
        · left; rw [hUR', List.mem_append]; left
          exact List.mem_map.mpr ⟨f - (s.E.length + fm s x + 1), List.mem_range.mpr (by omega), by omega⟩
  · intro v hv
    rw [hnv'] at hv
    by_cases hv1 : v < s.nv
    · obtain ⟨f, hf, hfv⟩ := hg.surj v hv1
      exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩
    · by_cases hv2 : v < s.nv + fm s x
      · refine ⟨s.E.length + (v - s.nv), by omega, Or.inl ?_⟩
        rw [hnR _ (by omega)]; simp only; omega
      · refine ⟨s.E.length + fm s x + 1 + (v - s.nv - fm s x), by omega, Or.inl ?_⟩
        rw [hmR _ (by omega)]; simp only; omega
  · rw [hnv', hfa', hlen]; have := hg.count; simp only [List.length_append, List.length_singleton]; omega

theorem Geo.step {s : KState} (hi : Inv s) (hg : Geo s) (t : Step) : Geo (s.step t) := by
  cases t with
  | east =>
    show Geo s.stepEast
    cases hUR : s.UR with
    | nil => exact Geo.stepEast_nil hi hg hUR
    | cons e UR' => exact Geo.stepEast_cons hi hg hUR
  | face x y => exact Geo.stepFace hi hg x y

/-- The geometric invariant holds along every run of the procedure. -/
theorem geo_runSteps (w : List Step) : Geo (runSteps w) := by
  induction w using List.reverseRecOn with
  | nil => exact Geo.init
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    exact Geo.step (inv_runSteps w) ih t

end KState

end BipolarBusemann

end
