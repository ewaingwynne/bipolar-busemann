module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TShift
public import BipolarBusemann.Internal.Section4.Lemma412RIdx
public import BipolarBusemann.Internal.Section4.RigidTkSlice
public import BipolarBusemann.Internal.Section4.RigidHdetStructCover
public import BipolarBusemann.Internal.Section4.PlaneRotSet
public import BipolarBusemann.Internal.Section4.Lemma45BallShift
public import BipolarBusemann.Internal.Section4.Lemma412QClass

/-!
# `HGReindex` (packet T6bF-2), part R4: finite restrictions along the shift of the stages

`ksubDM_iff_embV`: let `EmbV s S π ψ` be an embedding of a stage `s` into a stage `S` (the stage `K` of the walk
started at `n`, into the stage `n + K` of the walk started at `0`).  A finite set `D` of edges of `s` whose flags
agree with those of the images, and the image `π '' D`, have the same finite restrictions: `M` is a `KSubDM`
restriction of `s` to `D` (root dart `o`) iff it is one of `S` to `π '' D` (root dart `pD π o`).  The forward
direction is the transport of the first returns, `EmbV.firstRet_set` (the extra darts of `S` are not in `π '' D`);
the backward direction uses the uniqueness of the first return.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter DirectedDistances.PlanarMap BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball

theorem exists_embDartEquiv {s S : KState} {π ψ : ℕ → ℕ} (h : EmbV s S π ψ) {D : Set ℕ}
    (hD : ∀ e ∈ D, e < s.E.length) :
    ∃ Ψ : {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} ≃
        {d : ℕ // d < 2 * S.E.length ∧ d / 2 ∈ π '' D}, ∀ d, (Ψ d).1 = pD π d.1 := by
  have hmem : ∀ d : {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D},
      pD π d.1 < 2 * S.E.length ∧ pD π d.1 / 2 ∈ π '' D := fun d =>
    ⟨pD_lt h.emb.lt d.2.1, by rw [pD_div]; exact ⟨d.1 / 2, d.2.2, rfl⟩⟩
  have hbij : Function.Bijective (fun d : {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} =>
      (⟨pD π d.1, hmem d⟩ : {d : ℕ // d < 2 * S.E.length ∧ d / 2 ∈ π '' D})) := by
    constructor
    · intro d d' hdd
      have h1 : pD π d.1 = pD π d'.1 := congrArg Subtype.val hdd
      exact Subtype.ext (pD_inj_of_einj h.einj d.2.1 d'.2.1 h1)
    · rintro ⟨d', hd'l, e, he, hee⟩
      refine ⟨⟨2 * e + d' % 2, by have := hD e he; omega, by
        rw [show (2 * e + d' % 2) / 2 = e by omega]; exact he⟩, ?_⟩
      apply Subtype.ext
      change pD π (2 * e + d' % 2) = d'
      unfold pD
      rw [show (2 * e + d' % 2) / 2 = e by omega, hee]
      omega
  exact ⟨Equiv.ofBijective _ hbij, fun d => rfl⟩

theorem ksubDM_iff_embV {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (h : EmbV s S π ψ) {D : Set ℕ} (hD : ∀ e ∈ D, e < s.E.length)
    (hflag : ∀ e ∈ D, (s.E[e]?.map ERec.missing = some true ↔ S.E[π e]?.map ERec.missing = some true))
    {o : ℕ} (ho : o < 2 * s.E.length ∧ o / 2 ∈ D) {N : ℕ} (M : DirectedMapWithMissing (Fin N)) :
    Nonempty (KSubDM s D ∅ o M) ↔ Nonempty (KSubDM S (π '' D) ∅ (pD π o) M) := by
  classical
  obtain ⟨Ψ, hΨ⟩ := exists_embDartEquiv h hD
  have hT1 : ∀ d, d < 2 * s.E.length → True →
      ((pD π d) / 2 ∈ π '' D ↔ d / 2 ∈ D) := by
    intro d hd _
    rw [pD_div]
    constructor
    · rintro ⟨e, he, hee⟩
      have := h.einj e (d / 2) (hD e he) (by omega) hee
      rw [← this]; exact he
    · intro hh; exact ⟨_, hh, rfl⟩
  have hT2 : ∀ d', d' < 2 * S.E.length → (∃ w, True ∧ S.vt d' = ψ w) → d' / 2 ∈ π '' D →
      ∃ d, d < 2 * s.E.length ∧ d' = pD π d := by
    rintro d' - - ⟨e, he, hee⟩
    refine ⟨2 * e + d' % 2, by have := hD e he; omega, ?_⟩
    unfold pD
    rw [show (2 * e + d' % 2) / 2 = e by omega, hee]
    omega
  -- forward first-return transport
  have hfwd : ∀ {d m y : ℕ}, d < 2 * s.E.length → 0 < m → s.rotIter? m d = some y →
      (∀ j, 0 < j → j < m → ∀ z, s.rotIter? j d = some z → ¬ (z / 2 ∈ D)) →
      ∃ m', 0 < m' ∧ S.rotIter? m' (pD π d) = some (pD π y) ∧
        ∀ j, 0 < j → j < m' → ∀ z, S.rotIter? j (pD π d) = some z → ¬ (z / 2 ∈ π '' D) :=
    fun hd hm hy hmin => h.firstRet_set hs hS hq (Ts := fun z => z / 2 ∈ D)
      (TS := fun z => z / 2 ∈ π '' D) (V := fun _ => True) hT1 hT2 hd trivial hm hy hmin
  have hflag' : ∀ e ∈ D, ((s.E[e]?.map ERec.missing) = some true ↔
      (S.E[π e]?.map ERec.missing) = some true) := hflag
  constructor
  · rintro ⟨K⟩
    refine ⟨⟨K.e.trans Ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x
      change (Ψ (K.e (M.edgeInv x))).1 = (Ψ (K.e x)).1 ^^^ 1
      rw [hΨ, hΨ, K.edgeInv, pD_xor1]
    · intro x
      obtain ⟨m, hm, hr1, hmin⟩ := K.rot x
      have hdl := (K.e x).2.1
      obtain ⟨m', hm', hr2, hmin2⟩ := hfwd hdl hm hr1 (by
        intro j hj hjm z hz hzD
        exact hmin j hj hjm z hz ⟨(rotIter_vt hs j _ hdl z hz).1, hzD⟩)
      have e0 : (Ψ (K.e x)).1 = pD π (K.e x).1 := hΨ _
      refine ⟨m', hm', ?_, fun j hj hjm z hz hzz => hmin2 j hj hjm z (by
        change S.rotIter? j (Ψ (K.e x)).1 = some z at hz
        rwa [e0] at hz) hzz.2⟩
      change S.rotIter? m' (Ψ (K.e x)).1 = some (Ψ (K.e (M.rot x))).1
      rw [hΨ, hΨ]; exact hr2
    · intro x
      change M.missing x ↔ ((Ψ (K.e x)).1 / 2 ∈ (∅ : Set ℕ) ∨
        S.E[(Ψ (K.e x)).1 / 2]?.map ERec.missing = some true)
      rw [hΨ, pD_div, K.missing x]
      have := hflag' _ (K.e x).2.2
      simp only [Set.mem_empty_iff_false, false_or]
      exact this
    · intro x
      change M.tail x ↔ ((Ψ (K.e x)).1 % 2 = 0 ∧ ¬ M.missing x)
      rw [hΨ, pD_mod]
      exact K.tail x
    · change (Ψ (K.e M.outer)).1 = pD π o
      rw [hΨ, K.outer]
  · rintro ⟨K'⟩
    let e' : Fin N ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} := K'.e.trans Ψ.symm
    have he' : ∀ x, pD π (e' x).1 = (K'.e x).1 := by
      intro x
      rw [← hΨ]
      exact congrArg Subtype.val (Ψ.apply_symm_apply (K'.e x))
    have hinj : ∀ {a b : ℕ}, a < 2 * s.E.length → b < 2 * s.E.length → pD π a = pD π b → a = b :=
      fun ha hb hab => pD_inj_of_einj h.einj ha hb hab
    refine ⟨⟨e', ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x
      apply hinj (e' (M.edgeInv x)).2.1 (xor1_lt (e' x).2.1)
      rw [he', pD_xor1, he', K'.edgeInv]
    · intro x
      have hdl := (e' x).2.1
      let X : Fin (2 * s.E.length) := ⟨(e' x).1, hdl⟩
      obtain ⟨j, hj, hPj, hminj⟩ := exists_first_return (kmapCM s hs).rot
        (fun z : Fin (2 * s.E.length) => z.1 / 2 ∈ D) X (e' x).2.2
      have hrot : ∀ i, s.rotIter? i (e' x).1 = some (((kmapCM s hs).rot ^ i) X).1 :=
        fun i => rotIter_eq_pow_bh3 hs i X
      obtain ⟨m', hm', hr2, hmin2⟩ := hfwd hdl hj (hrot j) (by
        intro i hi hij z hz hzD
        rw [hrot i] at hz
        have hz' : (((kmapCM s hs).rot ^ i) X).1 = z := Option.some.inj hz
        exact hminj i hi hij (by rw [show (((kmapCM s hs).rot ^ i) X).1 = z from hz']; exact hzD))
      obtain ⟨m, hm, hr1, hmin1⟩ := K'.rot x
      rw [← he' x] at hr1 hmin1
      have hyl := (((kmapCM s hs).rot ^ j) X).2
      have hy1 : pD π (((kmapCM s hs).rot ^ j) X).1 < 2 * S.E.length ∧
          pD π (((kmapCM s hs).rot ^ j) X).1 / 2 ∈ π '' D := by
        refine ⟨pD_lt h.emb.lt hyl, ?_⟩
        rw [pD_div]; exact ⟨_, hPj, rfl⟩
      have hy2 : (K'.e (M.rot x)).1 < 2 * S.E.length ∧ (K'.e (M.rot x)).1 / 2 ∈ π '' D :=
        (K'.e (M.rot x)).2
      have heq := firstRet_unique hr1 hr2 hy2 hy1 hmin1
        (fun i hi him z hz hzz => hmin2 i hi him z hz hzz.2) hm hm'
      have hy3 : (((kmapCM s hs).rot ^ j) X).1 = (e' (M.rot x)).1 :=
        hinj hyl (e' (M.rot x)).2.1 (by rw [he', ← heq])
      refine ⟨j, hj, ?_, ?_⟩
      · rw [hrot j, hy3]
      · intro i hi hij z hz hzz
        rw [hrot i] at hz
        have hz' : (((kmapCM s hs).rot ^ i) X).1 = z := Option.some.inj hz
        exact hminj i hi hij (by rw [show (((kmapCM s hs).rot ^ i) X).1 = z from hz']; exact hzz.2)
    · intro x
      change M.missing x ↔ ((e' x).1 / 2 ∈ (∅ : Set ℕ) ∨ s.E[(e' x).1 / 2]?.map ERec.missing = some true)
      have h1 := K'.missing x
      rw [← he' x, pD_div] at h1
      have := hflag' _ (e' x).2.2
      simp only [Set.mem_empty_iff_false, false_or] at h1 ⊢
      exact h1.trans this.symm
    · intro x
      change M.tail x ↔ ((e' x).1 % 2 = 0 ∧ ¬ M.missing x)
      have h1 := K'.tail x
      rw [← he' x, pD_mod] at h1
      exact h1
    · change (e' M.outer).1 = o
      apply hinj (e' M.outer).2.1 ho.1
      rw [he', K'.outer]

/-- The image in `M_{0,∞}` of a set `D` of edges of `M_{n,∞}`: `λ'_j ↦ λ_{n + j}`. -/
def shiftSet (ξ : ℤ → Step) (n : ℕ) (D : Set ℕ) : Set ℕ :=
  {e | ∃ j, lamId (shiftSeq ξ (n : ℤ)) j ∈ D ∧ lamId (shiftSeq ξ 0) (n + j) = e}

variable {ξ : ℤ → Step} {n : ℕ}

/-- The per-stage equivalence of finite restrictions along the shift. -/
theorem ksubDM_shift_iff {D : Set ℕ} (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ (n : ℤ)) e)
    {K1 : ℕ} (hK1 : ∀ e ∈ D, ∃ t ≤ K1, lamId (shiftSeq ξ (n : ℤ)) t = e) {i0 b : ℕ}
    (hi0 : lamId (shiftSeq ξ (n : ℤ)) i0 ∈ D) (hb : b < 2) (hi0K : i0 ≤ K1) {K : ℕ} (hK : K1 ≤ K)
    {N : ℕ} (M : DirectedMapWithMissing (Fin N)) :
    Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) K) D ∅ (2 * lamId (shiftSeq ξ (n : ℤ)) i0 + b) M) ↔
    Nonempty (KSubDM (stageN (shiftSeq ξ 0) (n + K)) (shiftSet ξ n D) ∅
      (2 * lamId (shiftSeq ξ 0) (n + i0) + b) M) := by
  classical
  set ζ := shiftSeq ξ (n : ℤ) with hζ
  set ζ' := shiftSeq ξ 0 with hζ'
  have hshift : ∀ i, ζ' (n + i) = ζ i := fun i => shiftSeq_zero_add ξ n i
  obtain ⟨π, ψ, hE, hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') n hshift K
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (n + K)
  have hq : QExtra (stageN ζ K) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hDlt : ∀ e ∈ D, e < (stageN ζ K).E.length := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := hK1 e he
    exact lamId_lt_ext ζ (ht.trans hK)
  have himg : π '' D = shiftSet ξ n D := by
    ext e
    constructor
    · rintro ⟨e0, he0, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hK1 e0 he0
      exact ⟨t, he0, (hlam t (ht.trans hK)).symm ▸ rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨t, ht, htj⟩ := hK1 _ hj
      have := lamId_inj ζ htj
      subst this
      exact ⟨_, hj, hlam t (ht.trans hK)⟩
  have hflag : ∀ e ∈ D, ((stageN ζ K).E[e]?.map ERec.missing = some true ↔
      (stageN ζ' (n + K)).E[π e]?.map ERec.missing = some true) := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := hK1 e he
    have htK : t ≤ K := ht.trans hK
    have hp1 : ((stageN ζ K).edge (lamId ζ t)).missing = false :=
      stageN_present ζ htK (lamId_lt ζ t) (lamId_present ζ t)
    rw [hlam t htK]
    have hp2 : ((stageN ζ' (n + K)).edge (lamId ζ' (n + t))).missing = false :=
      stageN_present ζ' (show n + t ≤ n + K by omega) (lamId_lt ζ' _) (lamId_present ζ' _)
    have c1 : ¬ ((stageN ζ K).E[lamId ζ t]?.map ERec.missing = some true) := by
      have := edge_missing_iff (s := stageN ζ K) (d := 2 * lamId ζ t) (by have := lamId_lt_ext ζ htK; omega)
      rw [show 2 * lamId ζ t / 2 = lamId ζ t by omega] at this
      rw [this, hp1]; simp
    have c2 : ¬ ((stageN ζ' (n + K)).E[lamId ζ' (n + t)]?.map ERec.missing = some true) := by
      have := edge_missing_iff (s := stageN ζ' (n + K)) (d := 2 * lamId ζ' (n + t))
        (by have := lamId_lt_ext ζ' (show n + t ≤ n + K by omega); omega)
      rw [show 2 * lamId ζ' (n + t) / 2 = lamId ζ' (n + t) by omega] at this
      rw [this, hp2]; simp
    exact ⟨fun h => absurd h c1, fun h => absurd h c2⟩
  have ho : 2 * lamId ζ i0 + b < 2 * (stageN ζ K).E.length ∧ (2 * lamId ζ i0 + b) / 2 ∈ D := by
    refine ⟨by have := lamId_lt_ext ζ (hi0K.trans hK); omega, ?_⟩
    rw [show (2 * lamId ζ i0 + b) / 2 = lamId ζ i0 by omega]; exact hi0
  have := ksubDM_iff_embV hs hS hq hE hDlt hflag ho M
  rw [himg] at this
  have hroot : pD π (2 * lamId ζ i0 + b) = 2 * lamId ζ' (n + i0) + b := by
    unfold pD
    rw [show (2 * lamId ζ i0 + b) / 2 = lamId ζ i0 by omega, show (2 * lamId ζ i0 + b) % 2 = b by omega,
      hlam i0 (hi0K.trans hK)]
  rwa [hroot] at this

/-- **Shift of the class of a finite restriction.**  The class of the eventual finite restrictions of
`M_{n,∞}` to a set `D` of its active edges, rooted at `2 λ'_{i0} + b`, equals that of `M_{0,∞}` to the shifted set
`shiftSet ξ n D`, rooted at `2 λ_{n + i0} + b`. -/
theorem ofRel_ksubDM_shift {D : Set ℕ} (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ (n : ℤ)) e) {i0 b : ℕ}
    (hi0 : lamId (shiftSeq ξ (n : ℤ)) i0 ∈ D) (hb : b < 2) :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) k) D ∅
        (2 * lamId (shiftSeq ξ (n : ℤ)) i0 + b) M)) =
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ 0) k) (shiftSet ξ n D) ∅
        (2 * lamId (shiftSeq ξ 0) (n + i0) + b) M)) := by
  classical
  have hexD : ∀ e ∈ D, ∃ K, e < (stageN (shiftSeq ξ (n : ℤ)) K).E.length := by
    intro e he; obtain ⟨i, rfl⟩ := hact e he; exact ⟨i, lamId_lt _ i⟩
  have hexD' : ∀ e ∈ shiftSet ξ n D, ∃ K, e < (stageN (shiftSeq ξ 0) K).E.length := by
    rintro e ⟨j, -, rfl⟩; exact ⟨n + j, lamId_lt _ _⟩
  -- finiteness from the existence of restrictions
  have hfinD : ∀ {N : ℕ} (M : DirectedMapWithMissing (Fin N)),
      ((∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) k) D ∅
        (2 * lamId (shiftSeq ξ (n : ℤ)) i0 + b) M)) ∨
       (∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ 0) k) (shiftSet ξ n D) ∅
        (2 * lamId (shiftSeq ξ 0) (n + i0) + b) M))) → D.Finite := by
    intro N M H
    rcases H with H | H
    · obtain ⟨k1, hk1⟩ := ksubDM_bound hexD H
      exact (Set.finite_lt_nat (stageN (shiftSeq ξ (n : ℤ)) k1).E.length).subset hk1
    · obtain ⟨k1, hk1⟩ := ksubDM_bound hexD' H
      have hfin' : (shiftSet ξ n D).Finite := (Set.finite_lt_nat _).subset hk1
      have hpre : {j | lamId (shiftSeq ξ 0) (n + j) ∈ shiftSet ξ n D}.Finite :=
        Set.Finite.preimage (f := fun j => lamId (shiftSeq ξ 0) (n + j))
          (fun a _ b _ h => by have := lamId_inj _ h; omega) hfin'
      have h2 : D ⊆ (fun j => lamId (shiftSeq ξ (n : ℤ)) j) '' {j | lamId (shiftSeq ξ 0) (n + j) ∈ shiftSet ξ n D} := by
        intro e he
        obtain ⟨j, rfl⟩ := hact e he
        exact ⟨j, ⟨j, he, rfl⟩, rfl⟩
      exact (hpre.image _).subset h2
  have key : ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N)),
      (∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) k) D ∅
        (2 * lamId (shiftSeq ξ (n : ℤ)) i0 + b) M)) ↔
      (∀ᶠ k in atTop, Nonempty (KSubDM (stageN (shiftSeq ξ 0) k) (shiftSet ξ n D) ∅
        (2 * lamId (shiftSeq ξ 0) (n + i0) + b) M)) := by
    intro N M
    by_cases hfin : D.Finite
    · -- bound the indices of `D`
      have hidx : ∃ K1, i0 ≤ K1 ∧ ∀ e ∈ D, ∃ t ≤ K1, lamId (shiftSeq ξ (n : ℤ)) t = e := by
        have hf : ((fun j => lamId (shiftSeq ξ (n : ℤ)) j) ⁻¹' D).Finite :=
          Set.Finite.preimage (fun a _ b _ h => lamId_inj _ h) hfin
        obtain ⟨K1, hK1⟩ := hf.bddAbove
        refine ⟨max K1 i0, le_max_right _ _, fun e he => ?_⟩
        obtain ⟨t, rfl⟩ := hact e he
        exact ⟨t, (hK1 he).trans (le_max_left _ _), rfl⟩
      obtain ⟨K1, hi0K, hK1⟩ := hidx
      have hpt : ∀ K, K1 ≤ K → (Nonempty (KSubDM (stageN (shiftSeq ξ (n : ℤ)) K) D ∅
          (2 * lamId (shiftSeq ξ (n : ℤ)) i0 + b) M) ↔
          Nonempty (KSubDM (stageN (shiftSeq ξ 0) (n + K)) (shiftSet ξ n D) ∅
          (2 * lamId (shiftSeq ξ 0) (n + i0) + b) M)) := fun K hK =>
        ksubDM_shift_iff hact hK1 hi0 hb hi0K hK M
      rw [Filter.eventually_atTop, Filter.eventually_atTop]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨n + max a K1, fun k hk => ?_⟩
        obtain ⟨K, rfl⟩ : ∃ K, k = n + K := ⟨k - n, by omega⟩
        exact (hpt K (by omega)).1 (ha K (by omega))
      · rintro ⟨a, ha⟩
        refine ⟨max a K1, fun K hK => ?_⟩
        exact (hpt K (by omega)).2 (ha (n + K) (by omega))
    · constructor
      · intro H; exact absurd (hfinD M (Or.inl H)) hfin
      · intro H; exact absurd (hfinD M (Or.inr H)) hfin
  congr 1
  funext Nm M
  exact propext (key Nm M)

end BipolarBusemann.Internal.Section4

end
