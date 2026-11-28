module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab2
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab5
public import BipolarBusemann.Internal.Section4.Prop41LawFreezeAE
public import BipolarBusemann.Internal.Section4.BetaVtx

/-!
# Prop 4.1 (packet B5a): ball limits of restrictions with flagged edges

`p41_exists_ksub` and `p41_ksub_ball_eq` are the versions of `exists_ksub` and `ksub_ball_eq` with a set
`Xm` of edges flagged missing.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.CutGlue

/-- `kRF` with the edges of `Xm` additionally flagged missing. -/
def kRFX (s : KState) (hs : KState.Good s) (Xm : Set ℕ) (r0 : Fin (2 * s.E.length)) :
    RFMapOn (Fin (2 * s.E.length)) where
  edgeInv := (kRF s hs r0).edgeInv
  inv_invol := (kRF s hs r0).inv_invol
  inv_ne := (kRF s hs r0).inv_ne
  rot := (kRF s hs r0).rot
  missing d := (s.edge (d.1 / 2)).missing || decide (d.1 / 2 ∈ Xm)
  tail d := decide (d.1 % 2 = 0 ∧ ((s.edge (d.1 / 2)).missing || decide (d.1 / 2 ∈ Xm)) = false)
  missing_inv d := by
    show ((s.edge (d.1 / 2)).missing || decide (d.1 / 2 ∈ Xm)) =
      ((s.edge ((d.1 ^^^ 1) / 2)).missing || decide (((d.1 ^^^ 1) / 2) ∈ Xm))
    rw [KState.xor1_div]
  tail_missing d h := by simp [h]
  tail_inv d h := by
    have h : ((s.edge (d.1 / 2)).missing || decide (d.1 / 2 ∈ Xm)) = false := h
    have hm' : ((s.edge ((d.1 ^^^ 1) / 2)).missing || decide (((d.1 ^^^ 1) / 2) ∈ Xm)) = false := by
      rw [KState.xor1_div]; exact h
    show decide (d.1 % 2 = 0 ∧ ((s.edge (d.1 / 2)).missing || decide (d.1 / 2 ∈ Xm)) = false) =
      !decide ((d.1 ^^^ 1) % 2 = 0 ∧
        ((s.edge ((d.1 ^^^ 1) / 2)).missing || decide (((d.1 ^^^ 1) / 2) ∈ Xm)) = false)
    have := xor1_mod_ne d.1
    by_cases h2 : d.1 % 2 = 0
    · have h3 : ¬ (d.1 ^^^ 1) % 2 = 0 := by omega
      rw [decide_eq_true ⟨h2, h⟩, decide_eq_false (fun hh => h3 hh.1)]; rfl
    · have h3 : (d.1 ^^^ 1) % 2 = 0 := by omega
      rw [decide_eq_false (fun hh => h2 hh.1), decide_eq_true ⟨h3, hm'⟩]; rfl
  root := r0

theorem kRFX_edgeInv_val {s : KState} (hs : KState.Good s) {Xm : Set ℕ} (r0 : Fin (2 * s.E.length))
    (d : Fin (2 * s.E.length)) : ((kRFX s hs Xm r0).edgeInv d).1 = d.1 ^^^ 1 := rfl

theorem rotIter_kRFX {s : KState} (hs : KState.Good s) {Xm : Set ℕ} (r0 : Fin (2 * s.E.length))
    (j : ℕ) (d : Fin (2 * s.E.length)) :
    s.rotIter? j d.1 = some (((kRFX s hs Xm r0).rot^[j] d)).1 :=
  rotIter_kRF hs r0 j d

theorem p41_exists_ksub {s : KState} (hs : KState.Good s) (D Xm : Set ℕ) {r0 : ℕ}
    (hr0 : r0 < 2 * s.E.length ∧ r0 / 2 ∈ D) :
    ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub s D Xm r0 A) := by
  set R := kRFX s hs Xm ⟨r0, hr0.1⟩ with hR
  set S : Set (Fin (2 * s.E.length)) := {d | d.1 / 2 ∈ D} with hSdef
  have hS : ∀ x ∈ S, R.edgeInv x ∈ S := by
    intro x hx
    show ((R.edgeInv x).1) / 2 ∈ D
    have : (R.edgeInv x).1 = x.1 ^^^ 1 := kRFX_edgeInv_val hs ⟨r0, hr0.1⟩ x
    rw [this, KState.xor1_div]; exact hx
  have hroot : R.root ∈ S := hr0.2
  let B := restrRF R S hS hroot
  let f : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S, B.map f, ⟨?_⟩⟩
  let g : S ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgv : ∀ x, (g x).1 = x.1.1 := fun _ => rfl
  refine
    { e := f.symm.trans g
      edgeInv := fun x => ?_
      rot := fun x => ?_
      missing := fun x => ?_
      tail := fun x => ?_
      root := ?_ }
  · show (g (f.symm ((f.permCongr B.edgeInv) x))).1 = (g (f.symm x)).1 ^^^ 1
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, hgv]
    exact kRFX_edgeInv_val hs ⟨r0, hr0.1⟩ _
  · set y := f.symm x with hy
    show ∃ m, 0 < m ∧ s.rotIter? m (g y).1 = some (g (f.symm ((f.permCongr B.rot) x))).1 ∧ _
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨h0, h1, h2⟩ := retTime_spec R.rot S y.2
    refine ⟨retTime R.rot S y.1, h0, ?_, ?_⟩
    · rw [hgv, rotIter_kRFX hs ⟨r0, hr0.1⟩]
      rfl
    · intro j hj hjk z hz
      have hz1 : s.rotIter? j (g y).1 = some z := hz
      rw [hgv, rotIter_kRFX hs ⟨r0, hr0.1⟩] at hz1
      have hz' := Option.some.inj hz1
      rintro ⟨hlt, hmem⟩
      apply h2 j hj hjk
      show (R.rot^[j] y.1).1 / 2 ∈ D
      rw [hz']; exact hmem
  · show (B.map f).missing x = true ↔ _
    show R.missing (f.symm x).1 = true ↔ _
    have hx := edge_missing_iff (s := s) (d := (f.symm x).1.1) (f.symm x).1.2
    simp only [hgv, Equiv.trans_apply]
    show ((s.edge ((f.symm x).1.1 / 2)).missing || decide (((f.symm x).1.1 / 2) ∈ Xm)) = true ↔ _
    rw [Bool.or_eq_true, decide_eq_true_eq, ← hx]
    tauto
  · show (B.map f).tail x = true ↔ _
    show R.tail (f.symm x).1 = true ↔ _
    simp only [hgv, Equiv.trans_apply]
    show decide _ = true ↔ _
    simp only [kRFX, decide_eq_true_eq]
    have hm : (B.map f).missing x =
        ((s.edge ((f.symm x).1.1 / 2)).missing || decide (((f.symm x).1.1 / 2) ∈ Xm)) := rfl
    rw [hm]
  · show (g (f.symm (f ⟨R.root, hroot⟩))).1 = r0
    simp [hgv]
    rfl


section Compare

variable {s1 s2 : KState} {N1 N2 : ℕ} {D1 D2 Xm : Set ℕ} {r0 : ℕ} {A1 : RFMap N1} {A2 : RFMap N2}

/-- **Ball comparison for restrictions.** -/
theorem p41_ksub_ball_eq (hs1 : KState.Good s1) (hs2 : KState.Good s2)
    (K1 : KSub s1 D1 Xm r0 A1) (K2 : KSub s2 D2 Xm r0 A2) (hD : D1 ⊆ D2)
    (hE : s1.E.length ≤ s2.E.length) (r : ℕ) (V : ℕ → Prop)
    (hV : ∀ x ∈ A1.Reach r, V (s1.vt (K1.e x).1))
    (hvt : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → s2.vt d = s1.vt d)
    (hleft : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → s2.leftNb d = s1.leftNb d)
    (hdarts : ∀ y, y < 2 * s2.E.length → V (s2.vt y) → y / 2 ∈ D2 →
      y < 2 * s1.E.length ∧ y / 2 ∈ D1)
    (hmiss : ∀ d, d < 2 * s1.E.length → V (s1.vt d) →
      ((s2.E[d / 2]?).map ERec.missing = some true ↔ (s1.E[d / 2]?).map ERec.missing = some true)) :
    ballCls A2 r = ballCls A1 r := by
  have hmemι : ∀ x : Fin N1, (K1.e x).1 < 2 * s2.E.length ∧ (K1.e x).1 / 2 ∈ D2 := fun x =>
    ⟨by have := (K1.e x).2.1; omega, hD (K1.e x).2.2⟩
  let ι : Fin N1 → Fin N2 := fun x => K2.e.symm ⟨(K1.e x).1, hmemι x⟩
  have hιv : ∀ x, (K2.e (ι x)).1 = (K1.e x).1 := fun x => by simp [ι]
  have hinj : Function.Injective ι := by
    intro a b h
    apply K1.e.injective
    apply Subtype.ext
    rw [← hιv a, ← hιv b, h]
  -- the orbit of a dart under `s2` coincides with that under `s1` at `V`
  have horb : ∀ d, d < 2 * s1.E.length → V (s1.vt d) → ∀ j,
      s2.rotIter? j d = s1.rotIter? j d := by
    intro d hd hVd j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [KState.rotIter?, ih]
      cases hj : s1.rotIter? j d with
      | none => rfl
      | some z =>
        obtain ⟨hzl, hzv⟩ := rotIter_vt hs1 j d hd z hj
        simp only [Option.bind_some]
        exact hleft z hzl (by rw [hzv]; exact hVd)
  have hrotι : ∀ x ∈ A1.Reach r, ι (A1.rot x) = A2.rot (ι x) := by
    intro x hx
    have hVx := hV x hx
    set d := (K1.e x).1 with hd
    have hdl : d < 2 * s1.E.length := (K1.e x).2.1
    obtain ⟨m1, hm1, hr1, hmin1⟩ := K1.rot x
    obtain ⟨m2, hm2, hr2, hmin2⟩ := K2.rot (ι x)
    rw [hιv] at hr2 hmin2
    have hy1l : (K1.e (A1.rot x)).1 < 2 * s1.E.length := (K1.e (A1.rot x)).2.1
    have hy1D : (K1.e (A1.rot x)).1 / 2 ∈ D1 := (K1.e (A1.rot x)).2.2
    have hy2l := (K2.e (A2.rot (ι x))).2.1
    have hy2D := (K2.e (A2.rot (ι x))).2.2
    have hm : m1 = m2 := by
      rcases lt_trichotomy m1 m2 with h | h | h
      · exfalso
        have : s2.rotIter? m1 d = some (K1.e (A1.rot x)).1 := by rw [horb d hdl hVx]; exact hr1
        exact hmin2 m1 hm1 h _ this ⟨by omega, hD hy1D⟩
      · exact h
      · exfalso
        have h2 : s1.rotIter? m2 d = some (K2.e (A2.rot (ι x))).1 := by
          rw [← horb d hdl hVx]; exact hr2
        obtain ⟨hl, hv⟩ := rotIter_vt hs1 m2 d hdl _ h2
        have hv2 : V (s2.vt (K2.e (A2.rot (ι x))).1) := by
          rw [hvt _ hl (by rw [hv]; exact hVx), hv]; exact hVx
        obtain ⟨hl', hD'⟩ := hdarts _ hy2l hv2 hy2D
        exact hmin1 m2 hm2 h _ h2 ⟨hl', hD'⟩
    subst hm
    have : (K1.e (A1.rot x)).1 = (K2.e (A2.rot (ι x))).1 := by
      rw [horb d hdl hVx] at hr2
      rw [hr1] at hr2
      exact Option.some.inj hr2
    apply K2.e.injective
    apply Subtype.ext
    rw [hιv]; exact this
  have hinvι : ∀ x : Fin N1, ι (A1.edgeInv x) = A2.edgeInv (ι x) := by
    intro x
    apply K2.e.injective
    apply Subtype.ext
    rw [hιv, K1.edgeInv, K2.edgeInv, hιv]
  have hmissι : ∀ x ∈ A1.Keep r, A2.missing (ι x) = A1.missing x := by
    intro x hx
    have key : ∀ y ∈ A1.Reach r, A2.missing (ι y) = A1.missing y := by
      intro y hy
      have hdl : (K1.e y).1 < 2 * s1.E.length := (K1.e y).2.1
      have h1 := hmiss _ hdl (hV y hy)
      have e2 := K2.missing (ι y)
      have e1 := K1.missing y
      rw [hιv] at e2
      have hiff : A2.missing (ι y) = true ↔ A1.missing y = true := by rw [e2, e1, h1]
      exact Bool.eq_iff_iff.2 hiff
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact key x hx
    · have := key y hy
      have e1 := (A1.missing_inv y)
      have e2 := (A2.missing_inv (ι y))
      rw [← hinvι y] at e2
      rw [← e1, ← e2]; exact this
  have htailι : ∀ x ∈ A1.Keep r, A2.tail (ι x) = A1.tail x := by
    intro x hx
    have e1 := K1.tail x
    have e2 := K2.tail (ι x)
    rw [hιv, hmissι x hx] at e2
    cases ha : A2.tail (ι x) <;> cases hb : A1.tail x <;> simp_all
  refine ballCls_eq_of_embed A1 A2 r ι (fun a _ b _ h => hinj h) hrotι
    (fun d _ => hinvι d) hmissι htailι ?_
  apply K2.e.injective
  apply Subtype.ext
  rw [hιv, K1.root, K2.root]

end Compare


section Frozen

variable {ζ : ℕ → Step}

/-- All vertices that exist at stage `k0` are frozen in some later stage. -/
theorem p41_exists_fz_all (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (k0 : ℕ) :
    ∃ K, k0 ≤ K ∧ ∀ v < (stageN ζ k0).nv, KState.p41Fz (stageN ζ K) v := by
  classical
  let kv : ℕ → ℕ := fun v =>
    if h : v < (stageN ζ k0).nv then Classical.choose (KState.p41_exists_fz ζ hL hR h) else 0
  refine ⟨k0 + (Finset.range (stageN ζ k0).nv).sup kv, by omega, fun v hv => ?_⟩
  have hspec := Classical.choose_spec (KState.p41_exists_fz ζ hL hR hv)
  have hkv : kv v = Classical.choose (KState.p41_exists_fz ζ hL hR hv) := by simp [kv, hv]
  have hle : kv v ≤ (Finset.range (stageN ζ k0).nv).sup kv :=
    Finset.le_sup (f := kv) (Finset.mem_range.2 hv)
  exact KState.p41_fz_stageN ζ (by omega) (hkv ▸ hspec)

theorem p41_edge_exists {e : ℕ} {σ : Bool} {a : ℕ} (h : edgeEnd ζ e σ = some a) :
    ∃ k, e < (stageN ζ k).E.length := by
  have := evLim_some_ev h
  obtain ⟨k, hk⟩ := this.exists
  refine ⟨k, ?_⟩
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hk
  simp at hk

/-- Vertices at distance `≤ j` from the vertex `0` through edges of `D`. -/
def BV (ζ : ℕ → Step) (D : Set ℕ) : ℕ → ℕ → Prop
  | 0, v => v = 0
  | j + 1, v => BV ζ D j v ∨ ∃ u e a b, BV ζ D j u ∧ e ∈ D ∧ edgeEnd ζ e false = some a ∧
      edgeEnd ζ e true = some b ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

theorem p41_bv_frozen (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D : Set ℕ) (j : ℕ) :
    ∃ k0, ∀ v, BV ζ D j v → KState.p41Fz (stageN ζ k0) v := by
  induction j with
  | zero =>
    obtain ⟨K, -, hK⟩ := p41_exists_fz_all hL hR (ζ := ζ) 0
    refine ⟨K, fun v hv => ?_⟩
    have hv0 : v = 0 := hv
    subst hv0
    exact hK 0 (by simp [stageN, KState.init])
  | succ j ih =>
    obtain ⟨k0, hk0⟩ := ih
    obtain ⟨K, hK0, hK⟩ := p41_exists_fz_all hL hR (ζ := ζ) k0
    refine ⟨K, fun v hv => ?_⟩
    rcases hv with hv | ⟨u, e, a, b, hu, he, ha, hb, huv⟩
    · exact KState.p41_fz_stageN ζ hK0 (hk0 v hv)
    · have hfu := hk0 u hu
      -- the edge `e` is an old edge at stage `k0`
      obtain ⟨k1, hk1⟩ := p41_edge_exists ha
      have hk' : e < (stageN ζ (max k0 k1)).E.length :=
        lt_of_lt_of_le hk1 (KState.stageN_E_mono ζ (le_max_right _ _))
      have hold : e < (stageN ζ k0).E.length := by
        have hat := edgeEnd_eq ζ hk' false
        have hbt := edgeEnd_eq ζ hk' true
        rw [ha] at hat; rw [hb] at hbt
        simp only [Option.some.injEq] at hat hbt
        rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have hd : 2 * e < 2 * (stageN ζ (max k0 k1)).E.length := by omega
          have := KState.p41_dart_stageN ζ (le_max_left k0 k1) hfu hd (by
            rw [KState.vt_fwd]; simp only [Bool.false_eq_true, ↓reduceIte] at hat; exact hat.symm)
          omega
        · have hd : 2 * e + 1 < 2 * (stageN ζ (max k0 k1)).E.length := by omega
          have := KState.p41_dart_stageN ζ (le_max_left k0 k1) hfu hd (by
            rw [KState.vt_bwd]; simp only [↓reduceIte] at hbt; exact hbt.symm)
          omega
      have hat := edgeEnd_eq ζ hold false
      have hbt := edgeEnd_eq ζ hold true
      rw [ha] at hat; rw [hb] at hbt
      simp only [Option.some.injEq] at hat hbt
      have hwf := (KState.good_stageN ζ k0).inv.wf
      have hmem : (stageN ζ k0).edge e ∈ (stageN ζ k0).E := by
        rw [KState.edge_def, List.getElem?_eq_getElem hold]; simp
      obtain ⟨hv1, hv2⟩ := hwf.vlt _ hmem
      apply hK
      rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp only [Bool.true_eq_false, ↓reduceIte] at hbt; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at hat; omega

theorem p41_dart_ends {k d : ℕ} (hd : d < 2 * (stageN ζ k).E.length) :
    ∃ a b, edgeEnd ζ (d / 2) false = some a ∧ edgeEnd ζ (d / 2) true = some b ∧
      (((stageN ζ k).vt d = a ∧ (stageN ζ k).en d = b) ∨
        ((stageN ζ k).vt d = b ∧ (stageN ζ k).en d = a)) := by
  have he : d / 2 < (stageN ζ k).E.length := by omega
  refine ⟨((stageN ζ k).edge (d / 2)).tail, ((stageN ζ k).edge (d / 2)).head,
    edgeEnd_tail_eq ζ he, edgeEnd_head_eq ζ he, ?_⟩
  unfold KState.vt KState.en
  by_cases h : d % 2 = 0
  · left; simp [h]
  · right; simp [h]

theorem p41_ksub_reach_bv {k N : ℕ} {D Xm : Set ℕ} {r0 : ℕ} {A : RFMap N}
    (K : KSub (stageN ζ k) D Xm r0 A) (h0 : (stageN ζ k).vt r0 = 0) :
    ∀ j, ∀ x ∈ A.Reach j, BV ζ D j ((stageN ζ k).vt (K.e x).1) := by
  have hs := KState.good_stageN ζ k
  intro j
  induction j with
  | zero =>
    intro x hx
    have hx' : A.rot.SameCycle A.root x := hx
    have := ksub_sameCycle_vt hs K hx'
    show _ = 0
    rw [this, K.root, h0]
  | succ j ih =>
    intro x hx
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with hx | ⟨e', he', hsc⟩
    · exact Or.inl (ih x hx)
    · right
      have hv : (stageN ζ k).vt (K.e x).1 = (stageN ζ k).en (K.e e').1 := by
        rw [ksub_sameCycle_vt hs K hsc, ksub_inv_vt]
      obtain ⟨a, b, ha, hb, hab⟩ := p41_dart_ends (ζ := ζ) (K.e e').2.1
      refine ⟨(stageN ζ k).vt (K.e e').1, (K.e e').1 / 2, a, b, ih e' he', (K.e e').2.2, ha, hb, ?_⟩
      rw [hv]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩

theorem p41_ball_const (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D Xm : Set ℕ) {e0 : ℕ}
    (h0 : edgeEnd ζ e0 false = some 0) (r : ℕ) :
    ∃ k0, e0 < (stageN ζ k0).E.length ∧ ∀ k, k0 ≤ k → ∀ {N N' : ℕ} {A : RFMap N} {A' : RFMap N'},
      KSub (stageN ζ k0) D Xm (2 * e0) A → KSub (stageN ζ k) D Xm (2 * e0) A' →
      ballCls A' r = ballCls A r := by
  obtain ⟨k1, hk1⟩ := p41_bv_frozen hL hR D r
  obtain ⟨k2, hk2⟩ := p41_edge_exists h0
  have hk0 : ∀ v, BV ζ D r v → KState.p41Fz (stageN ζ (max k1 k2)) v :=
    fun v hv => KState.p41_fz_stageN ζ (le_max_left _ _) (hk1 v hv)
  refine ⟨max k1 k2, lt_of_lt_of_le hk2 (KState.stageN_E_mono ζ (le_max_right _ _)), ?_⟩
  generalize max k1 k2 = k0 at hk0
  intro k hk N N' A A' K1 K2
  have hroot : (stageN ζ k0).vt (2 * e0) = 0 := by
    have he : e0 < (stageN ζ k0).E.length := by
      have := (K1.e A.root).2.1; rw [K1.root] at this; omega
    have := edgeEnd_tail_eq ζ he
    rw [h0] at this
    rw [KState.vt_fwd]; exact (Option.some.inj this).symm
  refine p41_ksub_ball_eq (KState.good_stageN ζ k0) (KState.good_stageN ζ k) K1 K2 subset_rfl
    (KState.stageN_E_mono ζ hk) r (fun v => KState.p41Fz (stageN ζ k0) v) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact hk0 _ (p41_ksub_reach_bv K1 hroot r x hx)
  · intro d hd _
    exact KState.vt_stageN ζ hk hd
  · intro d hd hv
    exact KState.p41_leftNb_stageN ζ hk hd hv
  · intro y hy hv hyD
    exact ⟨KState.p41_dart_stageN ζ hk hv hy rfl, hyD⟩
  · intro d hd hv
    have hlt : d / 2 < (stageN ζ k0).E.length := by omega
    have hd2 : d < 2 * (stageN ζ k).E.length := by
      have := KState.stageN_E_mono ζ hk; omega
    have hend : KState.p41End (stageN ζ k0) (d / 2) ((stageN ζ k0).vt d) := by
      unfold KState.p41End KState.vt
      by_cases h : d % 2 = 0
      · left; simp [h]
      · right; simp [h]
    have hflag := KState.p41_flag_stageN ζ hk hv hlt hend
    rw [edge_missing_iff hd2, edge_missing_iff hd, hflag]

/-- **Existence of the ball limit of a restriction** whose root is at the vertex `0`, when `L` and
`R` are unbounded below. -/
theorem p41_ballOfSub_exists (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D Xm : Set ℕ) {e0 : ℕ} (hD : e0 ∈ D)
    (h0 : edgeEnd ζ e0 false = some 0) : ∃ x : LocalMap, ballOfSub ζ D Xm e0 = some x := by
  choose k0 hk0e hk0 using fun r => p41_ball_const hL hR D Xm h0 r
  have hex : ∀ k, e0 < (stageN ζ k).E.length →
      ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN ζ k) D Xm (2 * e0) A) := fun k hk =>
    p41_exists_ksub (KState.good_stageN ζ k) D Xm ⟨by omega, by simpa using hD⟩
  choose Nr Ar hKr using fun r => hex (k0 r) (hk0e r)
  let c : ℕ → BallClass := fun r => ballCls (Ar r) r
  have hEk : ∀ k r, k0 r ≤ k → e0 < (stageN ζ k).E.length := fun k r hk =>
    lt_of_lt_of_le (hk0e r) (KState.stageN_E_mono ζ hk)
  have hcls : ∀ r k (hk : k0 r ≤ k) (N : ℕ) (A : RFMap N), KSub (stageN ζ k) D Xm (2 * e0) A →
      ballCls A r = c r := by
    intro r k hk N A K
    obtain ⟨K1⟩ := hKr r
    exact hk0 r k hk K1 K
  have hev : ∀ r, ∀ k, k0 r ≤ k → IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (c r) := by
    intro r k hk
    obtain ⟨N', A', ⟨K'⟩⟩ := hex k (hEk k r hk)
    exact ⟨N', A', ⟨K'⟩, hcls r k hk N' A' K'⟩
  have hrel : ∀ r, RestrictRel r (c r) (c (r + 1)) := by
    intro r
    have hm1 : k0 r ≤ max (k0 r) (k0 (r + 1)) := le_max_left _ _
    have hm2 : k0 (r + 1) ≤ max (k0 r) (k0 (r + 1)) := le_max_right _ _
    obtain ⟨N, A, ⟨K⟩⟩ := hex _ (hEk _ r hm1)
    exact ⟨Fin N, inferInstance, inferInstance, A, hcls r _ hm1 N A K, hcls (r + 1) _ hm2 N A K⟩
  let x : LocalMap := ⟨c, hrel⟩
  have hx : ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (x.1 r)) :=
    fun r => Filter.eventually_atTop.2 ⟨k0 r, fun k hk => hev r k hk⟩
  have huniq : ∀ y : LocalMap,
      (∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (y.1 r))) → y = x := by
    intro y hy
    apply Subtype.ext
    funext r
    obtain ⟨k, hk1, hk3⟩ := ((hy r).and (Filter.eventually_ge_atTop (k0 r))).exists
    obtain ⟨N1, A1, ⟨K1⟩, e1⟩ := hk1
    rw [← e1]
    exact hcls r k hk3 N1 A1 K1
  have hex1 : ∃! y : LocalMap,
      ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (y.1 r)) :=
    ⟨x, hx, huniq⟩
  refine ⟨x, ?_⟩
  unfold ballOfSub localOfRel
  rw [dif_pos hex1]
  congr 1
  exact hex1.unique hex1.choose_spec.1 hx

end Frozen

end BipolarBusemann.Internal.Section4

end
