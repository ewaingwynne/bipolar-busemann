module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Transfer
public import BipolarBusemann.Internal.Section4.Lemma413Perm
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab
public import BipolarBusemann.Internal.KMSW.QBridge

/-!
# Lemma 4.13 (packet B3F), BR2: from an edge/vertex dictionary to the rotation of the restriction

`DictB s ŝ D ι ν`: a static dictionary between the states `ŝ` and `s`: `ι` is a bijection of the edge ids of
`ŝ` onto the edge ids of `s` in `D`, `ν` an injection of vertex ids, the edge records correspond, every
recorded face of `ŝ` is (through `ι`) a recorded face of `s`, the lower-right lists correspond and `ŝ` has
no lower-left edge.

`stageMatch_of_dict`: such a dictionary makes `ŝ` the restriction of `s` to `D` (`StageMatch`).  The rotation
of the restriction (the first return of the rotation of `s` to the darts of `D`) and the rotation of `ŝ`
agree at every dart of `ŝ` on a recorded face (one rotation step, since the face cycle is the same), have
the same orbits (the vertices), and every vertex carries at most two darts of the external cycle of `ŝ`
(one forward on the upper boundary path, one backward on the lower-right path); hence they are equal by
`perm_eq_of_agree_off`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- A static dictionary between the states `ŝ` and `s` (see the module docstring). -/
structure DictB (s ŝ : KState) (D : Set ℕ) (ι ν : ℕ → ℕ) : Prop where
  inj : ∀ a b, a < ŝ.E.length → b < ŝ.E.length → ι a = ι b → a = b
  rng : ∀ a, a < ŝ.E.length → ι a < s.E.length ∧ ι a ∈ D
  surj : ∀ e, e < s.E.length → e ∈ D → ∃ a, a < ŝ.E.length ∧ ι a = e
  erec : ∀ a, a < ŝ.E.length →
    s.edge (ι a) = ⟨ν (ŝ.edge a).tail, ν (ŝ.edge a).head, (ŝ.edge a).missing⟩
  νinj : ∀ u v, u < ŝ.nv → v < ŝ.nv → ν u = ν v → u = v
  νlt : ∀ v, v < ŝ.nv → ν v < s.nv
  faces : ∀ rl ∈ ŝ.faces, (rl.1.map ι, rl.2.map ι) ∈ s.faces
  LL : ŝ.LL = []
  LR : s.LR = ŝ.LR.map ι
  root : ι 0 = 0

/-- Non-vacuity of `DictB`: the initial stage against itself. -/
theorem dictB_init (D : Set ℕ) (h0 : (0 : ℕ) ∈ D) : DictB KState.init KState.init D id id := by
  refine ⟨fun a b _ _ h => h, fun a ha => ?_, fun e he _ => ⟨e, he, rfl⟩, fun a _ => rfl,
    fun u v _ _ h => h, fun v hv => hv, by simp [KState.init], rfl, by simp [KState.init], rfl⟩
  simp only [KState.init, List.length_singleton] at ha
  have : a = 0 := by omega
  subst this
  exact ⟨by simp [KState.init], h0⟩

theorem dPhi_even (ι : ℕ → ℕ) (a : ℕ) : dPhi ι (2 * a) = 2 * ι a := by
  unfold dPhi; rw [show (2 * a) / 2 = a by omega]; omega

theorem dPhi_odd (ι : ℕ → ℕ) (a : ℕ) : dPhi ι (2 * a + 1) = 2 * ι a + 1 := by
  unfold dPhi; rw [show (2 * a + 1) / 2 = a by omega]; omega

theorem faceCycle_map (ι : ℕ → ℕ) (rl : List ℕ × List ℕ) :
    KState.faceCycle (rl.1.map ι, rl.2.map ι) = (KState.faceCycle rl).map (dPhi ι) := by
  simp only [KState.faceCycle, List.map_append, List.map_map, ← List.map_reverse]
  congr 1
  · apply List.map_congr_left
    intro a _
    simp [dPhi_even]
  · apply List.map_congr_left
    intro a _
    simp [dPhi_odd]

theorem DictB.vt {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (h : DictB s ŝ D ι ν) {d : ℕ}
    (hd : d < 2 * ŝ.E.length) : s.vt (dPhi ι d) = ν (ŝ.vt d) := by
  unfold KState.vt
  rw [dPhi_div, dPhi_mod, h.erec _ (by omega)]
  split_ifs <;> rfl

theorem vt_lt_nv {s : KState} (hs : KState.Good s) {d : ℕ} (hd : d < 2 * s.E.length) :
    s.vt d < s.nv := by
  have := hs.inv.wf.edge_lt (show d / 2 < s.E.length by omega)
  unfold KState.vt
  split_ifs
  · exact this.1
  · exact this.2

theorem rotIter_pow {s : KState} (hs : KState.Good s) (n : ℕ) (d : Fin (2 * s.E.length)) :
    s.rotIter? n d.1 = some (((KState.kmapCM s hs).rot ^ n) d).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [KState.rotIter?, ih, Option.bind_some]
    rw [KState.leftNb_eq_rot hs, pow_succ', Equiv.Perm.mul_apply]

/-- A rotation iterate of the state between two darts of a restriction is an iterate of the rotation of
the restriction. -/
theorem ksub_sameCycle_of_iter {s : KState} {N : ℕ} {D Xm : Set ℕ} {r0 : ℕ} {A : RFMap N}
    (K : KSub s D Xm r0 A) : ∀ (n : ℕ) (x y : Fin N),
      s.rotIter? n (K.e x).1 = some (K.e y).1 → A.rot.SameCycle x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [KState.rotIter?, Option.some.injEq] at h
      have : x = y := K.e.injective (Subtype.ext h)
      subst this
      exact Equiv.Perm.SameCycle.refl _ _
    · obtain ⟨m, hm, e1, mn⟩ := K.rot x
      rcases Nat.lt_or_ge n m with hlt | hge
      · exact absurd (K.e y).2 (mn n hpos hlt _ h)
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [KState.rotIter_add, e1, Option.bind_some] at h
        exact Equiv.Perm.sameCycle_apply_left.mp (ih c (by omega) (A.rot x) y h)

/-! ### At most two external darts at a vertex -/

theorem path_tail_inj {s : KState} (h : KState.Good s) {a b : ℕ} (ha : a ∈ s.UL ++ s.UR)
    (hb : b ∈ s.UL ++ s.UR) (hab : (s.edge a).tail = (s.edge b).tail) : a = b := by
  have hmap : (s.UR.map fun e => (s.edge e).tail).Nodup := by
    rw [h.inv.ur_chain]
    exact h.inv.ur_nodup.sublist (List.dropLast_sublist _)
  have hmix : ∀ a b, a ∈ s.UL → b ∈ s.UR → (s.edge a).tail = (s.edge b).tail → False := by
    intro a b ha hb hab
    have h1 : (s.edge b).tail ∈ s.UR.map fun e => (s.edge e).tail := List.mem_map.mpr ⟨b, hb, rfl⟩
    rw [h.inv.ur_chain] at h1
    have h2 := List.mem_of_mem_dropLast h1
    rw [← hab] at h2
    exact h.inv.snk_pres a (h.inv.wf.lt a (by simp [ha])) (h.inv.wf.ul a ha) h2
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact ul_tail_inj h ha hb hab
  · exact absurd hab (fun h' => hmix a b ha hb h')
  · exact absurd hab.symm (fun h' => hmix b a hb ha h')
  · exact List.inj_on_of_nodup_map hmap ha hb hab

theorem lr_head_inj {s : KState} (h : KState.Good s) {a b : ℕ} (ha : a ∈ s.LR) (hb : b ∈ s.LR)
    (hab : (s.edge a).head = (s.edge b).head) : a = b := by
  obtain ⟨a0, t1, t2, b0, -, -, -, hLR⟩ := h.geo.ex
  have key : ∀ i' i (_ : i < i') (hi' : i' < s.LR.length),
      Relation.TransGen (KState.PR s) (s.edge (s.LR[i]'(by omega))).head (s.edge s.LR[i']).head := by
    intro i'
    induction i' with
    | zero => intro i hi; omega
    | succ i' ih =>
      intro i hi hi'
      have hpr : KState.PR s (s.edge (s.LR[i']'(by omega))).head (s.edge s.LR[i' + 1]).head :=
        ⟨s.LR[i' + 1], h.inv.wf.lt _ (by simp), h.inv.wf.lr _ (List.getElem_mem _),
          (KState.FW.chain_succ hLR i' hi').symm, rfl⟩
      rcases Nat.lt_or_ge i i' with h1 | h1
      · exact (ih i h1 (by omega)).tail hpr
      · have : i = i' := by omega
        subst this
        exact Relation.TransGen.single hpr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne rfl
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := key j i hlt hj
    rw [hab] at this
    exact h.acyc _ this
  · have := key i j hlt hi
    rw [← hab] at this
    exact h.acyc _ this

theorem outer_cls {s : KState} (hLL : s.LL = []) {d : ℕ} (hd : d ∈ s.outerCycle) :
    (∃ u ∈ s.UL ++ s.UR, d = 2 * u) ∨ (∃ l ∈ s.LR, d = 2 * l + 1) := by
  simp only [KState.outerCycle, hLL, List.reverse_nil, List.map_nil, List.append_nil,
    List.mem_append, List.mem_map, List.mem_reverse] at hd
  rcases hd with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨l, hl, rfl⟩
  · exact Or.inl ⟨u, List.mem_append_left _ hu, rfl⟩
  · exact Or.inl ⟨u, List.mem_append_right _ hu, rfl⟩
  · exact Or.inr ⟨l, hl, rfl⟩

/-- Among three darts of the external cycle starting at the same vertex, two are equal. -/
theorem outer_three {s : KState} (h : KState.Good s) (hLL : s.LL = []) {a b c : ℕ}
    (ha : a ∈ s.outerCycle) (hb : b ∈ s.outerCycle) (hc : c ∈ s.outerCycle)
    (hab : s.vt a = s.vt b) (hac : s.vt a = s.vt c) : a = b ∨ a = c ∨ b = c := by
  have hf : ∀ u u', u ∈ s.UL ++ s.UR → u' ∈ s.UL ++ s.UR → s.vt (2 * u) = s.vt (2 * u') →
      2 * u = 2 * u' := by
    intro u u' hu hu' hv
    rw [KState.vt_fwd, KState.vt_fwd] at hv
    rw [path_tail_inj h hu hu' hv]
  have hbk : ∀ l l', l ∈ s.LR → l' ∈ s.LR → s.vt (2 * l + 1) = s.vt (2 * l' + 1) →
      2 * l + 1 = 2 * l' + 1 := by
    intro l l' hl hl' hv
    rw [KState.vt_bwd, KState.vt_bwd] at hv
    rw [lr_head_inj h hl hl' hv]
  rcases outer_cls hLL ha with ⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩ <;>
    rcases outer_cls hLL hb with ⟨u', hu', rfl⟩ | ⟨l', hl', rfl⟩ <;>
    rcases outer_cls hLL hc with ⟨u'', hu'', rfl⟩ | ⟨l'', hl'', rfl⟩
  · exact Or.inl (hf _ _ hu hu' hab)
  · exact Or.inl (hf _ _ hu hu' hab)
  · exact Or.inr (Or.inl (hf _ _ hu hu'' hac))
  · exact Or.inr (Or.inr (hbk _ _ hl' hl'' (hab.symm.trans hac)))
  · exact Or.inr (Or.inr (hf _ _ hu' hu'' (hab.symm.trans hac)))
  · exact Or.inr (Or.inl (hbk _ _ hl hl'' hac))
  · exact Or.inl (hbk _ _ hl hl' hab)
  · exact Or.inl (hbk _ _ hl hl' hab)

/-- **From the dictionary to the restriction.** -/
theorem stageMatch_of_dict {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (hs : KState.Good s)
    (hŝ : KState.Good ŝ) (h : DictB s ŝ D ι ν) : StageMatch s ŝ D ι := by
  classical
  refine ⟨h.inj, h.rng, h.surj, fun a ha => by rw [h.erec a ha], h.root, ?_⟩
  have h0D : 0 < 2 * s.E.length ∧ 0 / 2 ∈ D :=
    ⟨by have := hs.E_pos; omega, by have := (h.rng 0 hŝ.E_pos).2; rwa [h.root] at this⟩
  obtain ⟨N, A, ⟨K⟩⟩ := exists_ksub hs D (r0 := 0) h0D
  have hmem : ∀ d : Fin (2 * ŝ.E.length),
      dPhi ι d.1 < 2 * s.E.length ∧ dPhi ι d.1 / 2 ∈ D := by
    intro d
    have h1 := h.rng (d.1 / 2) (by have := d.2; omega)
    rw [dPhi_div]
    refine ⟨?_, h1.2⟩
    unfold dPhi
    omega
  let g : Fin (2 * ŝ.E.length) → Fin N := fun d => K.e.symm ⟨dPhi ι d.1, hmem d⟩
  have hg : ∀ d, (K.e (g d)).1 = dPhi ι d.1 := fun d => by simp [g]
  have hbij : Function.Bijective g := by
    constructor
    · intro d d' hdd
      have h1 : dPhi ι d.1 = dPhi ι d'.1 := by rw [← hg d, ← hg d', hdd]
      have h2 : ι (d.1 / 2) = ι (d'.1 / 2) := by
        have := congrArg (· / 2) h1
        simpa [dPhi_div] using this
      have h3 : d.1 % 2 = d'.1 % 2 := by
        have := congrArg (· % 2) h1
        simpa [dPhi_mod] using this
      have h4 := h.inj _ _ (by have := d.2; omega) (by have := d'.2; omega) h2
      apply Fin.ext
      omega
    · intro x
      obtain ⟨a, ha, hia⟩ := h.surj ((K.e x).1 / 2) (by have := (K.e x).2.1; omega) (K.e x).2.2
      refine ⟨⟨2 * a + (K.e x).1 % 2, by omega⟩, ?_⟩
      apply K.e.injective
      apply Subtype.ext
      rw [hg]
      show dPhi ι (2 * a + (K.e x).1 % 2) = _
      unfold dPhi
      rw [show (2 * a + (K.e x).1 % 2) / 2 = a by omega, hia]
      omega
  let G : Fin (2 * ŝ.E.length) ≃ Fin N := Equiv.ofBijective g hbij
  have hG : ∀ d, G d = g d := fun d => rfl
  have hτ' : ∀ d, G ((G.symm.permCongr A.rot) d) = A.rot (G d) := fun d => by
    simp [Equiv.permCongr_apply]
  have hone : ∀ d z : Fin (2 * ŝ.E.length), s.leftNb (dPhi ι d.1) = some (dPhi ι z.1) →
      A.rot (g d) = g z := by
    intro d z hl
    obtain ⟨m, hm, e1, mn⟩ := K.rot (g d)
    rw [hg] at e1 mn
    have hm1 : m = 1 := by
      by_contra hne
      exact mn 1 Nat.one_pos (by omega) (dPhi ι z.1) (by simp [KState.rotIter?, hl]) (hmem z)
    subst hm1
    have h1 : some (K.e (A.rot (g d))).1 = some (dPhi ι z.1) := by
      rw [← e1]; simp [KState.rotIter?, hl]
    apply K.e.injective
    apply Subtype.ext
    rw [hg]
    exact Option.some.inj h1
  have hvt : ∀ d : Fin (2 * ŝ.E.length), s.vt (dPhi ι d.1) = ν (ŝ.vt d.1) := fun d => h.vt d.2
  have key : G.symm.permCongr A.rot = (KState.kmapCM ŝ hŝ).rot := by
    apply perm_eq_of_agree_off _ _ {d | d.1 ∈ ŝ.outerCycle}
    · intro d hd
      obtain ⟨c, hc, hdc⟩ := CycPart.exists_cyc hŝ.perm d.2
      simp only [KState.cycles, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨rl, hrl, rfl⟩
      · exact absurd hdc hd
      · have hndŝ := KState.rl_nodup hŝ.inv
        have hnds := KState.rl_nodup hs.inv
        have hcŝ : KState.faceCycle rl ∈ ŝ.cycles := KState.faceCycle_mem_cycles hrl
        have hcs : (KState.faceCycle rl).map (dPhi ι) ∈ s.cycles := by
          rw [← faceCycle_map]
          exact KState.faceCycle_mem_cycles (h.faces rl hrl)
        have hcnd : ((KState.faceCycle rl).map (dPhi ι)).Nodup :=
          (List.nodup_flatten.mp hnds).1 _ hcs
        have h1 : ŝ.phiInv? d.1 = some (CycPart.prv (KState.faceCycle rl) d.1) :=
          KState.phiInv?_of_mem hndŝ hcŝ hdc
        have h2 : s.phiInv? (dPhi ι d.1) =
            some (dPhi ι (CycPart.prv (KState.faceCycle rl) d.1)) := by
          rw [KState.phiInv?_of_mem hnds hcs (List.mem_map.mpr ⟨_, hdc, rfl⟩),
            CycPart.prv_map hcnd hdc]
        have h3 : ŝ.leftNb d.1 = some ((KState.kmapCM ŝ hŝ).rot d).1 := KState.leftNb_eq_rot hŝ d
        have h4 : ((KState.kmapCM ŝ hŝ).rot d).1 =
            CycPart.prv (KState.faceCycle rl) d.1 ^^^ 1 := by
          unfold KState.leftNb at h3
          rw [h1] at h3
          simpa using h3.symm
        have h5 : s.leftNb (dPhi ι d.1) = some (dPhi ι ((KState.kmapCM ŝ hŝ).rot d).1) := by
          unfold KState.leftNb
          rw [h2, h4, dPhi_xor]
          rfl
        have h6 := hone d _ h5
        apply G.injective
        rw [hτ']
        exact h6
    · intro a b
      rw [sameCycle_permCongr G A.rot a b, ← KState.Good.vt_eq_iff hŝ]
      constructor
      · intro hsc
        have h1 := ksub_sameCycle_vt hs K hsc
        rw [hG, hG, hg, hg, hvt, hvt] at h1
        exact (h.νinj _ _ (vt_lt_nv hŝ b.2) (vt_lt_nv hŝ a.2) h1).symm
      · intro hv
        have h1 : s.vt (dPhi ι a.1) = s.vt (dPhi ι b.1) := by rw [hvt, hvt, hv]
        have h2 := (KState.Good.vt_eq_iff hs (x := ⟨dPhi ι a.1, (hmem a).1⟩)
          (y := ⟨dPhi ι b.1, (hmem b).1⟩)).mp h1
        obtain ⟨n, hn⟩ := h2.exists_nat_pow_eq
        have h3 := rotIter_pow hs n ⟨dPhi ι a.1, (hmem a).1⟩
        rw [hn] at h3
        exact ksub_sameCycle_of_iter K n (g a) (g b) (by rw [hg, hg]; exact h3)
    · intro a b c ha hb hc hab hac
      have e1 := (KState.Good.vt_eq_iff hŝ).mpr hab
      have e2 := (KState.Good.vt_eq_iff hŝ).mpr hac
      rcases outer_three hŝ h.LL ha hb hc e1 e2 with h' | h' | h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Or.inl (Fin.ext h'))
      · exact Or.inr (Or.inr (Fin.ext h'))
  intro x z hx hz
  have h3 := KState.leftNb_eq_rot hŝ ⟨x, hx⟩
  rw [hz] at h3
  have hzeq : z = ((KState.kmapCM ŝ hŝ).rot ⟨x, hx⟩).1 := Option.some.inj h3
  obtain ⟨m, hm, e1, mn⟩ := K.rot (g ⟨x, hx⟩)
  rw [hg] at e1 mn
  refine ⟨m, hm, ?_, mn⟩
  rw [e1]
  congr 1
  have h4 : A.rot (g ⟨x, hx⟩) = g ((KState.kmapCM ŝ hŝ).rot ⟨x, hx⟩) := by
    rw [← key]
    exact (hτ' _).symm
  rw [h4, hg, hzeq]

end BipolarBusemann.Internal.Section4

end
