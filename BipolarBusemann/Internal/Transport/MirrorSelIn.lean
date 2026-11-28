module

public import Mathlib
public import BipolarBusemann.Internal.Transport.SelBridge
public import BipolarBusemann.Internal.Infinite.PlaneConst
public import BipolarBusemann.Frozen.Infinite.leftInPlane
public import BipolarBusemann.Frozen.Infinite.rightInPlane

/-!
# Incoming selectors are constant on the interiority event (packet LL-T4d1, part 1)

The committed `planeLim_eq_of_interior` covers the outgoing selectors only (`SelFn`).  Here the same
statements are proved for the incoming selectors `KState.leftIn`, `KState.rightIn`:

* `Loc.isLeftIn_eq`, `Loc.isRightIn_eq`, `Loc.leftIn_eq`, `Loc.rightIn_eq`: an embedding of stages preserves
  the incoming selectors at interior vertices;
* `SelOK f`: the two properties of a stage selector that the stability arguments use;
* `selOK_planeLim_eq_of_interior`: for `SelOK f`, `planeLim f` is the selected time in any interior stage;
* `leftInPlane_eq_of_interior`, `rightInPlane_eq_of_interior`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

open KState Filter

namespace KState

theorem presentBwd_pD {s S : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) {d : ℕ}
    (hd : d < 2 * s.E.length) (hpr : (s.edge (d / 2)).missing = false) :
    S.presentBwd (pD π d) = s.presentBwd d := by
  have hd2 : d / 2 < s.E.length := by omega
  have hl : pD π d < 2 * S.E.length := pD_lt h.lt hd
  have hS : S.presentBwd (pD π d) = true ↔ d % 2 = 1 := by
    rw [presentBwd_iff hl, pD_mod, pD_div]
    exact ⟨fun h => h.1, fun h' => ⟨h', h.pres _ hd2 hpr⟩⟩
  have hs : s.presentBwd d = true ↔ d % 2 = 1 := by
    rw [presentBwd_iff hd]
    exact ⟨fun h => h.1, fun h' => ⟨h', hpr⟩⟩
  cases h1 : S.presentBwd (pD π d) <;> cases h2 : s.presentBwd d <;> simp_all

theorem Loc.isRightIn_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v : ℕ} (hv : IntV s v) {d : ℕ}
    (hd : d < 2 * s.E.length) (hvd : s.vt d = v) :
    S.isRightIn (pD π d) = s.isRightIn d := by
  have hno := hv.not_outer hvd
  obtain ⟨hlt, hnoS, _, _⟩ := Loc.phi_transport hs hS h hd hno
  have hln := leftNb_transport hs hS h hd hno
  have e1 := leftNb_eq_rot hs ⟨d, hd⟩
  set n := ((kmapCM s hs).rot ⟨d, hd⟩).1 with hn
  have hnlt : n < 2 * s.E.length := ((kmapCM s hs).rot ⟨d, hd⟩).2
  have hvn : s.vt n = v := by rw [hn, rot_vt hs ⟨d, hd⟩]; exact hvd
  have hln' : S.leftNb (pD π d) = some (pD π n) := by rw [hln]; simp only [e1, Option.map_some]
  have hP1 := presentBwd_pD h hd (hv.present hs hvd hd)
  have hP2 := presentBwd_pD h hnlt (hv.present hs hvn hnlt)
  have hP3 : (pD π n == pD π d) = (n == d) := by
    by_cases hnd : n = d
    · simp [hnd]
    · have : pD π n ≠ pD π d := fun heq => hnd (pD_inj_int hs hinj hv hd hnlt hvd hvn heq)
      simp [hnd, this]
  have e1' : s.leftNb d = some n := e1
  unfold isRightIn
  rw [e1', hln']
  simp only [hP1, hP2, hP3, decide_eq_false hno, decide_eq_false hnoS, Bool.false_or]

theorem Loc.isLeftIn_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v : ℕ} (hv : IntV s v) {d : ℕ}
    (hd : d < 2 * s.E.length) (hvd : s.vt d = v) :
    S.isLeftIn (pD π d) = s.isLeftIn d := by
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  have hno1 := hv.xor1_not_outer hs hvd
  obtain ⟨hlt1, hnoS1, hphi1, _⟩ := Loc.phi_transport hs hS h hd1 hno1
  have e1 : s.phi? (d ^^^ 1) = some (phiOf hs ⟨d ^^^ 1, hd1⟩).1 := phi?_eq hs ⟨d ^^^ 1, hd1⟩
  set n := (phiOf hs ⟨d ^^^ 1, hd1⟩).1 with hn
  have hnlt : n < 2 * s.E.length := (phiOf hs ⟨d ^^^ 1, hd1⟩).2
  have hvn : s.vt n = v := by
    rw [hn, Good.vt_phi hs ⟨d ^^^ 1, hd1⟩]
    have := vt_xor1 s (d ^^^ 1)
    rw [xor1_xor1] at this
    rw [← hvd, this]
  have hrn : S.rightNb (pD π d) = some (pD π n) := by
    unfold rightNb
    rw [← pD_xor1, hphi1, e1]; rfl
  have hP1 := presentBwd_pD h hd (hv.present hs hvd hd)
  have hP2 := presentBwd_pD h hnlt (hv.present hs hvn hnlt)
  have hP3 : (pD π n == pD π d) = (n == d) := by
    by_cases hnd : n = d
    · simp [hnd]
    · have : pD π n ≠ pD π d := fun heq => hnd (pD_inj_int hs hinj hv hd hnlt hvd hvn heq)
      simp [hnd, this]
  have hS1 : pD π d ^^^ 1 ∉ S.outerCycle := by rw [← pD_xor1]; exact hnoS1
  have hrn' : s.rightNb d = some n := by unfold rightNb; exact e1
  unfold isLeftIn
  rw [hrn, hrn']
  simp only [hP1, hP2, hP3, decide_eq_false hno1, decide_eq_false hS1, Bool.false_or]

theorem Loc.pick_in_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) (P : KState → ℕ → Bool)
    (hP : ∀ d, d < 2 * s.E.length → s.vt d = v → P S (pD π d) = P s d) :
    pickE ((S.inDarts (ψ v)).filter (P S)) = (pickE ((s.inDarts v).filter (P s))).map π := by
  have hv' : S.vt (pD π d0) = ψ v := by rw [vt_pD h hd0, h0]
  apply pick_transport (f := pD π)
  · exact (inDarts_nodup s v).filter _
  · exact (inDarts_nodup S (ψ v)).filter _
  · intro d hd d' hd' heq
    simp only [List.mem_filter, mem_inDarts] at hd hd'
    exact (pD_inj_int hs hinj hv hd.1.1 hd'.1.1 hd.1.2.2 hd'.1.2.2 heq.symm).symm
  · intro d _; exact pD_div π d
  · intro d'
    simp only [List.mem_filter, mem_inDarts]
    constructor
    · rintro ⟨⟨hlt, hp, hvv⟩, hPd⟩
      obtain ⟨d, hd, hvd, rfl⟩ := Loc.orbit hs hS h hv hd0 h0 hlt (by rw [hvv, hv'])
      have hpr := hv.present hs hvd hd
      have hpS := presentBwd_pD h hd hpr
      refine ⟨d, ⟨⟨hd, ?_, hvd⟩, ?_⟩, rfl⟩
      · rw [← hpS]; exact hp
      · rw [← hP d hd hvd]; exact hPd
    · rintro ⟨d, ⟨⟨hd, hp, hvd⟩, hPd⟩, rfl⟩
      have hpr := hv.present hs hvd hd
      refine ⟨⟨pD_lt h.lt hd, ?_, ?_⟩, ?_⟩
      · rw [presentBwd_pD h hd hpr]; exact hp
      · rw [vt_pD h hd, hvd]
      · rw [hP d hd hvd]; exact hPd

theorem Loc.leftIn_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) : S.leftIn (ψ v) = (s.leftIn v).map π :=
  Loc.pick_in_eq hs hS h hinj hv hd0 h0 (fun T d => T.isLeftIn d)
    (fun d hd hvd => Loc.isLeftIn_eq hs hS h hinj hv hd hvd)

theorem Loc.rightIn_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) : S.rightIn (ψ v) = (s.rightIn v).map π :=
  Loc.pick_in_eq hs hS h hinj hv hd0 h0 (fun T d => T.isRightIn d)
    (fun d hd hvd => Loc.isRightIn_eq hs hS h hinj hv hd hvd)

theorem leftIn_present {s : KState} {v e : ℕ} (h : s.leftIn v = some e) :
    e < s.E.length ∧ (s.edge e).missing = false := by
  unfold leftIn at h
  match hl : (s.inDarts v).filter s.isLeftIn, h with
  | [d], h =>
    have hmem : d ∈ (s.inDarts v).filter s.isLeftIn := by rw [hl]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, _⟩ := mem_inDarts.mp hmem.1
    have h1 := (presentBwd_iff hlt).mp hp
    have : d / 2 = e := by simpa using h
    subst this
    exact ⟨by omega, h1.2⟩

theorem rightIn_present {s : KState} {v e : ℕ} (h : s.rightIn v = some e) :
    e < s.E.length ∧ (s.edge e).missing = false := by
  unfold rightIn at h
  match hl : (s.inDarts v).filter s.isRightIn, h with
  | [d], h =>
    have hmem : d ∈ (s.inDarts v).filter s.isRightIn := by rw [hl]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, _⟩ := mem_inDarts.mp hmem.1
    have h1 := (presentBwd_iff hlt).mp hp
    have : d / 2 = e := by simpa using h
    subst this
    exact ⟨by omega, h1.2⟩

end KState

/-- The two properties of a stage selector used by the stability arguments: compatibility with local
embeddings at interior vertices, and presence of the selected edge. -/
structure SelOK (f : KState → ℕ → Option ℕ) : Prop where
  sel_eq : ∀ {s S : KState} {π ψ : ℕ → ℕ}, Good s → Good S → Loc s S π ψ → InjPres s π →
    ∀ {v d0 : ℕ}, IntV s v → d0 < 2 * s.E.length → s.vt d0 = v → f S (ψ v) = (f s v).map π
  present : ∀ {s : KState} {v e : ℕ}, f s v = some e → e < s.E.length ∧ (s.edge e).missing = false

/-- Non-vacuity: the outgoing selectors satisfy `SelOK`. -/
theorem SelOK.of_selFn {f : KState → ℕ → Option ℕ} (hf : SelFn f) : SelOK f :=
  ⟨fun {_ _ _ _} hs hS h hinj {_ _} hv hd0 h0 => Loc.sel_eq hf hs hS h hinj hv hd0 h0, fun h => sel_present hf h⟩

theorem SelOK.leftIn : SelOK KState.leftIn :=
  ⟨fun {_ _ _ _} hs hS h hinj {_ _} hv hd0 h0 => Loc.leftIn_eq hs hS h hinj hv hd0 h0, fun h => leftIn_present h⟩

theorem SelOK.rightIn : SelOK KState.rightIn :=
  ⟨fun {_ _ _ _} hs hS h hinj {_ _} hv hd0 h0 => Loc.rightIn_eq hs hS h hinj hv hd0 h0, fun h => rightIn_present h⟩

/-- **(M1) core.**  Once a vertex is off the outer cycle, it stays so and its selected outgoing edge does
not change. -/
theorem selOK_stable {f : KState → ℕ → Option ℕ} (hf : SelOK f) (ζ : ℕ → Step) {k k' : ℕ}
    (hk : k ≤ k') {d0 : ℕ} (hd0 : d0 < 2 * (stageN ζ k).E.length)
    (hv : IntV (stageN ζ k) ((stageN ζ k).vt d0)) :
    IntV (stageN ζ k') ((stageN ζ k).vt d0) ∧
      f (stageN ζ k') ((stageN ζ k).vt d0) = f (stageN ζ k) ((stageN ζ k).vt d0) := by
  induction k', hk using Nat.le_induction with
  | base => exact ⟨hv, rfl⟩
  | succ k' hk ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := good_stageN ζ k'
    have hS : Good ((stageN ζ k').step (ζ k')) := good_stageN ζ (k' + 1)
    have hd0' : d0 < 2 * (stageN ζ k').E.length := by
      have := stageN_E_mono ζ hk; omega
    have h0 : (stageN ζ k').vt d0 = (stageN ζ k).vt d0 := vt_stageN ζ hk hd0
    have hloc := Loc.step hs (ζ k')
    refine ⟨?_, ?_⟩
    · exact Loc.intV hs hS hloc ih1 hd0' h0
    · have := hf.sel_eq hs hS hloc (fun e e' _ _ _ _ h => h) ih1 hd0' h0
      show f ((stageN ζ k').step (ζ k')) _ = _
      rw [show (stageN ζ k).vt d0 = id ((stageN ζ k).vt d0) from rfl, this, ih2]
      simp

theorem selOK_selTime_mono (f : KState → ℕ → Option ℕ) (hf : SelOK f) (ξ : ℤ → Step) (a : ℤ) (j : ℤ)
    (σ : Bool) {k k' : ℕ} (hk : k ≤ k') (htk : (j - a).toNat ≤ k)
    (hint : IntV (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ)) :
    selTime f ξ a k' j σ = selTime f ξ a k j σ := by
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a) htk σ
  have hint' : IntV (stageN (shiftSeq ξ a) k) ((stageN (shiftSeq ξ a) k).vt d0) := by
    rw [hvt]; exact hint
  obtain ⟨_, hfe⟩ := selOK_stable hf (shiftSeq ξ a) hk hd0 hint'
  rw [hvt] at hfe
  unfold selTime
  show ((f (stageN (shiftSeq ξ a) k') _).bind _) = ((f (stageN (shiftSeq ξ a) k) _).bind _)
  rw [hfe]
  cases hfk : f (stageN (shiftSeq ξ a) k) (endId (shiftSeq ξ a) (j - a).toNat σ) with
  | none => rfl
  | some e =>
    obtain ⟨he, hm⟩ := hf.present hfk
    obtain ⟨i, _, hi⟩ := edgeTime_present (shiftSeq ξ a) k he hm
    simp only [Option.bind_some, hi, edgeTime_mono _ hi hk]

/-- **(M2).**  The selected outgoing edge time at an interior vertex does not depend on the start. -/
theorem selOK_selTime_embed (f : KState → ℕ → Option ℕ) (hf : SelOK f) (ξ : ℤ → Step) {a a' : ℤ}
    (h : a' ≤ a) (j : ℤ) (hj : a ≤ j) (σ : Bool) {k k' : ℕ} (htk : (j - a).toNat ≤ k)
    (hint : IntV (stage ξ a k) (endId (shiftSeq ξ a) (j - a).toNat σ))
    (hk' : k + (a - a').toNat ≤ k') :
    selTime f ξ a' k' j σ = selTime f ξ a k j σ := by
  set δ := (a - a').toNat with hδ
  have hζ : ∀ n, shiftSeq ξ a' (δ + n) = shiftSeq ξ a n := fun n => shiftSeq_shift ξ h n
  obtain ⟨π, ψ, hE, hlam, hend⟩ := embed_run (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ hζ k
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a) htk σ
  have hs := good_stageN (shiftSeq ξ a) k
  have hS := good_stageN (shiftSeq ξ a') (δ + k)
  have hint' : IntV (stageN (shiftSeq ξ a) k) ((stageN (shiftSeq ξ a) k).vt d0) := by
    rw [hvt]; exact hint
  have hloc := hE.loc
  have hinj := injPres_run (ζ' := shiftSeq ξ a') (δ := δ) hlam
  have e1 : (j - a').toNat = δ + (j - a).toNat := by omega
  have hid : endId (shiftSeq ξ a') (j - a').toNat σ = ψ (endId (shiftSeq ξ a) (j - a).toNat σ) := by
    rw [e1]; exact hend _ htk σ
  have hsel := hf.sel_eq hs hS hloc hinj hint' hd0 rfl
  rw [hvt] at hsel
  -- interiority and stability on the larger start
  have hlt0 : pD π d0 < 2 * (stageN (shiftSeq ξ a') (δ + k)).E.length := pD_lt hE.lt hd0
  have hvS : (stageN (shiftSeq ξ a') (δ + k)).vt (pD π d0) =
      endId (shiftSeq ξ a') (j - a').toNat σ := by
    rw [vt_pD hloc hd0, hid, hvt]
  have hintS : IntV (stageN (shiftSeq ξ a') (δ + k)) (endId (shiftSeq ξ a') (j - a').toNat σ) := by
    have := Loc.intV hs hS hloc hint' hd0 rfl
    rw [hvt] at this
    rw [hid]; exact this
  have hmono := selOK_selTime_mono f hf ξ a' j σ (k := δ + k) (k' := k') (by omega) (by omega) hintS
  rw [hmono]
  -- compare the two selections
  unfold selTime
  show ((f (stageN (shiftSeq ξ a') (δ + k)) _).bind _) = ((f (stageN (shiftSeq ξ a) k) _).bind _)
  rw [hid, hsel]
  cases hfk : f (stageN (shiftSeq ξ a) k) (endId (shiftSeq ξ a) (j - a).toNat σ) with
  | none => rfl
  | some e =>
    obtain ⟨he, hm⟩ := hf.present hfk
    obtain ⟨i, hik, rfl⟩ := present_is_lam (shiftSeq ξ a) k e he hm
    simp only [Option.map_some, Option.bind_some, hlam i hik, edgeTime_lamId _ hik,
      edgeTime_lamId _ (show δ + i ≤ δ + k by omega)]
    simp
    omega

/-- On the interiority event the half-plane limit `k → ∞` exists at every earlier start and equals the
value at the start `a₀`, stage `k₀`. -/
theorem selOK_evLim_selTime (f : KState → ℕ → Option ℕ) (hf : SelOK f) (ξ : ℤ → Step) (j : ℤ)
    (σ : Bool) {a₀ a : ℤ} {k₀ : ℕ} (ha : a ≤ a₀) (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    evLim (fun k => selTime f ξ a k j σ) = selTime f ξ a₀ k₀ j σ := by
  apply evLim_of_eventually
  rw [Filter.eventually_atTop]
  exact ⟨k₀ + (a₀ - a).toNat, fun k' hk' =>
    selOK_selTime_embed f hf ξ ha j ha₀ σ hk₀ hint hk'⟩

/-- **Deliverable 5.**  On the event that the endpoint `(j, σ)` is off the outer cycle of the stage
`m_{a₀, a₀+k₀}`, the double limit defining `leftOutPlane`/`rightOutPlane` (`k → ∞` first, then `a → -∞`)
is eventually constant in `a`, and equals the time selected in that stage. -/
theorem selOK_planeLim_eq_of_interior (f : KState → ℕ → Option ℕ) (hf : SelOK f) (ξ : ℤ → Step) (j : ℤ)
    (σ : Bool) {a₀ : ℤ} {k₀ : ℕ} (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    planeLim f ξ j σ = selTime f ξ a₀ k₀ j σ := by
  rw [planeLim_eq_evLimBot]
  apply evLimBot_of_eventually
  rw [Filter.eventually_atBot]
  refine ⟨a₀, fun a ha => ?_⟩
  rw [if_pos (ha.trans ha₀)]
  exact selOK_evLim_selTime f hf ξ j σ ha ha₀ hk₀ hint

theorem leftInPlane_eq_of_interior (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}
    (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    leftInPlane ξ j σ = selTime KState.leftIn ξ a₀ k₀ j σ :=
  selOK_planeLim_eq_of_interior KState.leftIn SelOK.leftIn ξ j σ ha₀ hk₀ hint

theorem rightInPlane_eq_of_interior (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}
    (ha₀ : a₀ ≤ j) (hk₀ : (j - a₀).toNat ≤ k₀)
    (hint : IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ)) :
    rightInPlane ξ j σ = selTime KState.rightIn ξ a₀ k₀ j σ :=
  selOK_planeLim_eq_of_interior KState.rightIn SelOK.rightIn ξ j σ ha₀ hk₀ hint

end BipolarBusemann

end
