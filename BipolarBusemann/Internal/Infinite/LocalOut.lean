module

public import Mathlib
public import BipolarBusemann.Internal.Infinite.LocalInt

/-!
# Leftmost and rightmost outgoing edges at interior vertices are preserved by an embedding (packet LL-B1)
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem dartVtx_eq {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) : s.dartVtx d = some (s.vt d) := by
  have : d / 2 < s.E.length := by omega
  unfold dartVtx vt
  rw [List.getElem?_eq_getElem this, edge_of_lt s this]
  by_cases h : d % 2 = 0 <;> simp [h]

theorem mem_outDarts {s : KState} {v d : ℕ} :
    d ∈ s.outDarts v ↔ d < 2 * s.E.length ∧ s.presentFwd d = true ∧ s.vt d = v := by
  unfold outDarts
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hd, hp, hv⟩
    exact ⟨hd, hp, by rw [dartVtx_eq hd] at hv; exact Option.some.inj hv⟩
  · rintro ⟨hd, hp, hv⟩
    exact ⟨hd, hp, by rw [dartVtx_eq hd, hv]⟩

theorem outDarts_nodup (s : KState) (v : ℕ) : (s.outDarts v).Nodup :=
  (List.nodup_range).filter _

/-- Pick the single element of a list (as an edge id). -/
def pickE : List ℕ → Option ℕ
  | [d] => some (d / 2)
  | _ => none

theorem pick_transport {A B : List ℕ} {f : ℕ → ℕ} {π : ℕ → ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (hinj : ∀ d ∈ A, ∀ d' ∈ A, f d = f d' → d = d') (hdiv : ∀ d ∈ A, f d / 2 = π (d / 2))
    (hmem : ∀ d', d' ∈ B ↔ ∃ d ∈ A, f d = d') : pickE B = (pickE A).map π := by
  have hperm : B.Perm (A.map f) := by
    rw [List.perm_ext_iff_of_nodup hB (hA.map_on hinj)]
    intro a
    rw [hmem a, List.mem_map]
  rcases A with _ | ⟨d, _ | ⟨d2, A'⟩⟩
  · simp only [List.map_nil] at hperm
    rw [List.perm_nil.mp hperm]; rfl
  · simp only [List.map_cons, List.map_nil] at hperm
    rw [List.perm_singleton.mp hperm]
    simp [pickE, hdiv d (by simp)]
  · have hl := hperm.length_eq
    simp only [List.length_map, List.length_cons] at hl
    have : pickE B = none := by
      rcases B with _ | ⟨b, _ | ⟨b2, B'⟩⟩
      · rfl
      · simp at hl
      · rfl
    rw [this]; rfl

/-- Injectivity of the edge map on the present edges. -/
def InjPres (s : KState) (π : ℕ → ℕ) : Prop :=
  ∀ e e', e < s.E.length → e' < s.E.length → (s.edge e).missing = false →
    (s.edge e').missing = false → π e = π e' → e = e'

theorem presentFwd_pD {s S : KState} {π ψ : ℕ → ℕ} (h : Loc s S π ψ) {d : ℕ}
    (hd : d < 2 * s.E.length) (hpr : (s.edge (d / 2)).missing = false) :
    S.presentFwd (pD π d) = s.presentFwd d := by
  have hd2 : d / 2 < s.E.length := by omega
  have hl : pD π d < 2 * S.E.length := pD_lt h.lt hd
  have hS : S.presentFwd (pD π d) = true ↔ d % 2 = 0 := by
    rw [presentFwd_iff hl, pD_mod, pD_div]
    exact ⟨fun h => h.1, fun h' => ⟨h', h.pres _ hd2 hpr⟩⟩
  have hs : s.presentFwd d = true ↔ d % 2 = 0 := by
    rw [presentFwd_iff hd]
    exact ⟨fun h => h.1, fun h' => ⟨h', hpr⟩⟩
  cases h1 : S.presentFwd (pD π d) <;> cases h2 : s.presentFwd d <;> simp_all

theorem pD_inj_int {s : KState} {π : ℕ → ℕ} (hs : Good s) (hinj : InjPres s π) {v : ℕ}
    (hv : IntV s v) {d n : ℕ} (hd : d < 2 * s.E.length) (hn : n < 2 * s.E.length)
    (hvd : s.vt d = v) (hvn : s.vt n = v) (heq : pD π n = pD π d) : n = d := by
  have h1 := pD_mod π n
  have h2 := pD_mod π d
  have h3 := pD_div π n
  have h4 := pD_div π d
  rw [heq] at h1 h3
  have hdn : n / 2 = d / 2 :=
    hinj _ _ (by omega) (by omega) (hv.present hs hvn hn) (hv.present hs hvd hd) (by rw [← h3, ← h4])
  omega

theorem leftNb_transport {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) {d : ℕ} (hd : d < 2 * s.E.length) (hno : d ∉ s.outerCycle) :
    S.leftNb (pD π d) = (s.leftNb d).map (pD π) := by
  obtain ⟨_, _, _, hinv⟩ := Loc.phi_transport hs hS h hd hno
  unfold leftNb
  rw [hinv]
  cases s.phiInv? d <;> simp [pD_xor1]

theorem Loc.isLeftOut_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v : ℕ} (hv : IntV s v) {d : ℕ}
    (hd : d < 2 * s.E.length) (hvd : s.vt d = v) :
    S.isLeftOut (pD π d) = s.isLeftOut d := by
  have hno := hv.not_outer hvd
  obtain ⟨hlt, hnoS, _, _⟩ := Loc.phi_transport hs hS h hd hno
  have hln := leftNb_transport hs hS h hd hno
  have e1 := leftNb_eq_rot hs ⟨d, hd⟩
  set n := ((kmapCM s hs).rot ⟨d, hd⟩).1 with hn
  have hnlt : n < 2 * s.E.length := ((kmapCM s hs).rot ⟨d, hd⟩).2
  have hvn : s.vt n = v := by rw [hn, rot_vt hs ⟨d, hd⟩]; exact hvd
  have hln' : S.leftNb (pD π d) = some (pD π n) := by rw [hln]; simp only [e1, Option.map_some]
  have hP1 := presentFwd_pD h hd (hv.present hs hvd hd)
  have hP2 := presentFwd_pD h hnlt (hv.present hs hvn hnlt)
  have hP3 : (pD π n == pD π d) = (n == d) := by
    by_cases hnd : n = d
    · simp [hnd]
    · have : pD π n ≠ pD π d := fun heq => hnd (pD_inj_int hs hinj hv hd hnlt hvd hvn heq)
      simp [hnd, this]
  have e1' : s.leftNb d = some n := e1
  unfold isLeftOut
  rw [e1', hln']
  simp only [hP1, hP2, hP3, decide_eq_false hno, decide_eq_false hnoS, Bool.false_or]

theorem Loc.isRightOut_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v : ℕ} (hv : IntV s v) {d : ℕ}
    (hd : d < 2 * s.E.length) (hvd : s.vt d = v) :
    S.isRightOut (pD π d) = s.isRightOut d := by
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
  have hP1 := presentFwd_pD h hd (hv.present hs hvd hd)
  have hP2 := presentFwd_pD h hnlt (hv.present hs hvn hnlt)
  have hP3 : (pD π n == pD π d) = (n == d) := by
    by_cases hnd : n = d
    · simp [hnd]
    · have : pD π n ≠ pD π d := fun heq => hnd (pD_inj_int hs hinj hv hd hnlt hvd hvn heq)
      simp [hnd, this]
  have hS1 : pD π d ^^^ 1 ∉ S.outerCycle := by rw [← pD_xor1]; exact hnoS1
  have hrn' : s.rightNb d = some n := by unfold rightNb; exact e1
  unfold isRightOut
  rw [hrn, hrn']
  simp only [hP1, hP2, hP3, decide_eq_false hno1, decide_eq_false hS1, Bool.false_or]

theorem Loc.pick_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) (P : KState → ℕ → Bool)
    (hP : ∀ d, d < 2 * s.E.length → s.vt d = v → P S (pD π d) = P s d) :
    pickE ((S.outDarts (ψ v)).filter (P S)) = (pickE ((s.outDarts v).filter (P s))).map π := by
  have hv' : S.vt (pD π d0) = ψ v := by rw [vt_pD h hd0, h0]
  apply pick_transport (f := pD π)
  · exact (outDarts_nodup s v).filter _
  · exact (outDarts_nodup S (ψ v)).filter _
  · intro d hd d' hd' heq
    simp only [List.mem_filter, mem_outDarts] at hd hd'
    exact (pD_inj_int hs hinj hv hd.1.1 hd'.1.1 hd.1.2.2 hd'.1.2.2 heq.symm).symm
  · intro d _; exact pD_div π d
  · intro d'
    simp only [List.mem_filter, mem_outDarts]
    constructor
    · rintro ⟨⟨hlt, hp, hvv⟩, hPd⟩
      obtain ⟨d, hd, hvd, rfl⟩ := Loc.orbit hs hS h hv hd0 h0 hlt (by rw [hvv, hv'])
      have hpr := hv.present hs hvd hd
      have hpS := presentFwd_pD h hd hpr
      refine ⟨d, ⟨⟨hd, ?_, hvd⟩, ?_⟩, rfl⟩
      · rw [← hpS]; exact hp
      · rw [← hP d hd hvd]; exact hPd
    · rintro ⟨d, ⟨⟨hd, hp, hvd⟩, hPd⟩, rfl⟩
      have hpr := hv.present hs hvd hd
      refine ⟨⟨pD_lt h.lt hd, ?_, ?_⟩, ?_⟩
      · rw [presentFwd_pD h hd hpr]; exact hp
      · rw [vt_pD h hd, hvd]
      · rw [hP d hd hvd]; exact hPd

/-- **(M2) core.**  The leftmost outgoing edge at the image of an interior vertex is the image of the
leftmost outgoing edge. -/
theorem Loc.leftOut_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) : S.leftOut (ψ v) = (s.leftOut v).map π :=
  Loc.pick_eq hs hS h hinj hv hd0 h0 (fun T d => T.isLeftOut d)
    (fun d hd hvd => Loc.isLeftOut_eq hs hS h hinj hv hd hvd)

theorem Loc.rightOut_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : Loc s S π ψ) (hinj : InjPres s π) {v d0 : ℕ} (hv : IntV s v) (hd0 : d0 < 2 * s.E.length)
    (h0 : s.vt d0 = v) : S.rightOut (ψ v) = (s.rightOut v).map π :=
  Loc.pick_eq hs hS h hinj hv hd0 h0 (fun T d => T.isRightOut d)
    (fun d hd hvd => Loc.isRightOut_eq hs hS h hinj hv hd hvd)

end KState

end BipolarBusemann

end
