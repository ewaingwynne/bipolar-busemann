module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Internal.Section4.ContainPlane
public import BipolarBusemann.Internal.Section4.ContainPath
public import BipolarBusemann.Internal.Transport.MirrorVtx
public import BipolarBusemann.Internal.Transport.MirrorFace

/-!
# GEO-D, part 1: rooting (`geo_root`)

* `tau1Z ξ` is `τ₁` of (4.2) as an integer (junk off the almost sure event);
* `lemma43R_det`: the deterministic form of `lemma_4_3_right` for `k = 1`
  (`tauK (shiftSeq ξ 0) 1 = some n` gives `betaR ξ 0 1 = some n`; only `OscZ ξ` is used);
* `geo_root`: under a mirror isomorphism, `ι(λ_{τ₁})` is the leftmost outgoing edge of `x̄_1` and `τ̄₁`
  is its rightmost outgoing edge.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust Internal.Quadrant Internal.Section4

/-- `τ₁` of (4.2), as an integer (`0` off the event where it exists). -/
def tau1Z (ξ : ℤ → Step) : ℤ := (((tauK (shiftSeq ξ 0) 1).getD 0 : ℕ) : ℤ)

/-- Deterministic form of `lemma_4_3_right` (third conjunct) for `k = 1`. -/
theorem lemma43R_det {ξ : ℤ → Step} (hO : OscZ ξ) {n : ℕ}
    (hn : tauK (shiftSeq ξ 0) 1 = some n) : betaR ξ 0 1 = some (n : ℤ) := by
  have hR := hR_of_oscZ hO
  have hk : 0 < 1 := Nat.one_pos
  have ht := tauK_pos hR 1
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at ht
  rw [ht] at hn
  obtain rfl := Option.some.inj hn
  obtain ⟨t', h1, h2⟩ := betaR_ur ξ hO 0 (1 - 1)
  obtain ⟨m, hm, hlen, hLR, -⟩ := eta_new hR hk
  have he : (stage ξ 0 (eta (shiftSeq ξ 0) 1)).LR[1]? =
      some (lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) 1)) := by
    change (stageN (shiftSeq ξ 0) (eta (shiftSeq ξ 0) 1)).LR[1]? = _
    rw [hm, hLR, List.getElem?_append_right (by simp only [LRn] at hlen; omega)]
    simp only [LRn] at hlen
    simp [hlen]
  have hp := lr_time ξ hO 0 (i := 1) hk h2 he
  unfold planeEdgeTime at hp
  rw [edgeTime_lamId _ le_rfl] at hp
  have : t' = ((eta (shiftSeq ξ 0) 1 : ℕ) : ℤ) := by
    have := Option.some.inj hp
    simp at this
    omega
  change rightPathPlane ξ (1 - 1) (0, true) = _
  rw [h1, this]

theorem tau1Z_of_tauK {ξ : ℤ → Step} {n : ℕ} (hn : tauK (shiftSeq ξ 0) 1 = some n) :
    tau1Z ξ = (n : ℤ) := by
  simp [tau1Z, hn]

/-- **GEO-1 (rooting).**  `ι(λ_{τ₁})` is the *leftmost* outgoing edge of `x̄_1 = λ̄_0^+`, and `τ̄₁` is its
rightmost outgoing edge. -/
theorem geo_root {ξ η : ℤ → Step} (hOξ : OscZ ξ) (hOη : OscZ η) (I : MirrorPlaneIso ξ η)
    (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    leftOutPlane η 0 true = some (I.tm (tau1Z ξ)) ∧ rightOutPlane η 0 true = some (tau1Z η) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hτ
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hτ'
  rw [tau1Z_of_tauK hn, tau1Z_of_tauK hn']
  refine ⟨?_, ?_⟩
  · have h := I.betaR_leftPath 0 1
    rw [show betaR ξ 0 1 = some (n : ℤ) from lemma43R_det hOξ hn] at h
    simp only [Option.map_some, PNat.one_coe, Nat.sub_self, I.tm_zero] at h
    exact h.symm
  · exact lemma43R_det hOη hn'

end BipolarBusemann

end
