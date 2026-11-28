module

public import Mathlib
public import BipolarBusemann.Internal.Transport.FaceCorrMirror
public import BipolarBusemann.Internal.Transport.FaceCorrIso

/-!
# The face-type swap (packet LL-T4e1, part 5; optional)

If the face of the side `σ` of the edge `t` of `ξ` is created by the step `ξ i = face x y`, then the mirror
face of `η` is created by `η k = face y x`.

* `faces_len`: the recorded face created by the step `face x y` has boundaries of lengths `x + 1`, `y + 1`;
* `cyc_len_swap`: a mirror partial isomorphism exchanges the two boundary lengths of the face of a dart;
* `faceSide_mirror_type`: the plane statement.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The recorded faces of a stage: the face created by the step `face x y` (index `i`) has a right boundary
of `x + 1` and a left boundary of `y + 1` active edges. -/
theorem faces_len (ζ : ℕ → Step) (k : ℕ) :
    ∀ rl ∈ (stageN ζ k).faces, ∃ i x y : ℕ, 1 ≤ i ∧ i ≤ k ∧ ζ (i - 1) = Step.face x y ∧
      rl.2.head? = some (lamId ζ i) ∧ rl.1.length = x + 1 ∧ rl.2.length = y + 1 := by
  induction k with
  | zero => intro rl h; simp [stageN, KState.init] at h
  | succ k ih =>
    intro rl hrl
    have hrl' : rl ∈ ((stageN ζ k).step (ζ k)).faces := hrl
    cases hz : ζ k with
    | east =>
      rw [hz] at hrl'
      change rl ∈ (stageN ζ k).stepEast.faces at hrl'
      have : rl ∈ (stageN ζ k).faces := by
        cases hUR : (stageN ζ k).UR with
        | nil => rwa [(stepEast_nil_fields _ hUR).2.2.2.2.2.2] at hrl'
        | cons f UR' => rwa [(stepEast_cons_fields _ f UR' hUR).2.2.2.2.2.2] at hrl'
      obtain ⟨i, x, y, h1, h2, h3, h4, h5, h6⟩ := ih rl this
      exact ⟨i, x, y, h1, by omega, h3, h4, h5, h6⟩
    | face x y =>
      rw [hz] at hrl'
      change rl ∈ ((stageN ζ k).stepFace x y).faces at hrl'
      rw [stepFace_faces, List.mem_append] at hrl'
      rcases hrl' with h1 | h1
      · obtain ⟨i, x', y', h1, h2, h3, h4, h5, h6⟩ := ih rl h1
        exact ⟨i, x', y', h1, by omega, h3, h4, h5, h6⟩
      · rw [List.mem_singleton] at h1
        subst h1
        have hlam : lamId ζ (k + 1) = (stageN ζ k).E.length + fm (stageN ζ k) x := by
          rw [lamId_succ, hz]; exact active_stepFace _ x y
        have hUL : (stageN ζ k).UL ≠ [] := (good_stageN ζ k).inv.wf.ne
        have hk : 0 < (stageN ζ k).UL.length := List.length_pos_iff.mpr hUL
        refine ⟨k + 1, x, y, by omega, le_rfl, by simpa using hz, by simp [hlam], ?_, by simp⟩
        simp only [List.length_append, List.length_map, List.length_range, List.length_drop]
        simp only [fm, fj, faceM, faceJ]
        omega

theorem faceCycle_countP_even (rl : List ℕ × List ℕ) :
    (faceCycle rl).countP (fun a => decide (a % 2 = 0)) = rl.1.length := by
  unfold faceCycle
  rw [List.countP_append, List.countP_map, List.countP_map]
  have h1 : List.countP ((fun a => decide (a % 2 = 0)) ∘ fun x => 2 * x) rl.1 = rl.1.length :=
    List.countP_eq_length.2 (fun a _ => by simp)
  have h2 : List.countP ((fun a => decide (a % 2 = 0)) ∘ fun x => 2 * x + 1) rl.2.reverse = 0 :=
    List.countP_eq_zero.2 (fun a _ => by simp)
  rw [h1, h2]; simp

theorem faceCycle_countP_odd (rl : List ℕ × List ℕ) :
    (faceCycle rl).countP (fun a => decide (a % 2 = 1)) = rl.2.length := by
  unfold faceCycle
  rw [List.countP_append, List.countP_map, List.countP_map]
  have h1 : List.countP ((fun a => decide (a % 2 = 1)) ∘ fun x => 2 * x) rl.1 = 0 :=
    List.countP_eq_zero.2 (fun a _ => by simp)
  have h2 : List.countP ((fun a => decide (a % 2 = 1)) ∘ fun x => 2 * x + 1) rl.2.reverse =
      rl.2.length :=
    by rw [List.countP_eq_length.2 (fun a _ => by simp)]; simp
  rw [h1, h2]; simp

/-- **A mirror partial isomorphism exchanges the two boundary lengths of a face.** -/
theorem cyc_len_swap {s S : KState} (hs : Good s) (hS : Good S) {r0 : Fin (2 * s.E.length)}
    {r0' : Fin (2 * S.E.length)} {R : ℕ} {ι : Fin (2 * s.E.length) → Fin (2 * S.E.length)}
    (hι : PartIso (kRF s hs r0).mirror (kRF S hS r0') R ι)
    (hint : ∀ y ∈ (kRF s hs r0).Reach R, IntV s (s.vt y.1))
    {d : Fin (2 * s.E.length)} (hc : PartIso.CycIn (kRF s hs r0) R d)
    {rl rl' : List ℕ × List ℕ} (hrl : rl ∈ s.faces) (hd : d.1 ∈ faceCycle rl)
    (hrl' : rl' ∈ S.faces) (hd' : (ι ((kRF s hs r0).edgeInv d)).1 ∈ faceCycle rl') :
    rl.1.length = rl'.2.length ∧ rl.2.length = rl'.1.length := by
  set A := kRF s hs r0 with hA
  set B := kRF S hS r0' with hB
  have hphiA : A.phi = phiOf hs := kRF_phi hs r0
  have hphiB : B.phi = phiOf hS := kRF_phi hS r0'
  have hnd : s.cycles.flatten.Nodup := hs.perm.nodup_iff.mpr List.nodup_range
  have hnd' : S.cycles.flatten.Nodup := hS.perm.nodup_iff.mpr List.nodup_range
  have hndL : (faceCycle rl).Nodup :=
    (List.nodup_flatten.mp hnd).1 _ (faceCycle_mem_cycles hrl)
  have hndL' : (faceCycle rl').Nodup :=
    (List.nodup_flatten.mp hnd').1 _ (faceCycle_mem_cycles hrl')
  have hLlt : ∀ x ∈ faceCycle rl, x < 2 * s.E.length := fun x hx => faceCycle_lt hs hrl hx
  have hcycA : ∀ x (hx : x ∈ faceCycle rl), A.phi.SameCycle d ⟨x, hLlt x hx⟩ := by
    intro x hx
    rw [hphiA]
    exact CycPart.sameCycle_of_mem hs.perm (faceCycle_mem_cycles hrl) hd hx
  let g : ℕ → ℕ := fun x => if h : x < 2 * s.E.length then (ι (A.edgeInv ⟨x, h⟩)).1 else 0
  have hg : ∀ x (hx : x ∈ faceCycle rl), g x = (ι (A.edgeInv ⟨x, hLlt x hx⟩)).1 := by
    intro x hx; simp [g, hLlt x hx]
  -- parity flips
  have parity : ∀ z : Fin (2 * s.E.length), A.edgeInv z ∈ A.Reach R →
      (ι (A.edgeInv z)).1 % 2 ≠ z.1 % 2 := by
    intro z hz
    have hmiss : (s.edge ((A.edgeInv z).1 / 2)).missing = false :=
      IntV.present hs (hint _ hz) rfl (A.edgeInv z).2
    have ht := hι.tail (A.edgeInv z) (by rw [RFMapOn.Keep_mirror]; exact Or.inl hz)
    have hm := hι.miss (A.edgeInv z) (by rw [RFMapOn.Keep_mirror]; exact Or.inl hz)
    have hm' : (S.edge ((ι (A.edgeInv z)).1 / 2)).missing = false := hm.trans hmiss
    change decide ((ι (A.edgeInv z)).1 % 2 = 0 ∧ (S.edge ((ι (A.edgeInv z)).1 / 2)).missing = false)
      = decide ((A.edgeInv z).1 % 2 = 0 ∧ (s.edge ((A.edgeInv z).1 / 2)).missing = false) at ht
    rw [hm', hmiss] at ht
    simp only [and_true, decide_eq_decide] at ht
    have := xor1_mod_ne z.1
    have e : (A.edgeInv z).1 = z.1 ^^^ 1 := rfl
    omega
  have hperm : (faceCycle rl').Perm ((faceCycle rl).map g) := by
    have hinj : ∀ x ∈ faceCycle rl, ∀ y ∈ faceCycle rl, g x = g y → x = y := by
      intro x hx y hy hxy
      rw [hg x hx, hg y hy] at hxy
      have h1 := hc _ (hcycA x hx)
      have h2 := hc _ (hcycA y hy)
      have := hι.inj (by rw [RFMapOn.Keep_mirror]; exact Or.inl h1)
        (by rw [RFMapOn.Keep_mirror]; exact Or.inl h2) (Fin.ext hxy)
      have := A.edgeInv.injective this
      exact congrArg Fin.val this
    rw [List.perm_ext_iff_of_nodup hndL' (hndL.map_on hinj)]
    intro a
    constructor
    · intro ha
      have halt := faceCycle_lt hS hrl' ha
      have hsc : B.phi.SameCycle (ι (A.edgeInv d)) ⟨a, halt⟩ := by
        rw [hphiB]
        exact CycPart.sameCycle_of_mem hS.perm (faceCycle_mem_cycles hrl') hd' ha
      obtain ⟨x, hx, hxy⟩ := hι.phi_cycle_surj hc hsc
      have hxL : x.1 ∈ faceCycle rl := by
        rw [hphiA] at hx
        exact CycPart.mem_of_sameCycle hs.perm (faceCycle_mem_cycles hrl) hd hx
      refine List.mem_map.2 ⟨x.1, hxL, ?_⟩
      rw [hg x.1 hxL]
      have : (⟨x.1, hLlt x.1 hxL⟩ : Fin (2 * s.E.length)) = x := Fin.ext rfl
      rw [this, ← hxy]
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      rw [hg x hx]
      have hsc := (hι.phi_sameCycle_iff hc (hc _ (hcycA x hx))).1 (hcycA x hx)
      rw [hphiB] at hsc
      exact CycPart.mem_of_sameCycle hS.perm (faceCycle_mem_cycles hrl') hd' hsc
  have c0 := hperm.countP_eq (fun a => decide (a % 2 = 0))
  have c1 := hperm.countP_eq (fun a => decide (a % 2 = 1))
  rw [List.countP_map] at c0 c1
  have e0 : List.countP ((fun a => decide (a % 2 = 0)) ∘ g) (faceCycle rl) =
      List.countP (fun a => decide (a % 2 = 1)) (faceCycle rl) := by
    apply List.countP_congr
    intro x hx
    have := parity ⟨x, hLlt x hx⟩ (hc _ (hcycA x hx))
    rw [← hg x hx] at this
    simp only [Function.comp, decide_eq_true_eq]
    simp only at this
    omega
  have e1 : List.countP ((fun a => decide (a % 2 = 1)) ∘ g) (faceCycle rl) =
      List.countP (fun a => decide (a % 2 = 0)) (faceCycle rl) := by
    apply List.countP_congr
    intro x hx
    have := parity ⟨x, hLlt x hx⟩ (hc _ (hcycA x hx))
    rw [← hg x hx] at this
    simp only [Function.comp, decide_eq_true_eq]
    simp only at this
    omega
  rw [faceCycle_countP_even] at c0
  rw [faceCycle_countP_odd] at c1
  rw [e0, faceCycle_countP_odd] at c0
  rw [e1, faceCycle_countP_even] at c1
  exact ⟨c1.symm, c0.symm⟩

/-- The step creating a stage face: the face of a dart off the outer cycle, as a recorded face with its boundary
lengths. -/
theorem face_step_of_faceT {ξ : ℤ → Step} {a : ℤ} {k d : ℕ} {i : ℤ}
    (hlt : d < 2 * (stage ξ a k).E.length) (hno : d ∉ (stage ξ a k).outerCycle)
    (h : faceT ξ a k d = some i) :
    ∃ rl ∈ (stage ξ a k).faces, d ∈ faceCycle rl ∧ ∃ x y : ℕ, ξ i = Step.face x y ∧
      rl.1.length = x + 1 ∧ rl.2.length = y + 1 := by
  obtain ⟨rl, hrl, hdl⟩ := Emb.face_dart (good_stage ξ a k) hlt hno
  obtain ⟨i', x, y, h1, h2, h3, h4, h5, h6⟩ := faces_len (shiftSeq ξ a) k rl hrl
  obtain ⟨lam, T, hl, -⟩ := facesShape_stageN (shiftSeq ξ a) k rl hrl
  have hlam : lam = lamId (shiftSeq ξ a) i' := by
    rw [hl] at h4; exact Option.some.inj h4
  have hid : faceIdOfDart (stage ξ a k) d = some lam :=
    faceIdOfDart_eq (good_stage ξ a k) (facesShape_stageN _ _) hrl hl hdl
  have hT : faceT ξ a k d = some (a + (i' : ℤ)) := by
    unfold faceT
    rw [hid, hlam]
    simp [edgeTime_lamId (shiftSeq ξ a) h2]
  rw [hT] at h
  have hi : i = a + (i' : ℤ) := (Option.some.inj h).symm
  refine ⟨rl, hrl, hdl, x, y, ?_, h5, h6⟩
  have : shiftSeq ξ a (i' - 1) = ξ i := by
    unfold shiftSeq
    congr 1
    omega
  rw [← this]; exact h3

/-- **The face-type swap.**  A face of `ξ` created by the step `ξ i = face x y`, on the side `σ` of the edge `t`,
corresponds to the face on the side `!σ` of the edge `tm t` of `η`, which is created by `η k = face y x`. -/
theorem faceSide_mirror_type {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {t : ℤ} {σ : Bool} {i : ℤ}
    (hp : faceSidePlane ξ t σ = some i) :
    ∃ k : ℤ, ∃ a b : ℕ, faceSidePlane η (tm t) (!σ) = some k ∧ ξ i = Step.face a b ∧
      η k = Step.face b a := by
  obtain ⟨r1, K1, hP⟩ := exists_face_cyc ξ hp
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ r1
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη r1
  have hK : ξ ∈ GEv (max K1 Kr) r1 := hKr _ (le_max_right _ _)
  have hK' : η ∈ GEv K'r r1 := hK'r _ le_rfl
  obtain ⟨dp, hdpl, hdpno, hdpc, hdpf⟩ := hP (max K1 Kr) (le_max_left _ _) r1 le_rfl
  obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
  obtain ⟨lp, nop, fp⟩ := face_label_mirror h1 h2 htm hK hK' hι hdpl hdpc
  have hltp := (dartLab_present _ _ _ _ lp).1
  obtain ⟨jp, -, hjp⟩ := faceT_isSome_of_nonouter η (-(K'r : ℤ)) (2 * K'r) hltp nop
  have hip : faceT ξ (-((max K1 Kr : ℕ) : ℤ)) (2 * max K1 Kr) dp.1 = some i := by
    rw [← hdpf, hp]
  obtain ⟨rlA, hrlA, hdA, a, b, hab, hlA1, hlA2⟩ :=
    face_step_of_faceT dp.2 hdpno hip
  obtain ⟨rlB, hrlB, hdB, a', b', hab', hlB1, hlB2⟩ := face_step_of_faceT hltp nop hjp
  have hint := (GS_stage_iff ξ (-((max K1 Kr : ℕ) : ℤ)) (max K1 Kr) r1).2 hK
  have hsw := cyc_len_swap (good_stage ξ (-((max K1 Kr : ℕ) : ℤ)) (2 * max K1 Kr))
    (good_stage η (-(K'r : ℤ)) (2 * K'r)) hι hint hdpc hrlA hdA hrlB hdB
  obtain ⟨hs1, hs2⟩ := hsw
  have e1 : a' = b := by omega
  have e2 : b' = a := by omega
  exact ⟨-(K'r : ℤ) + (jp : ℤ), a, b, by rw [fp, hjp], hab, by rw [hab', e1, e2]⟩

end BipolarBusemann

end
