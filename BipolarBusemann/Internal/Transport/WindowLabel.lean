module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Window

/-!
# Labels of window darts, compatibility, and windows containing a dart (packet LL-T4c1, part 2)

* `dartLab_eq_some`, `dartLab_inj`, `dartLab_present`: labels of present darts of a stage map; a label
  determines the dart;
* `partIso_dartLab`: a window `PartIso` preserves the presence of a label and its parity `σ`;
* `window_label_agree`: **compatibility in `K` and `r`**: two window partial isomorphisms (for different
  windows and radii) send darts with the same label to darts with the same label;
* `exists_reach_of_good`: every dart of a good stage map is at finite distance of the root;
* `exists_window_for_label`: every label `(j, σ)` is a dart of `Reach r` of `winRF ξ K` for all large
  `K` and `r`; `exists_admissible_window_for_label`: with admissible windows for `ξ` and `η`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-! ### Labels -/

theorem dartLab_eq_some (ξ : ℤ → Step) (a : ℤ) (k d : ℕ) (t : ℤ) (σ : Bool) :
    dartLab ξ a k d = some (t, σ) ↔
      ∃ i ≤ k, lamId (shiftSeq ξ a) i = d / 2 ∧ t = a + (i : ℤ) ∧ σ = (d % 2 == 1) := by
  unfold dartLab
  constructor
  · intro h
    obtain ⟨t', ht, he⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i, hi, rfl⟩ := exists_of_planeEdgeTime ht
    obtain ⟨hik, hlam⟩ := edgeTime_some _ hi
    simp only [Prod.mk.injEq] at he
    exact ⟨i, hik, hlam, he.1.symm, he.2.symm⟩
  · rintro ⟨i, hik, hlam, rfl, rfl⟩
    have h2 : edgeTime (shiftSeq ξ a) k (d / 2) = some i := by
      rw [← hlam]; exact edgeTime_lamId _ hik
    rw [planeEdgeTime_of_some h2]
    rfl

/-- A label determines the dart. -/
theorem dartLab_inj (ξ : ℤ → Step) (a : ℤ) (k : ℕ) {d d' : ℕ} {l : ℤ × Bool}
    (h : dartLab ξ a k d = some l) (h' : dartLab ξ a k d' = some l) : d = d' := by
  obtain ⟨t, σ⟩ := l
  obtain ⟨i, hik, hlam, ht, hσ⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h
  obtain ⟨i', hik', hlam', ht', hσ'⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h'
  have hii : i = i' := by omega
  subst hii
  have h1 : d / 2 = d' / 2 := hlam.symm.trans hlam'
  have h2 : (d % 2 == 1) = (d' % 2 == 1) := hσ.symm.trans hσ'
  have h3 : d % 2 = d' % 2 := by
    rcases Nat.mod_two_eq_zero_or_one d with a | a <;> rcases Nat.mod_two_eq_zero_or_one d' with b | b <;>
      first | omega | (simp [a, b] at h2)
  omega

/-- A labelled dart is a dart of the stage map, and its edge is present. -/
theorem dartLab_present (ξ : ℤ → Step) (a : ℤ) (k d : ℕ) {l : ℤ × Bool}
    (h : dartLab ξ a k d = some l) :
    d < 2 * (stage ξ a k).E.length ∧ ((stage ξ a k).edge (d / 2)).missing = false := by
  obtain ⟨t, σ⟩ := l
  obtain ⟨i, hik, hlam, -, -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h
  have hlt := lamId_lt_ext (shiftSeq ξ a) hik
  rw [hlam] at hlt
  refine ⟨show d < 2 * (stageN (shiftSeq ξ a) k).E.length by omega, ?_⟩
  have := stageN_present (shiftSeq ξ a) hik (lamId_lt _ i) (lamId_present _ i)
  rw [hlam] at this
  exact this

/-- Every label `(j, σ)` with `-K ≤ j ≤ K` is the label of a dart of the window map. -/
theorem exists_dart_of_label (ξ : ℤ → Step) {K : ℕ} {j : ℤ} (hj : -(K : ℤ) ≤ j) (hj' : j ≤ K)
    (σ : Bool) : ∃ d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length),
      dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) := by
  have hi : (j + K).toNat ≤ 2 * K := by omega
  have hlt := lamId_lt_ext (shiftSeq ξ (-(K : ℤ))) hi
  refine ⟨⟨2 * lamId (shiftSeq ξ (-(K : ℤ))) (j + K).toNat + (if σ then 1 else 0), ?_⟩, ?_⟩
  · have : (stage ξ (-(K : ℤ)) (2 * K)) = stageN (shiftSeq ξ (-(K : ℤ))) (2 * K) := rfl
    rw [this]
    split_ifs <;> omega
  · rw [dartLab_eq_some]
    refine ⟨(j + K).toNat, hi, ?_, by omega, ?_⟩
    · cases σ <;> simp <;> omega
    · cases σ <;> simp <;> omega

/-! ### Labels and partial isomorphisms -/

/-- A window `PartIso` sends a labelled dart of the ball to a labelled dart with the same `σ`. -/
theorem partIso_dartLab {ξ η : ℤ → Step} {K K' r : ℕ}
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (h : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)} (hd : d ∈ (winRF ξ K).Keep r)
    {t : ℤ} {σ : Bool} (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, σ)) :
    ∃ t' : ℤ, dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (t', σ) := by
  have hd' : d ∈ (winRF ξ K).mirror.Keep r := by rw [RFMapOn.Keep_mirror]; exact hd
  obtain ⟨-, hpres⟩ := dartLab_present _ _ _ _ hl
  have hmiss : ((stage η (-(K' : ℤ)) (2 * K')).edge ((ι d).1 / 2)).missing = false := by
    have := h.miss d hd'
    exact this.trans hpres
  have htail := h.tail d hd'
  have hpar : (ι d).1 % 2 = d.1 % 2 := by
    change decide ((ι d).1 % 2 = 0 ∧ ((stage η (-(K' : ℤ)) (2 * K')).edge ((ι d).1 / 2)).missing = false)
      = decide (d.1 % 2 = 0 ∧ ((stage ξ (-(K : ℤ)) (2 * K)).edge (d.1 / 2)).missing = false) at htail
    rw [hmiss, hpres] at htail
    simp only [and_true, decide_eq_decide] at htail
    omega
  have hlt : (ι d).1 / 2 < (stageN (shiftSeq η (-(K' : ℤ))) (2 * K')).E.length := by
    have := (ι d).2
    change (ι d).1 < 2 * (stageN (shiftSeq η (-(K' : ℤ))) (2 * K')).E.length at this
    omega
  obtain ⟨i, hi, he⟩ := edgeTime_present (shiftSeq η (-(K' : ℤ))) (2 * K') hlt hmiss
  refine ⟨-(K' : ℤ) + i, ?_⟩
  unfold dartLab
  rw [planeEdgeTime_of_some he]
  obtain ⟨i0, -, -, -, hσ⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hl
  simp only [Option.map_some, hpar, ← hσ]

/-- Pulling back membership in a smaller reach along a partial isomorphism. -/
theorem reach_pull {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} {ι : D → D'} {r s : ℕ} (h : PartIso A B s ι) (hrs : r ≤ s)
    {d : D} (hd : d ∈ A.Reach s) (hι : ι d ∈ B.Reach r) : d ∈ A.Reach r := by
  rw [h.reach_image r hrs] at hι
  obtain ⟨d', hd', he⟩ := hι
  have : d' = d :=
    h.inj (Or.inl (Reach_mono A hrs hd')) (Or.inl hd) he
  exact this ▸ hd'

theorem gev_anti {ξ : ℤ → Step} {K r r' : ℕ} (h : r' ≤ r) (hG : ξ ∈ GEv K r) : ξ ∈ GEv K r' :=
  fun d hd => hG d (Reach_mono _ h hd)

theorem gev_mono_ge {ξ : ℤ → Step} {K K' r r' : ℕ} (hK : K ≤ K') (hr : r' ≤ r) (hG : ξ ∈ GEv K r) :
    ξ ∈ GEv K' r' :=
  gev_anti hr (gev_mono ξ hK hG).1

/-- **Compatibility in `K` and `r`.**  Two window partial isomorphisms `ι` (window `K, K'`, radius `r`)
and `ι1` (window `L, L'`, radius `s`), applied to darts of the balls of `ξ` carrying the same label
`(t, σ)`, give darts of `η` carrying the same label (with the same `σ`). -/
theorem window_label_agree {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {K K' r L L' s : ℕ}
    (hK : ξ ∈ GEv K r) (hK' : η ∈ GEv K' r) (hL : ξ ∈ GEv L s) (hL' : η ∈ GEv L' s)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    {ι1 : Fin (2 * (stage ξ (-(L : ℤ)) (2 * L)).E.length) →
      Fin (2 * (stage η (-(L' : ℤ)) (2 * L')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    (hι1 : PartIso (winRF ξ L).mirror (winRF η L') s ι1)
    {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)} (hd : d ∈ (winRF ξ K).Reach r)
    {d1 : Fin (2 * (stage ξ (-(L : ℤ)) (2 * L)).E.length)} (hd1 : d1 ∈ (winRF ξ L).Reach s)
    {t : ℤ} {σ : Bool} (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, σ))
    (hl1 : dartLab ξ (-(L : ℤ)) (2 * L) d1.1 = some (t, σ)) :
    ∃ t' : ℤ, dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (t', σ) ∧
      dartLab η (-(L' : ℤ)) (2 * L') (ι1 d1).1 = some (t', σ) := by
  obtain ⟨π, hπ⟩ := exists_winEmb ξ (le_max_left K L)
  obtain ⟨π1, hπ1⟩ := exists_winEmb ξ (le_max_right K L)
  obtain ⟨π', hπ'⟩ := exists_winEmb η (le_max_left K' L')
  obtain ⟨π1', hπ1'⟩ := exists_winEmb η (le_max_right K' L')
  have hπeq : π d = π1 d1 :=
    Fin.ext (dartLab_inj ξ (-((max K L : ℕ) : ℤ)) (2 * max K L) (hπ.label d _ hl)
      (hπ1.label d1 _ hl1))
  -- reduce to the common radius `min r s`
  have hboth : d ∈ (winRF ξ K).Reach (min r s) ∧ d1 ∈ (winRF ξ L).Reach (min r s) := by
    rcases le_total r s with hrs | hsr
    · rw [min_eq_left hrs]
      refine ⟨hd, reach_pull (hπ1.partIso s hL) hrs hd1 ?_⟩
      rw [← hπeq]; exact hπ.reach r d hd
    · rw [min_eq_right hsr]
      refine ⟨reach_pull (hπ.partIso r hK) hsr hd ?_, hd1⟩
      rw [hπeq]; exact hπ1.reach s d1 hd1
  obtain ⟨hdρ, hd1ρ⟩ := hboth
  have hρr : min r s ≤ r := min_le_left _ _
  have hρs : min r s ≤ s := min_le_right _ _
  have hGK : ξ ∈ GEv K (min r s) := gev_anti hρr hK
  have hGL : ξ ∈ GEv L (min r s) := gev_anti hρs hL
  have hGK' : η ∈ GEv K' (min r s) := gev_anti hρr hK'
  have hGL' : η ∈ GEv L' (min r s) := gev_anti hρs hL'
  obtain ⟨ι2, hι2⟩ := exists_window_partIso (K := max K L) (K' := max K' L') (r := min r s) h1 h2
    (gev_mono_ge (le_max_left _ _) le_rfl hGK) (gev_mono_ge (le_max_left _ _) le_rfl hGK')
  have hkd : d ∈ (winRF ξ K).mirror.Keep (min r s) := by
    rw [RFMapOn.Keep_mirror]; exact Or.inl hdρ
  have hkd1 : d1 ∈ (winRF ξ L).mirror.Keep (min r s) := by
    rw [RFMapOn.Keep_mirror]; exact Or.inl hd1ρ
  have e1 : ι2 (π d) = π' (ι d) := by
    have pa := ((hπ.partIso _ hGK).mirror_both).comp hι2
    have pb := (hι.mono hρr).comp (hπ'.partIso _ hGK')
    exact pa.unique pb d hkd
  have e2 : ι2 (π1 d1) = π1' (ι1 d1) := by
    have pa := ((hπ1.partIso _ hGL).mirror_both).comp hι2
    have pb := (hι1.mono hρs).comp (hπ1'.partIso _ hGL')
    exact pa.unique pb d1 hkd1
  have e3 : π' (ι d) = π1' (ι1 d1) := by rw [← e1, ← e2, hπeq]
  obtain ⟨t', ht'⟩ := partIso_dartLab hι (Or.inl hd) hl
  obtain ⟨t1, ht1⟩ := partIso_dartLab hι1 (Or.inl hd1) hl1
  have l1 := hπ'.label _ _ ht'
  have l2 := hπ1'.label _ _ ht1
  rw [e3, l2] at l1
  have : (t1, σ) = (t', σ) := Option.some.inj l1
  have ht : t1 = t' := (Prod.mk.inj this).1
  subst ht
  exact ⟨t1, ht', ht1⟩

/-! ### Every dart is at finite distance of the root -/

/-- In a good stage map every dart is in `Reach n` for some `n`. -/
theorem exists_reach_of_good {s : KState} (hs : Good s) (r0 d : Fin (2 * s.E.length)) :
    ∃ n, d ∈ (kRF s hs r0).Reach n := by
  let A := kRF s hs r0
  let Q : ℕ → Prop := fun a => ∃ h : a < 2 * s.E.length, ∃ n, (⟨a, h⟩ : Fin (2 * s.E.length)) ∈ A.Reach n
  have hrot : ∀ z : Fin (2 * s.E.length), A.rot (phiOf hs z) = A.edgeInv z := by
    intro z
    change (alphaPerm s.E.length * (phiOf hs)⁻¹) (phiOf hs z) = alphaPerm s.E.length z
    simp
  have hphi : ∀ (z : Fin (2 * s.E.length)) (n : ℕ), z ∈ A.Reach n → phiOf hs z ∈ A.Reach (n + 1) := by
    intro z n hz
    rw [Reach_rot_iff A (n + 1), hrot]
    exact Or.inr ⟨z, hz, Equiv.Perm.SameCycle.refl _ _⟩
  have hCR : ∀ a b : ℕ, CR s a b → Q a → Q b := by
    rintro a b (⟨l, hl, ha, hb⟩ | ⟨ha, hb, rfl⟩) ⟨ha', n, hn⟩
    · have hb' : b < 2 * s.E.length := CycPart.lt_of_cyc hs.perm hl hb
      refine ⟨hb', ?_⟩
      have hsc := CycPart.sameCycle_of_mem hs.perm hl (x := ⟨a, ha'⟩) (y := ⟨b, hb'⟩) ha hb
      obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
      have key : ∀ k : ℕ, ∃ m, ((phiOf hs ^ k) ⟨a, ha'⟩) ∈ A.Reach m := by
        intro k
        induction k with
        | zero => exact ⟨n, by simpa using hn⟩
        | succ k ih =>
          obtain ⟨m, hm⟩ := ih
          exact ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply]; exact hphi _ _ hm⟩
      obtain ⟨m, hm⟩ := key k
      exact ⟨m, by rw [← hk]; exact hm⟩
    · refine ⟨hb, n + 1, ?_⟩
      exact Or.inr ⟨⟨a, ha⟩, hn, by
        have : A.edgeInv ⟨a, ha⟩ = ⟨a ^^^ 1, hb⟩ := Fin.ext rfl
        rw [this]⟩
  have hQ : ∀ a b : ℕ, Relation.ReflTransGen (CR s) a b → Q a → Q b := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ hr ih => exact fun q => hCR _ _ hr (ih q)
  have hroot : Q r0.1 := ⟨r0.2, 0, Equiv.Perm.SameCycle.refl _ _⟩
  have h0 := hs.conn r0.1 r0.2
  have hd0 := hs.conn d.1 d.2
  have : Relation.ReflTransGen (CR s) r0.1 d.1 := h0.trans (rtgCR_symm hd0)
  obtain ⟨_, n, hn⟩ := hQ _ _ this hroot
  exact ⟨n, hn⟩

/-! ### Windows containing a dart with a given label -/

/-- **Windows containing a labelled dart.**  Every label `(j, σ)` is the label of a dart of `Reach r`
of the window map `winRF ξ K`, as soon as `K` and `r` are large enough. -/
theorem exists_window_for_label (ξ : ℤ → Step) (j : ℤ) (σ : Bool) :
    ∃ r0 K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ r : ℕ, r0 ≤ r →
      ∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) := by
  obtain ⟨d1, hd1⟩ := exists_dart_of_label ξ (K := j.natAbs) (j := j) (by omega) (by omega) σ
  obtain ⟨r0, hr0⟩ := exists_reach_of_good (good_stage ξ (-(j.natAbs : ℤ)) (2 * j.natAbs))
    (rootFin (shiftSeq ξ (-(j.natAbs : ℤ))) (2 * j.natAbs) j.natAbs (by omega)) d1
  refine ⟨r0, j.natAbs, fun K hK r hr => ?_⟩
  obtain ⟨ι, hι⟩ := exists_winEmb ξ hK
  exact ⟨ι d1, hι.reach r d1 (Reach_mono _ hr hr0), hι.label d1 _ hd1⟩

/-- The same, with admissible windows: for `ξ` and `η` with `VertexExh`, every label is a dart of `Reach r`
of an admissible window of `ξ`, for all large radii `r`. -/
theorem exists_admissible_window_for_label {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η)
    (j : ℤ) (σ : Bool) :
    ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ K K' : ℕ, ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
      ∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) := by
  obtain ⟨r0, K0, h⟩ := exists_window_for_label ξ j σ
  refine ⟨r0, fun r hr => ?_⟩
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ r
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη r
  refine ⟨max K0 Kr, K'r, hKr _ (le_max_right _ _), hK'r _ le_rfl, ?_⟩
  exact h _ (le_max_left _ _) r hr

end BipolarBusemann

end
