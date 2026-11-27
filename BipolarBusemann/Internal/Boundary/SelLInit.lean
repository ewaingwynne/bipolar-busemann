module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLKeep2

/-!
# Lemma 2.13, boundaries: the left selector (KL), creation of `LQ` at a pair of `UL` edges (packet IN3)

If `g, f` are consecutive in `UL (stageN ζ N)` then `leftIn (stageN ζ m) (tail f) = some g` for all
`m ≥ N`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem phi_UL_pair {s : KState} (hs : Inv s) {X Y : List ℕ} {a b : ℕ} (h : s.UL = X ++ a :: b :: Y) :
    s.phi? (2 * a) = some (2 * b) := by
  have hnd := rl_nodup hs
  have hOc : s.outerCycle ∈ s.cycles := by simp [cycles]
  have hnodO : s.outerCycle.Nodup := (List.nodup_flatten.mp hnd).1 _ hOc
  have hO : s.outerCycle = X.map (2 * ·) ++ 2 * a :: 2 * b ::
      (Y.map (2 * ·) ++ s.UR.map (2 * ·) ++ s.LR.reverse.map (2 * · + 1) ++
        s.LL.reverse.map (2 * · + 1)) := by
    simp only [outerCycle, h]
    simp [List.append_assoc]
  rw [rl_phi?_of_mem hnd hOc (by rw [hO]; simp), CycPart.rl_nxt_pair hnodO hO]

theorem UL_next {s : KState} (hs : Inv s) {c : ℕ} (hc : c ∈ s.UL) (hca : c ≠ s.active) :
    ∃ c2, s.phi? (2 * c) = some (2 * c2) := by
  obtain ⟨X, Y', hXY⟩ := List.append_of_mem hc
  obtain ⟨c2, Y, hY⟩ : ∃ c2 Y, Y' = c2 :: Y := by
    cases Y' with
    | nil =>
      exfalso
      have h1 := rl_drop_last hs (j := 0) (List.length_pos_iff.mpr hs.wf.ne)
      simp only [List.drop_zero] at h1
      rw [hXY] at h1
      simp at h1
      exact hca h1
    | cons a Y => exact ⟨a, Y, rfl⟩
  subst hY
  exact ⟨c2, phi_UL_pair hs hXY⟩

theorem LQ.init {s : KState} (hs : Good s) (hq : QExtra s) {X Y : List ℕ} {g f : ℕ}
    (hUL : s.UL = X ++ g :: f :: Y) : LQ s ((s.edge f).tail) g := by
  have hw := hs.inv.wf
  have hgU : g ∈ s.UL := by rw [hUL]; simp
  have hfU : f ∈ s.UL := by rw [hUL]; simp
  have hg : g < s.E.length := hw.ul_lt g hgU
  have hf : f < s.E.length := hw.ul_lt f hfU
  have hgp := hw.ul g hgU
  have hfp := hw.ul f hfU
  have hphi := phi_UL_pair hs.inv hUL
  have hgf : (s.edge g).head = (s.edge f).tail := by
    obtain ⟨a0, t1, t2, b, h1, -, -, -⟩ := hs.geo.ex
    rw [hUL, FW_append_iff] at h1
    obtain ⟨c, -, h2⟩ := h1
    rw [FW_cons_iff] at h2
    obtain ⟨-, h3⟩ := h2
    rw [FW_cons_iff] at h3
    exact h3.1.symm
  have hnu : (s.edge f).tail ∉ urV s := hs.inv.snk_pres f hf hfp
  have hnss : (s.edge f).tail ∉ ssV s := by
    rw [← hgf]; exact hs.inv.src_pres g hg hgp
  have hga : g ≠ s.active := by
    intro hh
    apply hnu
    rw [← hgf, hh]; simp [urV]
  refine ⟨hg, hgp, hgf, hnu, (hw.edge_lt hf).1, Or.inl ⟨hgU, hga⟩, ?_⟩
  intro d hd hp hvd hne
  obtain ⟨hodd, hdd⟩ := (presentBwd_iff hd).mp hp
  obtain ⟨n, hn, hnodd, hnd⟩ := corner_next hs hq hg hf hgf hphi hd hodd hvd hne
  have hd1 : d ^^^ 1 < 2 * s.E.length := xor1_lt hd
  have h3 : (phiOf hs ⟨d ^^^ 1, hd1⟩).1 = n := by
    have := (phi?_eq hs ⟨d ^^^ 1, hd1⟩).symm.trans hn
    exact Option.some.inj this
  have hnlt : n < 2 * s.E.length := h3 ▸ (phiOf hs ⟨d ^^^ 1, hd1⟩).2
  have hdc : d ^^^ 1 = 2 * (d / 2) := by
    obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    rw [hk, xor1_odd]; omega
  have hheadc : (s.edge (d / 2)).head = (s.edge f).tail := by
    have : s.vt d = (s.edge (d / 2)).head := by simp [vt, hodd]
    rw [← this]; exact hvd
  have hno : d ^^^ 1 ∉ s.outerCycle := by
    intro hmem
    rw [hdc, mem_outerCycle_iff] at hmem
    rcases hmem with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · have hac : a = d / 2 := by omega
      subst hac
      have hca : d / 2 ≠ s.active := by
        intro hh; apply hnu; rw [← hheadc, hh]; simp [urV]
      obtain ⟨c2, hc2⟩ := UL_next hs.inv ha hca
      rw [hdc, hc2] at hn
      have := Option.some.inj hn
      omega
    · have hac : a = d / 2 := by omega
      subst hac
      rw [hw.ur _ ha] at hdd
      exact absurd hdd (by simp)
    · omega
    · omega
  have hvn : s.vt n = (s.edge f).tail := by
    have h1 : s.vt (phiOf hs ⟨d ^^^ 1, hd1⟩).1 = s.en (d ^^^ 1) := Good.vt_phi hs _
    rw [h3] at h1
    rw [h1, hdc]
    simp [en, hheadc]
  have hpn : s.presentBwd n = true := by
    rw [presentBwd_iff hnlt]
    refine ⟨hnodd, ?_⟩
    by_contra hm
    have hm' : (s.edge (n / 2)).missing = true := by simpa using hm
    have hhn : (s.edge (n / 2)).head = (s.edge f).tail := by
      have : s.vt n = (s.edge (n / 2)).head := by simp [vt, hnodd]
      rw [← this]; exact hvn
    rcases hs.geo.miss (n / 2) (by omega) hm' with hu | hl
    · exact hnu (hhn ▸ Inv.head_mem_urV hu)
    · exact hnss (hhn ▸ (hs.inv.src_ll _ hl).2)
  unfold KState.isLeftIn
  rw [hp]
  have hrn : s.rightNb d = some n := hn
  rw [hrn]
  simp [hno, hnd, hpn]

end KState

end BipolarBusemann

end
