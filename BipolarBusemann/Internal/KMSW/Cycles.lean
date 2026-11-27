module

public import Mathlib

/-!
# KMSW procedure: a partition of `[0, N)` into cyclically ordered lists is a permutation

For a list of lists `cs` whose concatenation is a permutation of `List.range N`, the "next entry of the list
containing `d`" (cyclically) is a permutation `phiPerm` of `Fin N`; its cycles are exactly the lists of `cs`.
This is the combinatorial content of `KState.phi?` (packet K1).  Everything here is generic in `cs`.
-/

@[expose] public section

namespace BipolarBusemann

namespace CycPart

/-- The cyclic successor of `d` in the list of `cs` containing it (the shape of `KState.phi?`). -/
def succIn (cs : List (List ℕ)) (d : ℕ) : Option ℕ :=
  (cs.find? (fun l => d ∈ l)).bind (fun l => (l.drop ((l.idxOf d + 1) % l.length)).head?)

/-- The cyclic successor of `d` in the list `l` (default `0`). -/
def nxt (l : List ℕ) (d : ℕ) : ℕ := l.getD ((l.idxOf d + 1) % l.length) 0

theorem nxt_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    nxt l l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  unfold nxt
  rw [hnd.idxOf_getElem i hi]
  simp [List.getD_eq_getElem?_getD, Nat.mod_lt _ (show 0 < l.length by omega)]

theorem nxt_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) : nxt l d ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  unfold nxt
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr hd
  have : (l.idxOf l[i] + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  exact List.getElem_mem _

theorem cyc_unique {cs : List (List ℕ)} (hnd : cs.flatten.Nodup) {l l' : List ℕ} (hc : l ∈ cs)
    (hc' : l' ∈ cs) {d : ℕ} (hd : d ∈ l) (hd' : d ∈ l') : l = l' := by
  by_contra hne
  have h := (List.nodup_flatten.mp hnd).2
  have hdis : List.Disjoint l l' := by
    have : Std.Symm (List.Disjoint (α := ℕ)) := ⟨fun a b h x hx hy => h hy hx⟩
    exact h.forall hc hc' hne
  exact hdis hd hd'

theorem succIn_of_mem {cs : List (List ℕ)} (hnd : cs.flatten.Nodup) {l : List ℕ} (hc : l ∈ cs)
    {d : ℕ} (hd : d ∈ l) : succIn cs d = some (nxt l d) := by
  have hs : (cs.find? (fun l => d ∈ l)).isSome := List.find?_isSome.mpr ⟨l, hc, by simpa using hd⟩
  obtain ⟨l', hc'⟩ := Option.isSome_iff_exists.mp hs
  have hc'mem := List.mem_of_find?_eq_some hc'
  have hc'p := List.find?_some hc'
  have hdc' : d ∈ l' := by simpa using hc'p
  have := cyc_unique hnd hc hc'mem hd hdc'
  subst this
  have hlt : (l.idxOf d + 1) % l.length < l.length := Nat.mod_lt _ (List.length_pos_of_mem hd)
  simp only [succIn, hc', Option.bind_some, List.head?_drop, nxt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]

theorem exists_cyc {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) {d : ℕ}
    (hd : d < N) : ∃ l ∈ cs, d ∈ l := by
  have : d ∈ cs.flatten := hp.mem_iff.mpr (List.mem_range.mpr hd)
  simpa [List.mem_flatten] using this

theorem lt_of_cyc {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) {l : List ℕ}
    (hc : l ∈ cs) {d : ℕ} (hd : d ∈ l) : d < N := by
  have : d ∈ cs.flatten := List.mem_flatten.mpr ⟨l, hc, hd⟩
  simpa using hp.mem_iff.mp this

/-- The successor function on `Fin N`. -/
def phiFun {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) (d : Fin N) : Fin N :=
  ⟨(succIn cs d.1).getD 0, by
    obtain ⟨l, hc, hd⟩ := exists_cyc hp d.2
    have hnd : cs.flatten.Nodup := hp.nodup_iff.mpr List.nodup_range
    rw [succIn_of_mem hnd hc hd]
    exact lt_of_cyc hp hc (nxt_mem hd)⟩

theorem phiFun_val {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) {l : List ℕ}
    (hc : l ∈ cs) (d : Fin N) (hd : d.1 ∈ l) : (phiFun hp d).1 = nxt l d.1 := by
  have hnd : cs.flatten.Nodup := hp.nodup_iff.mpr List.nodup_range
  simp [phiFun, succIn_of_mem hnd hc hd]

theorem phiFun_injective {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) :
    Function.Injective (phiFun hp) := by
  have hnd : cs.flatten.Nodup := hp.nodup_iff.mpr List.nodup_range
  intro x y hxy
  obtain ⟨l, hc, hx⟩ := exists_cyc hp x.2
  obtain ⟨l', hc', hy⟩ := exists_cyc hp y.2
  have h1 := phiFun_val hp hc x hx
  have h2 := phiFun_val hp hc' y hy
  have hxm : (phiFun hp x).1 ∈ l := h1 ▸ nxt_mem hx
  have hym : (phiFun hp y).1 ∈ l' := h2 ▸ nxt_mem hy
  have hcc : l = l' := cyc_unique hnd hc hc' (d := (phiFun hp x).1) hxm (hxy ▸ hym)
  subst hcc
  have hcn : l.Nodup := (List.nodup_flatten.mp hnd).1 l hc
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  have e1 : nxt l x.1 = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    rw [← hix]; exact nxt_getElem hcn hi
  have e2 : nxt l y.1 = l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    rw [← hjy]; exact nxt_getElem hcn hj
  have : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    rw [← e1, ← e2, ← h1, ← h2]; exact congrArg Fin.val hxy
  have hij := (hcn.getElem_inj_iff).mp this
  have : i = j := by
    by_cases a : i + 1 < l.length <;> by_cases b : j + 1 < l.length
    · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at hij; omega
    · have : j + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt a, this, Nat.mod_self] at hij; omega
    · have : i + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt b, this, Nat.mod_self] at hij; omega
    · omega
  subst this
  exact Fin.ext (by rw [← hix, ← hjy])

/-- The permutation of `Fin N` whose cycles are the lists of `cs`. -/
noncomputable def phiPerm {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (phiFun hp) (Finite.injective_iff_bijective.mp (phiFun_injective hp))

theorem phiPerm_val {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) {l : List ℕ}
    (hc : l ∈ cs) (d : Fin N) (hd : d.1 ∈ l) : (phiPerm hp d).1 = nxt l d.1 :=
  phiFun_val hp hc d hd

theorem phiPerm_mem {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N)) {l : List ℕ}
    (hc : l ∈ cs) (d : Fin N) (hd : d.1 ∈ l) : (phiPerm hp d).1 ∈ l := by
  rw [phiPerm_val hp hc d hd]; exact nxt_mem hd

theorem phiPerm_pow_mem {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N))
    {l : List ℕ} (hc : l ∈ cs) (k : ℕ) (d : Fin N) (hd : d.1 ∈ l) : ((phiPerm hp ^ k) d).1 ∈ l := by
  induction k generalizing d with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact ih _ (phiPerm_mem hp hc d hd)

/-- Moving along a list `l` of `cs`: `φ^k l[i] = l[(i+k) % |l|]`. -/
theorem phiPerm_pow_getElem {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N))
    {l : List ℕ} (hc : l ∈ cs) (k : ℕ) (i : ℕ) (hi : i < l.length) :
    (((phiPerm hp ^ k) ⟨l[i], lt_of_cyc hp hc (List.getElem_mem _)⟩ : Fin N)).1 =
      l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have hcn : l.Nodup := (List.nodup_flatten.mp (hp.nodup_iff.mpr List.nodup_range)).1 l hc
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hmem : (((phiPerm hp ^ k) ⟨l[i], lt_of_cyc hp hc (List.getElem_mem _)⟩ : Fin N)).1 ∈ l :=
      phiPerm_pow_mem hp hc k _ (List.getElem_mem _)
    rw [phiPerm_val hp hc _ hmem, ih]
    have := nxt_getElem hcn (i := (i + k) % l.length) (Nat.mod_lt _ (by omega))
    rw [this]
    congr 1
    rw [Nat.mod_add_mod, add_assoc]

theorem sameCycle_of_mem {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N))
    {l : List ℕ} (hc : l ∈ cs) {x y : Fin N} (hx : x.1 ∈ l) (hy : y.1 ∈ l) :
    (phiPerm hp).SameCycle x y := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  refine ⟨((j + l.length - i : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have := phiPerm_pow_getElem hp hc (j + l.length - i) i hi
  have hx' : x = ⟨l[i], lt_of_cyc hp hc (List.getElem_mem _)⟩ := Fin.ext hix.symm
  rw [hx', this]
  have : (i + (j + l.length - i)) % l.length = j := by
    rw [show i + (j + l.length - i) = j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp only [this]
  exact hjy

theorem mem_of_sameCycle {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N))
    {l : List ℕ} (hc : l ∈ cs) {x y : Fin N} (hx : x.1 ∈ l) (h : (phiPerm hp).SameCycle x y) :
    y.1 ∈ l := by
  obtain ⟨k, hk⟩ := h.exists_pow_eq'
  rw [← hk.2]
  exact phiPerm_pow_mem hp hc k x hx

/-- The cycles of `phiPerm` (the face quotient) are in bijection with the (non-empty) lists of `cs`. -/
theorem card_faceQuot {cs : List (List ℕ)} {N : ℕ} (hp : cs.flatten.Perm (List.range N))
    (hne : ∀ l ∈ cs, l ≠ []) (σ : Equiv.Perm (Fin N)) (hσ : σ = phiPerm hp)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = cs.length := by
  subst hσ
  have hnd : cs.flatten.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hpw := (List.nodup_flatten.mp hnd).2
  have hhead : ∀ i (hi : i < cs.length), 0 < (cs[i]).length := fun i hi =>
    List.length_pos_iff.mpr (hne _ (List.getElem_mem hi))
  let g : Fin cs.length → Quotient (Equiv.Perm.SameCycle.setoid (phiPerm hp)) := fun i =>
    Quotient.mk _ ⟨(cs[i.1])[0]'(hhead i.1 i.2),
      lt_of_cyc hp (List.getElem_mem i.2) (List.getElem_mem _)⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro i j hij
      have hsc : (phiPerm hp).SameCycle ⟨(cs[i.1])[0]'(hhead i.1 i.2), lt_of_cyc hp (List.getElem_mem i.2)
          (List.getElem_mem _)⟩ ⟨(cs[j.1])[0]'(hhead j.1 j.2), lt_of_cyc hp (List.getElem_mem j.2)
          (List.getElem_mem _)⟩ := Quotient.exact hij
      have hb : (cs[j.1])[0]'(hhead j.1 j.2) ∈ cs[i.1] :=
        mem_of_sameCycle hp (List.getElem_mem i.2) (x := ⟨(cs[i.1])[0]'(hhead i.1 i.2),
          lt_of_cyc hp (List.getElem_mem i.2) (List.getElem_mem _)⟩) (List.getElem_mem _) hsc
      by_contra hne'
      have hij' : i.1 ≠ j.1 := fun h => hne' (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt) hb (List.getElem_mem _)
      · exact (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hlt) (List.getElem_mem _) hb
    · intro q
      induction q using Quotient.inductionOn with
      | _ d =>
        obtain ⟨l, hl, hd⟩ := exists_cyc hp d.2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
        refine ⟨⟨i, hi⟩, Quotient.sound ?_⟩
        exact sameCycle_of_mem hp hl (List.getElem_mem _) hd
  rw [← Fintype.card_fin cs.length]
  exact (Fintype.card_of_bijective hbij).symm

end CycPart


end BipolarBusemann

end
