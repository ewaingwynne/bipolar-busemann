module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodRegion
public import BipolarBusemann.Internal.Quadrant.InfGeodFaceDict
public import BipolarBusemann.Frozen.Infinite.BetweenEdgesHalf

/-!
# The frozen `BetweenEdgesHalf` on the edges of a bead (packet G4b, part 3)

Let `K : KIso (stageN ζ m) M` for a cut stage `m`, let `g` and `R` be lists of forward darts of `M`, and let
`P`, `Bs` be sets of edge ids whose old edges (`< m + 1`) are those of `g`, resp. `R`.  Then for every dart `d`
of `M`, the edge `eid K d` lies in `BetweenEdgesHalf ζ P Bs c` iff the dart lies in `g`, `R`, or an edge of
a face of `RegionFacesC M c g R` (`between_iff`).  The ids of the old faces are those of the stage
(`faceSide_old`), new faces are never dual-adjacent to old ones (`faceSide_new`), and the dictionary between
face ids and faces of `M` is `fid_eq_of_sameCycle` / `sameCycle_of_fid`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- The parity (`true` = reverse dart) of a dart of a bead map. -/
def dartSide (K : KIso (stageN ζ m) M) (d : Fin N) : Bool := decide ((K.e d).1 % 2 = 1)

theorem xor1_mod_two (x : ℕ) : (x ^^^ 1) % 2 = 1 - x % 2 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [KState.xor1_even]; omega
  · rw [KState.xor1_odd]; omega

section Basic

variable (K : KIso (stageN ζ m) M)

theorem dartSide_edgeInv (d : Fin N) : dartSide K (M.edgeInv d) = !dartSide K d := by
  unfold dartSide
  rw [K.edgeInv, xor1_mod_two]
  have := Nat.mod_two_eq_zero_or_one (K.e d).1
  rcases this with h | h <;> simp [h]

theorem eid_edgeInv (d : Fin N) : eid K (M.edgeInv d) = eid K d := by
  unfold eid
  rw [K.edgeInv, KState.xor1_div]

theorem eid_inj {d d' : Fin N} (h : eid K d = eid K d') : d = d' ∨ d = M.edgeInv d' := by
  unfold eid at h
  have h1 : (K.e d).1 = (K.e d').1 ∨ (K.e d).1 = (K.e d').1 ^^^ 1 := by
    rcases Nat.even_or_odd' (K.e d').1 with ⟨k, hk | hk⟩
    · rw [hk, KState.xor1_even]; omega
    · rw [hk, KState.xor1_odd]; omega
  rcases h1 with h1 | h1
  · exact Or.inl (K.e.injective (Subtype.ext h1))
  · exact Or.inr (K.e.injective (Subtype.ext (by rw [K.edgeInv]; exact h1)))

theorem dartSide_eq_false_of_tail {d : Fin N} (hd : M.tail d) : dartSide K d = false := by
  have h1 := (K.tail d).mp hd
  rw [KState.presentFwd_iff (K.e d).2] at h1
  unfold dartSide
  simp [h1.1]

theorem eid_lt (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (d : Fin N) :
    eid K d < m + 1 := by
  have hE := E_length_at_cut hL hA
  have := (K.e d).2
  unfold eid
  omega

theorem faceSide_dart (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (hB : ζ ∈ quadB (m + 1)) (d : Fin N) :
    faceSideHalf ζ (eid K d) (dartSide K d) = fid K d := by
  rw [faceSide_old hL hA hB (eid_lt K hL hA d)]
  unfold fid eid dartSide
  congr 1
  rcases Nat.mod_two_eq_zero_or_one (K.e d).1 with h | h <;> simp [h] <;> omega

theorem exists_dart_of_edge {e : ℕ} (he : e < (stageN ζ m).E.length) (σ : Bool) :
    ∃ d : Fin N, eid K d = e ∧ dartSide K d = σ := by
  have hlt : 2 * e + (if σ then 1 else 0) < 2 * (stageN ζ m).E.length := by
    split_ifs <;> omega
  refine ⟨K.e.symm ⟨2 * e + (if σ then 1 else 0), hlt⟩, ?_⟩
  have hx : (K.e (K.e.symm ⟨2 * e + (if σ then 1 else 0), hlt⟩)).1 = 2 * e + (if σ then 1 else 0) :=
    congrArg Subtype.val (K.e.apply_symm_apply ⟨2 * e + (if σ then 1 else 0), hlt⟩)
  constructor
  · unfold eid
    rw [hx]; split_ifs <;> omega
  · unfold dartSide
    rw [hx]; cases σ <;> simp

end Basic


section Chain

variable (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
  (K : KIso (stageN ζ m) M) {g R : List (Fin N)} {P Bs : Set ℕ}
  (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid K d = e))
  (hBs : ∀ e, e < m + 1 → (e ∈ Bs ↔ ∃ d ∈ R, eid K d = e))

include hL hA hP hBs in
theorem eid_notin {e : Fin N} (hW : e ∉ g ++ R) (hαW : M.edgeInv e ∉ g ++ R) :
    eid K e ∉ P ∪ Bs := by
  intro h
  have hlt := eid_lt K hL hA e
  rcases h with h | h
  · obtain ⟨d, hd, hde⟩ := (hP _ hlt).mp h
    rcases eid_inj K hde with rfl | rfl
    · exact hW (List.mem_append_left _ hd)
    · exact hαW (List.mem_append_left _ hd)
  · obtain ⟨d, hd, hde⟩ := (hBs _ hlt).mp h
    rcases eid_inj K hde with rfl | rfl
    · exact hW (List.mem_append_right _ hd)
    · exact hαW (List.mem_append_right _ hd)

include hL hA hP hBs in
theorem notW_of_notin {e : Fin N} (h : eid K e ∉ P ∪ Bs) :
    e ∉ g ++ R ∧ M.edgeInv e ∉ g ++ R := by
  have hlt := eid_lt K hL hA e
  have hlt' := eid_lt K hL hA (M.edgeInv e)
  constructor
  · intro he
    rcases List.mem_append.mp he with he | he
    · exact h (Or.inl ((hP _ hlt).mpr ⟨e, he, rfl⟩))
    · exact h (Or.inr ((hBs _ hlt).mpr ⟨e, he, rfl⟩))
  · intro he
    rcases List.mem_append.mp he with he | he
    · exact h (Or.inl ((hP _ hlt).mpr ⟨_, he, eid_edgeInv K e⟩))
    · exact h (Or.inr ((hBs _ hlt).mpr ⟨_, he, eid_edgeInv K e⟩))

include hL hA hB hP hBs in
/-- Dual adjacency of ids across a dart outside `g ∪ R`. -/
theorem adj_ids {e : Fin N} {f f' : ℕ} (hW : e ∉ g ++ R) (hαW : M.edgeInv e ∉ g ++ R)
    (hf : fid K e = some f) (hf' : fid K (M.edgeInv e) = some f') :
    FaceAdjHalf ζ (P ∪ Bs) f f' ∨ FaceAdjHalf ζ (P ∪ Bs) f' f := by
  have hn := eid_notin hL hA K hP hBs hW hαW
  have h1 := faceSide_dart K hL hA hB e
  have h2 := faceSide_dart K hL hA hB (M.edgeInv e)
  rw [eid_edgeInv, dartSide_edgeInv] at h2
  rw [hf] at h1
  rw [hf'] at h2
  cases hs : dartSide K e
  · rw [hs] at h1 h2
    exact Or.inl ⟨eid K e, hn, h1, h2⟩
  · rw [hs] at h1 h2
    exact Or.inr ⟨eid K e, hn, h2, h1⟩

include hL hA hB hP hBs in
/-- From an adjacency of ids across an old edge outside `P ∪ Bs`, a dart of `M` with a face adjacency. -/
theorem ids_adj_dart {e' : ℕ} (he' : e' < (stageN ζ m).E.length) (hn : e' ∉ P ∪ Bs) {x y : ℕ}
    (hx : faceSideHalf ζ e' false = some x) (hy : faceSideHalf ζ e' true = some y) :
    ∃ d : Fin N, fid K d = some x ∧ fid K (M.edgeInv d) = some y ∧ d ∉ g ++ R ∧
      M.edgeInv d ∉ g ++ R := by
  obtain ⟨d, hd1, hd2⟩ := exists_dart_of_edge K he' false
  have h1 := faceSide_dart K hL hA hB d
  have h2 := faceSide_dart K hL hA hB (M.edgeInv d)
  rw [eid_edgeInv, dartSide_edgeInv, hd1, hd2] at h2
  rw [hd1, hd2] at h1
  have hn' : eid K d ∉ P ∪ Bs := by rw [hd1]; exact hn
  obtain ⟨hW, hαW⟩ : d ∉ g ++ R ∧ M.edgeInv d ∉ g ++ R := by
    constructor
    · intro hdW
      rcases List.mem_append.mp hdW with h | h
      · exact hn' (Or.inl ((hP _ (eid_lt K hL hA d)).mpr ⟨d, h, rfl⟩))
      · exact hn' (Or.inr ((hBs _ (eid_lt K hL hA d)).mpr ⟨d, h, rfl⟩))
    · intro hdW
      rcases List.mem_append.mp hdW with h | h
      · exact hn' (Or.inl ((hP _ (eid_lt K hL hA d)).mpr ⟨_, h, eid_edgeInv K d⟩))
      · exact hn' (Or.inr ((hBs _ (eid_lt K hL hA d)).mpr ⟨_, h, eid_edgeInv K d⟩))
  refine ⟨d, ?_, ?_, hW, hαW⟩
  · exact h1.symm.trans hx
  · exact h2.symm.trans hy

theorem fid_some_of_not_outer (K : KIso (stageN ζ m) M) {d : Fin N} (h : ¬ M.IsOuter d) :
    ∃ f, fid K d = some f := by
  cases hf : fid K d with
  | none => exact absurd ((fid_none_iff K d).mp hf) h
  | some f => exact ⟨f, rfl⟩

/-- The symmetric id adjacency used by `BetweenFacesHalf`. -/
def IdAdj (ζ : ℕ → Step) (P : Set ℕ) (x y : ℕ) : Prop :=
  FaceAdjHalf ζ P x y ∨ FaceAdjHalf ζ P y x

include hL hA hB hP hBs in
/-- Chains of faces of `M` give chains of ids. -/
theorem chain_to_ids {d₀ : Fin N} {f₀ : ℕ} (h₀ : fid K d₀ = some f₀) {q : MapFace M}
    (hr : Relation.ReflTransGen (RegionAdj M (g ++ R)) (faceOf M d₀) q) :
    ∀ d, faceOf M d = q → ∃ f, fid K d = some f ∧
      Relation.ReflTransGen (IdAdj ζ (P ∪ Bs)) f₀ f := by
  induction hr with
  | refl =>
    intro d hd
    have hsc : M.toCombinatorialMap.faceSucc.SameCycle d₀ d :=
      (faceOf_eq_iff _ _).mp hd.symm
    have hno : ¬ M.IsOuter d₀ := fun h => by
      have := (fid_none_iff K d₀).mpr h
      rw [h₀] at this; exact absurd this (by simp)
    refine ⟨f₀, ?_, Relation.ReflTransGen.refl⟩
    rw [← fid_eq_of_sameCycle K hno hsc, h₀]
  | @tail b c _ hstep ih =>
    intro d hd
    rcases hstep with ⟨e, he1, he2, hbo, hco, heW, hαW⟩ | ⟨e, he1, he2, hco, hbo, heW, hαW⟩
    · obtain ⟨fb, hfb, hch⟩ := ih e he1
      have hno : ¬ M.IsOuter (M.edgeInv e) := by
        rw [← isOuterFace_faceOf, he2]; exact hco
      obtain ⟨fc, hfc⟩ := fid_some_of_not_outer K hno
      refine ⟨fc, ?_, hch.tail (adj_ids hL hA hB K hP hBs heW hαW hfb hfc)⟩
      have hsc : M.toCombinatorialMap.faceSucc.SameCycle (M.edgeInv e) d :=
        (faceOf_eq_iff _ _).mp (he2.trans hd.symm)
      rw [← fid_eq_of_sameCycle K hno hsc, hfc]
    · obtain ⟨fb, hfb, hch⟩ := ih (M.edgeInv e) he2
      have hno : ¬ M.IsOuter e := by
        rw [← isOuterFace_faceOf, he1]; exact hco
      obtain ⟨fc, hfc⟩ := fid_some_of_not_outer K hno
      refine ⟨fc, ?_, hch.tail (adj_ids hL hA hB K hP hBs hαW (by rw [M.edgeInv_invol]; exact heW)
        hfb (by rw [M.edgeInv_invol]; exact hfc))⟩
      have hsc : M.toCombinatorialMap.faceSucc.SameCycle e d :=
        (faceOf_eq_iff _ _).mp (he1.trans hd.symm)
      rw [← fid_eq_of_sameCycle K hno hsc, hfc]

include hL hA hB hP hBs in
/-- Chains of ids from the id of a face of `M` give chains of faces of `M`. -/
theorem ids_to_chain {d₀ : Fin N} {f₀ : ℕ} (h₀ : fid K d₀ = some f₀) {f : ℕ}
    (hr : Relation.ReflTransGen (IdAdj ζ (P ∪ Bs)) f₀ f) :
    ∃ d, fid K d = some f ∧ Relation.ReflTransGen (RegionAdj M (g ++ R)) (faceOf M d₀) (faceOf M d) := by
  induction hr with
  | refl => exact ⟨d₀, h₀, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨db, hdb, hch⟩ := ih
    have hbold : b < m + 1 := by
      have := stageFace_lt hL hA (stageFace_of_faceId (by simpa [fid] using hdb))
      exact this
    have hE := E_length_at_cut hL hA
    rcases hstep with ⟨e', hn, hx, hy⟩ | ⟨e', hn, hx, hy⟩
    · have he' : e' < (stageN ζ m).E.length := by
        by_contra hge
        have := faceSide_new hL hA hB (by omega) false hx
        omega
      obtain ⟨d, hd1, hd2, hW, hαW⟩ := ids_adj_dart hL hA hB K hP hBs he' hn hx hy
      have hsc : M.toCombinatorialMap.faceSucc.SameCycle db d := sameCycle_of_fid K hdb hd1
      have hno : ¬ M.IsOuter d := fun h => by
        have := (fid_none_iff K d).mpr h; rw [hd1] at this; exact absurd this (by simp)
      have hno' : ¬ M.IsOuter (M.edgeInv d) := fun h => by
        have := (fid_none_iff K _).mpr h; rw [hd2] at this; exact absurd this (by simp)
      refine ⟨M.edgeInv d, hd2, hch.trans ?_⟩
      have h1 : faceOf M db = faceOf M d := (faceOf_eq_iff _ _).mpr hsc
      rw [h1]
      exact Relation.ReflTransGen.single (Or.inl ⟨d, rfl, rfl, (isOuterFace_faceOf _).not.mpr hno,
        (isOuterFace_faceOf _).not.mpr hno', hW, hαW⟩)
    · have he' : e' < (stageN ζ m).E.length := by
        by_contra hge
        have := faceSide_new hL hA hB (by omega) true hy
        omega
      obtain ⟨d, hd1, hd2, hW, hαW⟩ := ids_adj_dart hL hA hB K hP hBs he' hn hx hy
      have hsc : M.toCombinatorialMap.faceSucc.SameCycle db (M.edgeInv d) := sameCycle_of_fid K hdb hd2
      have hno : ¬ M.IsOuter d := fun h => by
        have := (fid_none_iff K d).mpr h; rw [hd1] at this; exact absurd this (by simp)
      have hno' : ¬ M.IsOuter (M.edgeInv d) := fun h => by
        have := (fid_none_iff K _).mpr h; rw [hd2] at this; exact absurd this (by simp)
      refine ⟨d, hd1, hch.trans ?_⟩
      have h1 : faceOf M db = faceOf M (M.edgeInv d) := (faceOf_eq_iff _ _).mpr hsc
      rw [h1]
      exact Relation.ReflTransGen.single (Or.inr ⟨d, rfl, rfl, (isOuterFace_faceOf _).not.mpr hno,
        (isOuterFace_faceOf _).not.mpr hno', hW, hαW⟩)

include hL hA hB in
/-- Ids never go from new faces to old faces. -/
theorem chain_new {P' : Set ℕ} {a f : ℕ} (ha : m + 1 ≤ a)
    (hr : Relation.ReflTransGen (IdAdj ζ P') a f) : m + 1 ≤ f := by
  have hE := E_length_at_cut hL hA
  induction hr with
  | refl => exact ha
  | @tail b c _ hstep ih =>
    have key : ∀ e' : ℕ, ∀ x y : ℕ, m + 1 ≤ x → faceSideHalf ζ e' false = some x →
        faceSideHalf ζ e' true = some y → m + 1 ≤ y := by
      intro e' x y hx h1 h2
      by_contra hy
      have he' : e' < m + 1 := by
        by_contra hge
        exact hy (faceSide_new hL hA hB (by omega) true h2)
      rw [faceSide_old hL hA hB he'] at h1
      have := stageFace_lt hL hA (stageFace_of_faceId (by simpa using h1))
      omega
    have key' : ∀ e' : ℕ, ∀ x y : ℕ, m + 1 ≤ x → faceSideHalf ζ e' true = some x →
        faceSideHalf ζ e' false = some y → m + 1 ≤ y := by
      intro e' x y hx h1 h2
      by_contra hy
      have he' : e' < m + 1 := by
        by_contra hge
        exact hy (faceSide_new hL hA hB (by omega) false h2)
      rw [faceSide_old hL hA hB he'] at h1
      have := stageFace_lt hL hA (stageFace_of_faceId (by simpa using h1))
      omega
    rcases hstep with ⟨e', -, h1, h2⟩ | ⟨e', -, h1, h2⟩
    · exact key e' b c ih h1 h2
    · exact key' e' b c ih h2 h1

theorem seed_id (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    (K : KIso (stageN ζ m) M) (c : Bool) {d₀ : Fin N} (ht : M.tail d₀) :
    faceSideHalf ζ (eid K d₀) (!c) = fid K (seedDart M c d₀) := by
  have hs := dartSide_eq_false_of_tail K ht
  cases c
  · simp only [seedDart, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have := faceSide_dart K hL hA hB (M.edgeInv d₀)
    rw [eid_edgeInv, dartSide_edgeInv, hs] at this
    exact this
  · simp only [seedDart, ↓reduceIte, Bool.not_true]
    have := faceSide_dart K hL hA hB d₀
    rw [hs] at this
    exact this

include hL hA hB hP hBs in
/-- The faces of `BetweenFacesHalf` on the old part are the faces of `RegionFacesC`. -/
theorem mem_between_iff (hm : ∀ d, ¬ M.missing d) (hgt : ∀ d ∈ g, M.tail d) (hRt : ∀ d ∈ R, M.tail d)
    (c : Bool) {d : Fin N} {f : ℕ} (hf : fid K d = some f) :
    f ∈ BetweenFacesHalf ζ P Bs c ↔ faceOf M d ∈ RegionFacesC M c g R := by
  have hE := E_length_at_cut hL hA
  have hfold : f < m + 1 :=
    stageFace_lt hL hA (stageFace_of_faceId (by simpa [fid] using hf))
  constructor
  · rintro ⟨e, heP, heB, f₀, hf₀, hch⟩
    by_cases hel : e < m + 1
    · obtain ⟨d₀, hd₀, hed⟩ := (hP e hel).mp heP
      have hd₀R : d₀ ∉ R := fun h => heB ((hBs e hel).mpr ⟨d₀, h, hed⟩)
      rw [← hed, seed_id hL hA hB K c (hgt d₀ hd₀)] at hf₀
      have hno : ¬ M.IsOuter (seedDart M c d₀) := fun h => by
        have := (fid_none_iff K _).mpr h; rw [hf₀] at this; exact absurd this (by simp)
      obtain ⟨d', hd', hch'⟩ := ids_to_chain hL hA hB K hP hBs hf₀ hch
      have hsc : M.toCombinatorialMap.faceSucc.SameCycle d' d := sameCycle_of_fid K hd' hf
      have h1 : faceOf M d' = faceOf M d := (faceOf_eq_iff _ _).mpr hsc
      exact ⟨d₀, hd₀, hd₀R, (isOuterFace_faceOf _).not.mpr hno, h1 ▸ hch'⟩
    · exfalso
      have := faceSide_new hL hA hB (by omega) (!c) hf₀
      have := chain_new hL hA hB (P' := P ∪ Bs) this hch
      omega
  · rintro ⟨d₀, hd₀, hd₀R, hno, hch⟩
    have hno' : ¬ M.IsOuter (seedDart M c d₀) := (isOuterFace_faceOf _).not.mp hno
    obtain ⟨f₀, hf₀⟩ := fid_some_of_not_outer K hno'
    obtain ⟨f', hf', hch'⟩ := chain_to_ids hL hA hB K hP hBs hf₀ hch d rfl
    have : f' = f := by rw [hf] at hf'; exact (Option.some.inj hf').symm
    subst this
    have hel := eid_lt K hL hA d₀
    refine ⟨eid K d₀, (hP _ hel).mpr ⟨d₀, hd₀, rfl⟩, ?_, f₀, ?_, hch'⟩
    · intro hB'
      obtain ⟨d, hd, hde⟩ := (hBs _ hel).mp hB'
      rcases eid_inj K hde with rfl | rfl
      · exact hd₀R hd
      · have h1 := hRt _ hd
        have h2 := hgt _ hd₀
        have := (FaceShape.tail_edgeInv hm d₀).mp h1
        exact this h2
    · rw [seed_id hL hA hB K c (hgt d₀ hd₀), hf₀]

include hL hA hB hP hBs in
/-- **The frozen `BetweenEdgesHalf` on a bead.** -/
theorem between_iff (hm : ∀ d, ¬ M.missing d) (hgt : ∀ d ∈ g, M.tail d) (hRt : ∀ d ∈ R, M.tail d)
    (c : Bool) (d : Fin N) :
    eid K d ∈ BetweenEdgesHalf ζ P Bs c ↔ d ∈ g ∨ M.edgeInv d ∈ g ∨ d ∈ R ∨ M.edgeInv d ∈ R ∨
      ∃ q ∈ RegionFacesC M c g R, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d') := by
  have hel := eid_lt K hL hA d
  have hSD : (∃ q ∈ RegionFacesC M c g R, ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d')) ↔
      (faceOf M d ∈ RegionFacesC M c g R ∨ faceOf M (M.edgeInv d) ∈ RegionFacesC M c g R) := by
    constructor
    · rintro ⟨q, hq, d₁, rfl, rfl | rfl⟩
      · exact Or.inl hq
      · right; rw [M.edgeInv_invol]; exact hq
    · rintro (h | h)
      · exact ⟨_, h, d, rfl, Or.inl rfl⟩
      · exact ⟨_, h, M.edgeInv d, rfl, Or.inr (M.edgeInv_invol d).symm⟩
  rw [hSD]
  unfold BetweenEdgesHalf
  simp only [Set.mem_setOf_eq]
  have hPe : eid K d ∈ P ↔ d ∈ g ∨ M.edgeInv d ∈ g := by
    rw [hP _ hel]
    constructor
    · rintro ⟨d', hd', hde⟩
      rcases eid_inj K hde with rfl | rfl
      · exact Or.inl hd'
      · exact Or.inr hd'
    · rintro (h | h)
      · exact ⟨d, h, rfl⟩
      · exact ⟨_, h, eid_edgeInv K d⟩
  have hBe : eid K d ∈ Bs ↔ d ∈ R ∨ M.edgeInv d ∈ R := by
    rw [hBs _ hel]
    constructor
    · rintro ⟨d', hd', hde⟩
      rcases eid_inj K hde with rfl | rfl
      · exact Or.inl hd'
      · exact Or.inr hd'
    · rintro (h | h)
      · exact ⟨d, h, rfl⟩
      · exact ⟨_, h, eid_edgeInv K d⟩
  rw [hPe, hBe]
  have hfaces : (∃ f ∈ BetweenFacesHalf ζ P Bs c,
      faceSideHalf ζ (eid K d) false = some f ∨ faceSideHalf ζ (eid K d) true = some f) ↔
      (faceOf M d ∈ RegionFacesC M c g R ∨ faceOf M (M.edgeInv d) ∈ RegionFacesC M c g R) := by
    have h1 := faceSide_dart K hL hA hB d
    have h2 := faceSide_dart K hL hA hB (M.edgeInv d)
    rw [eid_edgeInv, dartSide_edgeInv] at h2
    have hboth : ∀ f, (faceSideHalf ζ (eid K d) false = some f ∨ faceSideHalf ζ (eid K d) true = some f) ↔
        (fid K d = some f ∨ fid K (M.edgeInv d) = some f) := by
      intro f
      cases hs : dartSide K d
      · rw [hs] at h1 h2; rw [h1]; simp only [Bool.not_false] at h2; rw [h2]
      · rw [hs] at h1 h2; rw [h1]; simp only [Bool.not_true] at h2; rw [h2]; tauto
    constructor
    · rintro ⟨f, hf, hs⟩
      rcases (hboth f).mp hs with h | h
      · exact Or.inl ((mem_between_iff hL hA hB K hP hBs hm hgt hRt c h).mp hf)
      · exact Or.inr ((mem_between_iff hL hA hB K hP hBs hm hgt hRt c h).mp hf)
    · rintro (h | h)
      · have hno : ¬ M.IsOuter d := (isOuterFace_faceOf _).not.mp (regionFacesC_not_outer h)
        obtain ⟨f, hf⟩ := fid_some_of_not_outer K hno
        exact ⟨f, (mem_between_iff hL hA hB K hP hBs hm hgt hRt c hf).mpr h,
          (hboth f).mpr (Or.inl hf)⟩
      · have hno : ¬ M.IsOuter (M.edgeInv d) :=
          (isOuterFace_faceOf _).not.mp (regionFacesC_not_outer h)
        obtain ⟨f, hf⟩ := fid_some_of_not_outer K hno
        exact ⟨f, (mem_between_iff hL hA hB K hP hBs hm hgt hRt c hf).mpr h,
          (hboth f).mpr (Or.inr hf)⟩
  rw [hfaces]
  simp only [or_assoc]

end Chain

end BipolarBusemann.Internal.Quadrant

end
