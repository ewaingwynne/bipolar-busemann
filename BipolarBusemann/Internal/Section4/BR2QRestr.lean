module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Frozen.Busemann.BusemannExists

/-!
# Restricting a quiver to an out-closed set of arrows (packet BR2+)

`RestrQ V P` is the quiver on the vertex type `V` keeping only the arrows satisfying `P` (a type synonym of
`V`, so no second quiver instance on `V` is created).  If `S ⊆ V` is *out-closed* (every arrow leaving `S`
satisfies `P` and ends in `S`), then directed paths starting in `S` are the same in `V` and in `RestrQ V P`.
Hence `XDPKind.dist`, `XDPKind.fin?`, `Admissible`, `IsBusemann` and `BusemannExists` agree, for families
starting in `S`.  This is the containment principle of BG25 Lemma 5.2 in a generic form.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver

/-- The quiver `V` restricted to the arrows satisfying `P` (type synonym of `V`). -/
def RestrQ (V : Type*) [Quiver V] (_P : ∀ {a b : V}, (a ⟶ b) → Prop) : Type _ := V

instance instQuiverRestrQ (V : Type*) [Quiver V] (P : ∀ {a b : V}, (a ⟶ b) → Prop) :
    Quiver (RestrQ V P) :=
  ⟨fun a b => {e : (show V from a) ⟶ (show V from b) // P e}⟩

/-- `S` is out-closed for `P`: arrows leaving `S` satisfy `P` and end in `S`. -/
def OutClosedRestr {V : Type*} [Quiver V] (P : ∀ {a b : V}, (a ⟶ b) → Prop) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ (b : V) (e : a ⟶ b), P e ∧ b ∈ S

namespace RestrQ

/-- The point of `RestrQ V P` over a point of `V`. -/
def mk {V : Type*} [Quiver V] (P : ∀ {a b : V}, (a ⟶ b) → Prop) (a : V) : RestrQ V P := a

variable {V : Type*} [Quiver V] {P : ∀ {a b : V}, (a ⟶ b) → Prop} {S : Set V}

/-- Forget the restriction on a path. -/
def forget : ∀ {a b : RestrQ V P}, Path a b → Path (show V from a) (show V from b)
  | _, _, .nil => .nil
  | _, _, .cons p e => .cons (forget p) e.1

theorem length_forget {a b : RestrQ V P} (p : Path a b) : (forget p).length = p.length := by
  induction p with
  | nil => simp [forget]; rfl
  | cons p x ih => simp [forget, Quiver.Path.length, ih]

/-- A path in `V` from a point of `S` is a path of `RestrQ V P`. -/
theorem lift_path (hS : OutClosedRestr P S) {a : V} (ha : a ∈ S) {b : V} (q : Path a b) :
    ∃ p : Path (mk P a) (mk P b), p.length = q.length ∧ b ∈ S := by
  induction q with
  | nil => exact ⟨.nil, rfl, ha⟩
  | @cons c d q x ih =>
    obtain ⟨p, hp, hc⟩ := ih
    obtain ⟨hP, hd⟩ := hS c hc d x
    exact ⟨p.cons (Subtype.mk x hP : (mk P c) ⟶ (mk P d)), by simp [Quiver.Path.length, hp], hd⟩

theorem exists_path_iff (hS : OutClosedRestr P S) {a : V} (ha : a ∈ S) (b : V) (n : ℕ) :
    (∃ p : Path a b, p.length = n) ↔ ∃ p : Path (mk P a) (mk P b), p.length = n :=
  ⟨fun ⟨q, hq⟩ => let ⟨p, hp, _⟩ := lift_path hS ha q; ⟨p, hp.trans hq⟩,
   fun ⟨p, hp⟩ => ⟨forget p, (length_forget p).trans hp⟩⟩

theorem nonempty_path_iff (hS : OutClosedRestr P S) {a : V} (ha : a ∈ S) (b : V) :
    Nonempty (Path a b) ↔ Nonempty (Path (mk P a) (mk P b)) :=
  ⟨fun ⟨q⟩ => let ⟨p, _, _⟩ := lift_path hS ha q; ⟨p⟩, fun ⟨p⟩ => ⟨forget p⟩⟩

/-- Distances from a point of `S` agree. -/
theorem dist_eq (hS : OutClosedRestr P S) (X : XDPKind) {a : V} (ha : a ∈ S) (b : V) :
    XDPKind.dist (V := V) X a b = XDPKind.dist (V := RestrQ V P) X a b := by
  cases X with
  | ldp =>
    simp only [XDPKind.dist, DirectedDistances.ldp]
    apply le_antisymm
    · refine iSup_le fun q => ?_
      obtain ⟨p, hp⟩ := (exists_path_iff hS ha b q.length).1 ⟨q, rfl⟩
      exact le_iSup_of_le p (by exact_mod_cast hp.symm.le)
    · refine iSup_le fun p => ?_
      exact le_iSup_of_le (forget p) (by exact_mod_cast (length_forget p).symm.le)
  | sdp =>
    simp only [XDPKind.dist, DirectedDistances.sdp]
    congr 1
    apply le_antisymm
    · refine le_iInf fun p => ?_
      exact iInf_le_of_le (forget p) (by exact_mod_cast (length_forget p).le)
    · refine le_iInf fun q => ?_
      obtain ⟨p, hp⟩ := (exists_path_iff hS ha b q.length).1 ⟨q, rfl⟩
      exact iInf_le_of_le p (by exact_mod_cast hp.le)

theorem fin_eq (hS : OutClosedRestr P S) (X : XDPKind) {a : V} (ha : a ∈ S) (b : V) :
    XDPKind.fin? (V := V) X a b = XDPKind.fin? (V := RestrQ V P) X a b := by
  unfold XDPKind.fin?
  rw [dist_eq hS X ha]

theorem admissible_iff (hS : OutClosedRestr P S) {K : Set ℤ} {u : ℤ → V} (hu : ∀ k ∈ K, u k ∈ S)
    {w : ℕ+ → V} :
    Admissible (V := V) K u w ↔
      Admissible (V := RestrQ V P) K (fun k => (mk P (u k))) (fun j => (mk P (w j))) :=
  and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk =>
    Filter.eventually_congr (Filter.Eventually.of_forall fun _ => nonempty_path_iff hS (hu k hk) _))

theorem isBusemann_iff (hS : OutClosedRestr P S) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → V) (hu : ∀ k ∈ K, u k ∈ S) (U : K → ℤ) :
    IsBusemann (V := V) X K h0 u U ↔
      IsBusemann (V := RestrQ V P) X K h0 (fun k => (mk P (u k))) U := by
  unfold IsBusemann
  refine and_congr Iff.rfl ?_
  constructor
  · intro h w' hw k k'
    have hw'' : Admissible (V := V) K u (fun j => (w' j : V)) := (admissible_iff hS hu).2 hw
    refine (h _ hw'' k k').mono fun j ⟨m, n, h1, h2, h3⟩ => ⟨m, n, ?_, ?_, h3⟩
    · exact (fin_eq hS X (hu k' k'.2) _).symm.trans h1
    · exact (fin_eq hS X (hu k k.2) _).symm.trans h2
  · intro h w hw k k'
    have hw'' := (admissible_iff hS hu).1 hw
    refine (h _ hw'' k k').mono fun j ⟨m, n, h1, h2, h3⟩ => ⟨m, n, ?_, ?_, h3⟩
    · exact (fin_eq hS X (hu k' k'.2) _).trans h1
    · exact (fin_eq hS X (hu k k.2) _).trans h2

theorem busemannExists_iff (hS : OutClosedRestr P S) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → V) (hu : ∀ k ∈ K, u k ∈ S) :
    BusemannExists (V := V) X K h0 u ↔
      BusemannExists (V := RestrQ V P) X K h0 (fun k => (mk P (u k))) := by
  unfold BusemannExists
  simp only [isBusemann_iff hS X K h0 u hu]
  refine and_congr ⟨fun ⟨w, hw⟩ => ⟨_, (admissible_iff hS hu).1 hw⟩,
    fun ⟨w, hw⟩ => ⟨w, (admissible_iff hS hu).2 hw⟩⟩ Iff.rfl

end RestrQ

end BipolarBusemann.Internal.Section4

end

end
