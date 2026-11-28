module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Frozen.Busemann.BusemannExists

/-!
# Quiver embeddings and invariance of distances and Busemann functions (packet QI)

`QEmb V W` is a fully faithful, injective quiver embedding `V → W` whose image contains every
vertex of `W` incident to an arrow.  Paths from `f a` only visit incident vertices, so
`XDPKind.dist`, `XDPKind.fin?`, `IsBusemann`, `Admissible` and `BusemannExists` are invariant.

All statements are generic in `{V W : Type*} [Quiver V] [Quiver W]`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open Quiver

/-- A fully faithful injective quiver embedding whose image contains every non-isolated vertex. -/
structure QEmb (V W : Type*) [Quiver V] [Quiver W] where
  f : V → W
  inj : Function.Injective f
  hom : ∀ a b : V, (a ⟶ b) ≃ (f a ⟶ f b)
  surj_inc : ∀ w : W, (∃ x, Nonempty (w ⟶ x) ∨ Nonempty (x ⟶ w)) → w ∈ Set.range f

namespace QEmb

variable {V W U : Type*} [Quiver V] [Quiver W] [Quiver U]

/-- The identity embedding. -/
def refl (V : Type*) [Quiver V] : QEmb V V where
  f := id
  inj := Function.injective_id
  hom _ _ := Equiv.refl _
  surj_inc w _ := ⟨w, rfl⟩

/-- Composition of embeddings. -/
def comp (e : QEmb V W) (e' : QEmb W U) : QEmb V U where
  f := e'.f ∘ e.f
  inj := e'.inj.comp e.inj
  hom a b := (e.hom a b).trans (e'.hom (e.f a) (e.f b))
  surj_inc w hw := by
    obtain ⟨y, hy⟩ := e'.surj_inc w hw
    have hy' : y ∈ Set.range e.f := by
      apply e.surj_inc
      obtain ⟨x, hx⟩ := hw
      subst hy
      rcases hx with ⟨h0⟩ | ⟨h0⟩ <;> obtain ⟨h⟩ := h0
      · obtain ⟨z, hz⟩ := e'.surj_inc x ⟨e'.f y, Or.inr ⟨h⟩⟩
        subst hz
        exact ⟨z, Or.inl ⟨(e'.hom y z).symm h⟩⟩
      · obtain ⟨z, hz⟩ := e'.surj_inc x ⟨e'.f y, Or.inl ⟨h⟩⟩
        subst hz
        exact ⟨z, Or.inr ⟨(e'.hom z y).symm h⟩⟩
    obtain ⟨z, hz⟩ := hy'
    exact ⟨z, by simp [hz, hy]⟩

/-- The image of a path is a path of the same length. -/
def mapPath (e : QEmb V W) {a b : V} : Path a b → Path (e.f a) (e.f b)
  | .nil => .nil
  | .cons p x => .cons (e.mapPath p) (e.hom _ _ x)

theorem length_mapPath (e : QEmb V W) {a b : V} (p : Path a b) :
    (e.mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p x ih => simp [mapPath, Quiver.Path.length, ih]

/-- Every path from `f a` is the image of a path from `a` of the same length. -/
theorem lift_path (e : QEmb V W) (a : V) {w : W} (q : Path (e.f a) w) :
    ∃ (b : V) (_ : e.f b = w) (p : Path a b), p.length = q.length := by
  induction q with
  | nil => exact ⟨a, rfl, .nil, rfl⟩
  | @cons c d q x ih =>
    obtain ⟨b, hb, p, hp⟩ := ih
    subst hb
    obtain ⟨b', hb'⟩ := e.surj_inc d ⟨e.f b, Or.inr ⟨x⟩⟩
    subst hb'
    exact ⟨b', rfl, p.cons ((e.hom b b').symm x), by simp [Quiver.Path.length, hp]⟩

theorem exists_path_eq (e : QEmb V W) (a b : V) (n : ℕ) :
    (∃ p : Path (e.f a) (e.f b), p.length = n) ↔ ∃ p : Path a b, p.length = n := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨b', hb', p, hp⟩ := e.lift_path a q
    obtain rfl := e.inj hb'
    exact ⟨p, by rw [hp, hq]⟩
  · rintro ⟨p, hp⟩
    exact ⟨e.mapPath p, by rw [e.length_mapPath, hp]⟩

theorem nonempty_path_iff (e : QEmb V W) (a b : V) :
    Nonempty (Path (e.f a) (e.f b)) ↔ Nonempty (Path a b) :=
  ⟨fun ⟨q⟩ => by
    obtain ⟨p, _⟩ := (e.exists_path_eq a b q.length).1 ⟨q, rfl⟩
    exact ⟨p⟩, fun ⟨p⟩ => ⟨e.mapPath p⟩⟩

/-- `ldp` and `sdp` are invariant: both are determined by the set of path lengths. -/
theorem dist (e : QEmb V W) (X : XDPKind) (a b : V) :
    XDPKind.dist (V := W) X (e.f a) (e.f b) = XDPKind.dist (V := V) X a b := by
  cases X with
  | ldp =>
    simp only [XDPKind.dist, DirectedDistances.ldp]
    apply le_antisymm
    · refine iSup_le fun q => ?_
      obtain ⟨p, hp⟩ := (e.exists_path_eq a b q.length).1 ⟨q, rfl⟩
      exact le_iSup_of_le p (by rw [hp])
    · refine iSup_le fun p => ?_
      exact le_iSup_of_le (e.mapPath p) (by rw [e.length_mapPath])
  | sdp =>
    simp only [XDPKind.dist, DirectedDistances.sdp]
    congr 1
    apply le_antisymm
    · refine le_iInf fun p => ?_
      exact iInf_le_of_le (e.mapPath p) (by rw [e.length_mapPath])
    · refine le_iInf fun q => ?_
      obtain ⟨p, hp⟩ := (e.exists_path_eq a b q.length).1 ⟨q, rfl⟩
      exact iInf_le_of_le p (by rw [hp])

theorem fin_opt (e : QEmb V W) (X : XDPKind) (a b : V) :
    XDPKind.fin? (V := W) X (e.f a) (e.f b) = XDPKind.fin? (V := V) X a b := by
  unfold XDPKind.fin?
  rw [e.dist]

/-- Admissible sequences push forward. -/
theorem admissible_map (e : QEmb V W) {K : Set ℤ} {u : ℤ → V} {w : ℕ+ → V}
    (h : Admissible (V := V) K u w) :
    Admissible (V := W) K (fun k => e.f (u k)) (fun j => e.f (w j)) :=
  ⟨e.inj.comp h.1, fun k hk => (h.2 k hk).mono fun _ hj => (e.nonempty_path_iff _ _).2 hj⟩

/-- An admissible sequence in `W` of `f ∘ u` (with `0 ∈ K`) is, after a shift, the image of an
admissible sequence in `V`. -/
theorem admissible_lift (e : QEmb V W) {K : Set ℤ} (h0 : (0 : ℤ) ∈ K) {u : ℤ → V}
    {w' : ℕ+ → W} (h : Admissible (V := W) K (fun k => e.f (u k)) w') :
    ∃ (w : ℕ+ → V) (N : ℕ+), Admissible (V := V) K u w ∧ ∀ j, w' (j + N) = e.f (w j) := by
  classical
  have : Nonempty V := ⟨u 0⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h.2 0 h0)
  have hr : ∀ j : ℕ+, M ≤ j → w' j ∈ Set.range e.f := fun j hj => by
    obtain ⟨q⟩ := hM j hj
    obtain ⟨b', hb', _⟩ := e.lift_path (u 0) q
    exact ⟨b', hb'⟩
  have hN : ∀ j : ℕ+, M ≤ j + M := fun j => by
    rw [← PNat.coe_le_coe]; simp
  let w : ℕ+ → V := fun j => Function.invFun e.f (w' (j + M))
  have hw : ∀ j, w' (j + M) = e.f (w j) := fun j =>
    (Function.invFun_eq (hr _ (hN j))).symm
  refine ⟨w, M, ⟨?_, ?_⟩, hw⟩
  · intro i j hij
    have : w' (i + M) = w' (j + M) := by rw [hw, hw, hij]
    have h2 := congrArg (fun x : ℕ+ => (x : ℕ)) (h.1 this)
    apply PNat.eq
    simpa using h2
  · intro k hk
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.1 (h.2 k hk)
    refine Filter.eventually_atTop.2 ⟨M', fun j hj => ?_⟩
    have := hM' (j + M) (le_trans hj (by rw [← PNat.coe_le_coe]; simp))
    rw [hw] at this
    exact (e.nonempty_path_iff _ _).1 this

theorem isBusemann_iff (e : QEmb V W) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → V) (U : K → ℤ) :
    IsBusemann (V := W) X K h0 (fun k => e.f (u k)) U ↔ IsBusemann (V := V) X K h0 u U := by
  constructor
  · rintro ⟨hU0, h⟩
    refine ⟨hU0, fun w hw k k' => ?_⟩
    simpa only [e.fin_opt] using h _ (e.admissible_map hw) k k'
  · rintro ⟨hU0, h⟩
    refine ⟨hU0, fun w' hw' k k' => ?_⟩
    obtain ⟨w, N, hw, hwN⟩ := e.admissible_lift h0 hw'
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h w hw k k')
    refine Filter.eventually_atTop.2 ⟨M + N, fun j hj => ?_⟩
    have hMN : (M : ℕ) + N ≤ j := hj
    have hMp := M.pos
    obtain ⟨j', hjc⟩ : ∃ j' : ℕ+, (j' : ℕ) = (j : ℕ) - N := ⟨⟨_, by omega⟩, rfl⟩
    have hj' : j' + N = j := by
      apply PNat.eq; rw [PNat.add_coe, hjc]; omega
    have hMj : M ≤ j' := by
      rw [← PNat.coe_le_coe, hjc]; omega
    have := hM j' hMj
    rw [← hj', hwN]
    simpa only [e.fin_opt] using this

theorem busemannExists_iff (e : QEmb V W) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → V) :
    BusemannExists (V := W) X K h0 (fun k => e.f (u k)) ↔ BusemannExists (V := V) X K h0 u := by
  unfold BusemannExists
  simp only [e.isBusemann_iff]
  refine and_congr ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ⟨_, e.admissible_map h⟩⟩ Iff.rfl
  obtain ⟨w, _, hw, _⟩ := e.admissible_lift h0 h
  exact ⟨w, hw⟩

theorem exists_admissible_iff (e : QEmb V W) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) :
    (∃ w' : ℕ+ → W, Admissible (V := W) K (fun k => e.f (u k)) w') ↔
      ∃ w : ℕ+ → V, Admissible (V := V) K u w :=
  ⟨fun ⟨_, h⟩ => let ⟨w, _, hw, _⟩ := e.admissible_lift h0 h; ⟨w, hw⟩,
   fun ⟨_, h⟩ => ⟨_, e.admissible_map h⟩⟩

end QEmb

end BipolarBusemann.Internal.Section4

end

end
