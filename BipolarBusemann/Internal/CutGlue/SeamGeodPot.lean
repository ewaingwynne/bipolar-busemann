/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.GeodesicBasic

/-!
# Potentials for the glue geodesic (packet CG8, part 1): the abstract comparison

Quiver-level core of Lemma 2.19 (glue geodesic).  Three quivers `VA`, `VB`, `VG` with maps
`f : VA → VG`, `g : VB → VG` such that every edge of `VG` comes from `VA` or from `VB`, the images
of `f` and `g` cover `VG` and overlap exactly on the seam vertices `pA i = pB i` (`i ≤ h`).
Suppose that, for the extremal problem `X` (longest or shortest path), the seam vertices of `A` and
of `B` are at distance `i` from the source and `h - i` from the sink.  Then the extremal paths of
`A` (from the source, to the sink) are mapped by `f` to extremal paths of `VG`
(`AbsGlue.ext_from_source`, `AbsGlue.ext_to_sink`), and every extremal path of `VG` through an
`A`-edge gives a source-sink path of `A` through this edge of length `h` (`AbsGlue.through_edge`).

The proof uses potentials: `φ` is the extremal length from the source, glued from `A` and `B`
(well defined because `φ (pA i) = i = φ (pB i)`), and a potential argument compares all paths of
`VG` with the paths of `A`.  (Replaces the segment decomposition of DLQG1
`PlanarPathGlueGeodesic.glue_path_length_bound`.)
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann

namespace CutGlue

open Quiver

/-- `m` is at most as good as `n` for the extremal problem `X`
(`≤` for longest, `≥` for shortest). -/
def XLe (X : XDPKind) (m n : ℕ) : Prop :=
  match X with
  | .ldp => m ≤ n
  | .sdp => n ≤ m

theorem xle_trans {X : XDPKind} {a b c : ℕ} (h1 : XLe X a b) (h2 : XLe X b c) : XLe X a c := by
  cases X <;> simp only [XLe] at * <;> omega

theorem xle_antisymm {X : XDPKind} {a b : ℕ} (h1 : XLe X a b) (h2 : XLe X b a) : a = b := by
  cases X <;> simp only [XLe] at * <;> omega

theorem xle_refl (X : XDPKind) (a : ℕ) : XLe X a a := by
  cases X <;> simp [XLe]

theorem xle_add_right {X : XDPKind} {a b : ℕ} (k : ℕ) (h : XLe X a b) : XLe X (a + k) (b + k) := by
  cases X <;> simp only [XLe] at * <;> omega

theorem xle_zero_add {X : XDPKind} {a b : ℕ} (h : XLe X a b) : XLe X (0 + a) b := by
  rwa [Nat.zero_add]

theorem extremal_iff (X : XDPKind) {V : Type*} [Quiver V] {a b : V} (p : Path a b) :
    ExtremalPath X p ↔ ∀ q : Path a b, XLe X q.length p.length := by
  cases X <;> exact Iff.rfl

theorem extremal_length_eq {X : XDPKind} {V : Type*} [Quiver V] {a b : V} {p q : Path a b}
    (hp : ExtremalPath X p) (hq : ExtremalPath X q) : p.length = q.length :=
  xle_antisymm ((extremal_iff X q).mp hq p) ((extremal_iff X p).mp hp q)

/-- A potential increasing (in the sense of `XLe`) along every edge bounds path lengths. -/
theorem pot_fwd {X : XDPKind} {V : Type*} [Quiver V] (φ : V → ℕ)
    (hφ : ∀ u v : V, (u ⟶ v) → XLe X (φ u + 1) (φ v)) :
    ∀ {a b : V} (p : Path a b), XLe X (φ a + p.length) (φ b)
  | a, _, Path.nil => by simpa using xle_refl X (φ a)
  | a, _, Path.cons p e => by
    have h1 := xle_add_right (X := X) 1 (pot_fwd φ hφ p)
    have h2 := hφ _ _ e
    rw [Path.length_cons, ← Nat.add_assoc]
    exact xle_trans h1 h2

/-- The dual potential argument (potential decreasing along edges). -/
theorem pot_bwd {X : XDPKind} {V : Type*} [Quiver V] (ψ : V → ℕ)
    (hψ : ∀ u v : V, (u ⟶ v) → XLe X (ψ v + 1) (ψ u)) :
    ∀ {a b : V} (p : Path a b), XLe X (ψ b + p.length) (ψ a)
  | _, b, Path.nil => by simpa using xle_refl X (ψ b)
  | _, _, Path.cons p e => by
    have h1 := xle_add_right (X := X) p.length (hψ _ _ e)
    have h2 := pot_bwd ψ hψ p
    rw [Path.length_cons, Nat.add_comm p.length 1, ← Nat.add_assoc]
    exact xle_trans h1 h2

theorem lift_path {V W : Type*} [Quiver V] [Quiver W] (f : V → W)
    (hf : ∀ x y : V, Nonempty (x ⟶ y) → Nonempty (f x ⟶ f y)) :
    ∀ {a b : V} (p : Path a b), ∃ q : Path (f a) (f b), q.length = p.length
  | _, _, Path.nil => ⟨Path.nil, rfl⟩
  | _, _, Path.cons p e => by
    obtain ⟨q, hq⟩ := lift_path f hf p
    obtain ⟨e'⟩ := hf _ _ ⟨e⟩
    exact ⟨q.cons e', by simp [hq]⟩

/-- The abstract data of a glue of two quivers along a seam of length `h`. -/
structure AbsGlue (X : XDPKind) (VA VB VG : Type*) [Quiver VA] [Quiver VB] [Quiver VG] where
  f : VA → VG
  g : VB → VG
  f_inj : Function.Injective f
  g_inj : Function.Injective g
  f_edge : ∀ x y : VA, Nonempty (x ⟶ y) → Nonempty (f x ⟶ f y)
  g_edge : ∀ x y : VB, Nonempty (x ⟶ y) → Nonempty (g x ⟶ g y)
  step : ∀ u v : VG, Nonempty (u ⟶ v) →
    (∃ x y : VA, Nonempty (x ⟶ y) ∧ f x = u ∧ f y = v) ∨
    (∃ x y : VB, Nonempty (x ⟶ y) ∧ g x = u ∧ g y = v)
  cover : ∀ w : VG, (∃ x, f x = w) ∨ ∃ y, g y = w
  h : ℕ
  pA : ℕ → VA
  pB : ℕ → VB
  cross : ∀ (x : VA) (y : VB), f x = g y → ∃ i ≤ h, x = pA i ∧ y = pB i
  seam : ∀ i ≤ h, f (pA i) = g (pB i)
  reachA_s : ∀ x, ∃ p : Path (pA 0) x, ExtremalPath X p
  reachA_t : ∀ x, ∃ p : Path x (pA h), ExtremalPath X p
  seamA_s : ∀ i ≤ h, ∃ p : Path (pA 0) (pA i), ExtremalPath X p ∧ p.length = i
  seamA_t : ∀ i ≤ h, ∃ p : Path (pA i) (pA h), ExtremalPath X p ∧ p.length = h - i
  reachB_s : ∀ x, ∃ p : Path (pB 0) x, ExtremalPath X p
  reachB_t : ∀ x, ∃ p : Path x (pB h), ExtremalPath X p
  seamB_s : ∀ i ≤ h, ∃ p : Path (pB 0) (pB i), ExtremalPath X p ∧ p.length = i
  seamB_t : ∀ i ≤ h, ∃ p : Path (pB i) (pB h), ExtremalPath X p ∧ p.length = h - i

namespace AbsGlue

variable {X : XDPKind} {VA VB VG : Type*} [Quiver VA] [Quiver VB] [Quiver VG]
  (G : AbsGlue X VA VB VG)

/-- The extremal length from the source, in `A`. -/
def phiA (x : VA) : ℕ := (G.reachA_s x).choose.length
/-- The extremal length from the source, in `B`. -/
def phiB (x : VB) : ℕ := (G.reachB_s x).choose.length
/-- The extremal length to the sink, in `A`. -/
def psiA (x : VA) : ℕ := (G.reachA_t x).choose.length
/-- The extremal length to the sink, in `B`. -/
def psiB (x : VB) : ℕ := (G.reachB_t x).choose.length

theorem phiA_spec (x : VA) :
    ∃ p : Path (G.pA 0) x, ExtremalPath X p ∧ p.length = G.phiA x :=
  ⟨_, (G.reachA_s x).choose_spec, rfl⟩

theorem psiA_spec (x : VA) :
    ∃ p : Path x (G.pA G.h), ExtremalPath X p ∧ p.length = G.psiA x :=
  ⟨_, (G.reachA_t x).choose_spec, rfl⟩

theorem phiB_spec (x : VB) :
    ∃ p : Path (G.pB 0) x, ExtremalPath X p ∧ p.length = G.phiB x :=
  ⟨_, (G.reachB_s x).choose_spec, rfl⟩

theorem psiB_spec (x : VB) :
    ∃ p : Path x (G.pB G.h), ExtremalPath X p ∧ p.length = G.psiB x :=
  ⟨_, (G.reachB_t x).choose_spec, rfl⟩

theorem phiA_edge (x y : VA) (e : x ⟶ y) : XLe X (G.phiA x + 1) (G.phiA y) := by
  obtain ⟨p, hp, hl⟩ := G.phiA_spec x
  obtain ⟨q, hq, hql⟩ := G.phiA_spec y
  have := (extremal_iff X q).mp hq (p.cons e)
  rwa [Path.length_cons, hl, hql] at this

theorem phiB_edge (x y : VB) (e : x ⟶ y) : XLe X (G.phiB x + 1) (G.phiB y) := by
  obtain ⟨p, hp, hl⟩ := G.phiB_spec x
  obtain ⟨q, hq, hql⟩ := G.phiB_spec y
  have := (extremal_iff X q).mp hq (p.cons e)
  rwa [Path.length_cons, hl, hql] at this

theorem psiA_edge (x y : VA) (e : x ⟶ y) : XLe X (G.psiA y + 1) (G.psiA x) := by
  obtain ⟨p, hp, hl⟩ := G.psiA_spec y
  obtain ⟨q, hq, hql⟩ := G.psiA_spec x
  have := (extremal_iff X q).mp hq (e.toPath.comp p)
  rwa [Path.length_comp, Path.length_toPath, hl, hql, Nat.add_comm] at this

theorem psiB_edge (x y : VB) (e : x ⟶ y) : XLe X (G.psiB y + 1) (G.psiB x) := by
  obtain ⟨p, hp, hl⟩ := G.psiB_spec y
  obtain ⟨q, hq, hql⟩ := G.psiB_spec x
  have := (extremal_iff X q).mp hq (e.toPath.comp p)
  rwa [Path.length_comp, Path.length_toPath, hl, hql, Nat.add_comm] at this

theorem phiA_pA {i : ℕ} (hi : i ≤ G.h) : G.phiA (G.pA i) = i := by
  obtain ⟨p, hp, hl⟩ := G.phiA_spec (G.pA i)
  obtain ⟨q, hq, hql⟩ := G.seamA_s i hi
  rw [← hl, extremal_length_eq hp hq, hql]

theorem phiB_pB {i : ℕ} (hi : i ≤ G.h) : G.phiB (G.pB i) = i := by
  obtain ⟨p, hp, hl⟩ := G.phiB_spec (G.pB i)
  obtain ⟨q, hq, hql⟩ := G.seamB_s i hi
  rw [← hl, extremal_length_eq hp hq, hql]

theorem psiA_pA {i : ℕ} (hi : i ≤ G.h) : G.psiA (G.pA i) = G.h - i := by
  obtain ⟨p, hp, hl⟩ := G.psiA_spec (G.pA i)
  obtain ⟨q, hq, hql⟩ := G.seamA_t i hi
  rw [← hl, extremal_length_eq hp hq, hql]

theorem psiB_pB {i : ℕ} (hi : i ≤ G.h) : G.psiB (G.pB i) = G.h - i := by
  obtain ⟨p, hp, hl⟩ := G.psiB_spec (G.pB i)
  obtain ⟨q, hq, hql⟩ := G.seamB_t i hi
  rw [← hl, extremal_length_eq hp hq, hql]

/-- The potential on `VG` (extremal distance from the source), glued from `A` and `B`. -/
def phiG (w : VG) : ℕ :=
  if hw : ∃ x, G.f x = w then G.phiA hw.choose
  else if hv : ∃ y, G.g y = w then G.phiB hv.choose else 0

/-- The potential on `VG` (extremal distance to the sink). -/
def psiG (w : VG) : ℕ :=
  if hw : ∃ x, G.f x = w then G.psiA hw.choose
  else if hv : ∃ y, G.g y = w then G.psiB hv.choose else 0

theorem phiG_f (x : VA) : G.phiG (G.f x) = G.phiA x := by
  have hw : ∃ x', G.f x' = G.f x := ⟨x, rfl⟩
  rw [phiG, dif_pos hw, G.f_inj hw.choose_spec]

theorem psiG_f (x : VA) : G.psiG (G.f x) = G.psiA x := by
  have hw : ∃ x', G.f x' = G.f x := ⟨x, rfl⟩
  rw [psiG, dif_pos hw, G.f_inj hw.choose_spec]

theorem phiG_g (y : VB) : G.phiG (G.g y) = G.phiB y := by
  by_cases hw : ∃ x, G.f x = G.g y
  · rw [phiG, dif_pos hw]
    obtain ⟨i, hi, hx, hy⟩ := G.cross _ _ hw.choose_spec
    rw [hx, hy, G.phiA_pA hi, G.phiB_pB hi]
  · have hv : ∃ y', G.g y' = G.g y := ⟨y, rfl⟩
    rw [phiG, dif_neg hw, dif_pos hv, G.g_inj hv.choose_spec]

theorem psiG_g (y : VB) : G.psiG (G.g y) = G.psiB y := by
  by_cases hw : ∃ x, G.f x = G.g y
  · rw [psiG, dif_pos hw]
    obtain ⟨i, hi, hx, hy⟩ := G.cross _ _ hw.choose_spec
    rw [hx, hy, G.psiA_pA hi, G.psiB_pB hi]
  · have hv : ∃ y', G.g y' = G.g y := ⟨y, rfl⟩
    rw [psiG, dif_neg hw, dif_pos hv, G.g_inj hv.choose_spec]

theorem phiG_edge (u v : VG) (e : u ⟶ v) : XLe X (G.phiG u + 1) (G.phiG v) := by
  rcases G.step u v ⟨e⟩ with ⟨x, y, ⟨e'⟩, rfl, rfl⟩ | ⟨x, y, ⟨e'⟩, rfl, rfl⟩
  · rw [G.phiG_f, G.phiG_f]; exact G.phiA_edge x y e'
  · rw [G.phiG_g, G.phiG_g]; exact G.phiB_edge x y e'

theorem psiG_edge (u v : VG) (e : u ⟶ v) : XLe X (G.psiG v + 1) (G.psiG u) := by
  rcases G.step u v ⟨e⟩ with ⟨x, y, ⟨e'⟩, rfl, rfl⟩ | ⟨x, y, ⟨e'⟩, rfl, rfl⟩
  · rw [G.psiG_f, G.psiG_f]; exact G.psiA_edge x y e'
  · rw [G.psiG_g, G.psiG_g]; exact G.psiB_edge x y e'

/-- Extremal paths of `A` from the source map to extremal paths of `VG`. -/
theorem ext_from_source (x : VA) :
    ∃ q : Path (G.f (G.pA 0)) (G.f x), ExtremalPath X q ∧ q.length = G.phiA x := by
  obtain ⟨p, -, hl⟩ := G.phiA_spec x
  obtain ⟨q, hq⟩ := lift_path G.f G.f_edge p
  refine ⟨q, (extremal_iff X q).mpr fun q' => ?_, hq.trans hl⟩
  have := pot_fwd (X := X) G.phiG G.phiG_edge q'
  rw [G.phiG_f, G.phiG_f, G.phiA_pA (Nat.zero_le _), Nat.zero_add] at this
  rwa [hq.trans hl]

/-- Extremal paths of `A` to the sink map to extremal paths of `VG`. -/
theorem ext_to_sink (x : VA) :
    ∃ q : Path (G.f x) (G.f (G.pA G.h)), ExtremalPath X q ∧ q.length = G.psiA x := by
  obtain ⟨p, -, hl⟩ := G.psiA_spec x
  obtain ⟨q, hq⟩ := lift_path G.f G.f_edge p
  refine ⟨q, (extremal_iff X q).mpr fun q' => ?_, hq.trans hl⟩
  have := pot_bwd (X := X) G.psiG G.psiG_edge q'
  rw [G.psiG_f, G.psiG_f, G.psiA_pA le_rfl, Nat.sub_self, Nat.zero_add] at this
  rwa [hq.trans hl]

/-- An extremal source-sink path of `VG` of length `h` through the image of an edge `x ⟶ y` of `A`
gives a source-sink path of `A` through this edge of length `h`. -/
theorem through_edge {x y : VA} (_e : x ⟶ y) (p0 : Path (G.f (G.pA 0)) (G.f x))
    (p0' : Path (G.f y) (G.f (G.pA G.h))) (hp0 : ExtremalPath X p0) (hp0' : ExtremalPath X p0')
    (hlen : p0.length + 1 + p0'.length = G.h) :
    ∃ (p1 : Path (G.pA 0) x) (p2 : Path y (G.pA G.h)), p1.length + 1 + p2.length = G.h := by
  obtain ⟨q1, hq1, hl1⟩ := G.ext_from_source x
  obtain ⟨q2, hq2, hl2⟩ := G.ext_to_sink y
  obtain ⟨p1, -, hp1⟩ := G.phiA_spec x
  obtain ⟨p2, -, hp2⟩ := G.psiA_spec y
  refine ⟨p1, p2, ?_⟩
  rw [hp1, hp2, ← hl1, ← hl2, ← extremal_length_eq hp0 hq1, ← extremal_length_eq hp0' hq2]
  exact hlen

/-- The distance from the source to the sink in `VG` is `h`. -/
theorem ext_seam :
    ∃ q : Path (G.f (G.pA 0)) (G.f (G.pA G.h)), ExtremalPath X q ∧ q.length = G.h := by
  obtain ⟨q, hq, hl⟩ := G.ext_from_source (G.pA G.h)
  exact ⟨q, hq, hl.trans (G.phiA_pA le_rfl)⟩

end AbsGlue

end CutGlue

end BipolarBusemann

end
