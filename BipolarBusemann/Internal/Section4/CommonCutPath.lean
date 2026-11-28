module

public import Mathlib
public import BipolarBusemann.Internal.Section4.QEmb
public import BipolarBusemann.Internal.Section4.BR2QRestr

/-!
# Vertex-preserving path lifting through quiver embeddings (packet B6b)

Generic lemmas for the transfer of "every path from `a` to a far vertex visits `c`" statements:

* `QEmb.mem_mapPath_vertices`: the vertices of the image of a path are the images of its vertices;
* `QEmb.lift_path_mem`: a path from `e.f a` lifts to a path from `a` whose vertices map into the vertices
  of the original path;
* `RestrQ.lift_path_mem`: a path of `V` from a point of an out-closed set lifts to the restriction, with
  the same vertices.

Every carrier is named explicitly (ERRATA R6).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open Quiver

namespace QEmb

variable {V W : Type*} [Quiver V] [Quiver W]

theorem vertices_mapPath (e : QEmb V W) {a b : V} (p : Path a b) :
    (e.mapPath p).vertices = p.vertices.map e.f := by
  induction p with
  | nil => rfl
  | cons p x ih =>
    simp only [mapPath, Path.vertices_cons, List.concat_eq_append, List.map_append, ih]
    rfl

/-- Every path from `e.f a` lifts to a path from `a`; the lifted path's vertices map into the original's. -/
theorem lift_path_mem (e : QEmb V W) (a : V) {w : W} (q : Path (e.f a) w) :
    ∃ (b : V) (_ : e.f b = w) (p : Path a b), ∀ x ∈ p.vertices, e.f x ∈ q.vertices := by
  induction q with
  | nil => exact ⟨a, rfl, .nil, by simp⟩
  | @cons c d q x ih =>
    obtain ⟨b, hb, p, hp⟩ := ih
    subst hb
    obtain ⟨b', hb'⟩ := e.surj_inc d ⟨e.f b, Or.inr ⟨x⟩⟩
    subst hb'
    refine ⟨b', rfl, p.cons ((e.hom b b').symm x), fun y hy => ?_⟩
    rw [Path.mem_vertices_cons] at hy ⊢
    rcases hy with hy | rfl
    · exact Or.inl (hp y hy)
    · exact Or.inr rfl

/-- `lift_path_mem` with the start given up to an equation. -/
theorem lift_path_mem' (e : QEmb V W) {a : V} {a' w : W} (h : e.f a = a') (q : Path a' w) :
    ∃ (b : V) (_ : e.f b = w) (p : Path a b), ∀ x ∈ p.vertices, e.f x ∈ q.vertices := by
  subst h
  exact e.lift_path_mem a q

end QEmb

namespace RestrQ

variable {V : Type*} [Quiver V] {P : ∀ {a b : V}, (a ⟶ b) → Prop} {S : Set V}

/-- A path of `V` from a point of the out-closed set `S` lifts to `RestrQ V P` with the same vertices. -/
theorem lift_path_mem (hS : OutClosedRestr P S) {a : V} (ha : a ∈ S) {b : V} (q : Path a b) :
    ∃ p : Path (mk P a) (mk P b), b ∈ S ∧ ∀ x ∈ (show List V from p.vertices), x ∈ q.vertices := by
  induction q with
  | nil => exact ⟨.nil, ha, by intro x hx; have : x ∈ ([a] : List V) := hx; simpa using this⟩
  | @cons c d q x ih =>
    obtain ⟨p, hc, hp⟩ := ih
    obtain ⟨hP, hd⟩ := hS c hc d x
    refine ⟨p.cons (Subtype.mk x hP : (mk P c) ⟶ (mk P d)), hd, fun y hy => ?_⟩
    have hy' : y ∈ (show List V from p.vertices) ∨ y = d := by
      have := (Path.mem_vertices_cons p (Subtype.mk x hP : (mk P c) ⟶ (mk P d))).1 hy
      exact this
    rw [Path.mem_vertices_cons]
    rcases hy' with hy' | rfl
    · exact Or.inl (hp y hy')
    · exact Or.inr rfl

end RestrQ

end BipolarBusemann.Internal.Section4

end
