/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Geodesic.IsDartPathFromTo
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic

/-!
# Dart paths and quiver paths (packet CG1, part 1)

Dictionary between the frozen dart-list paths `IsDartPathFromTo` and quiver paths in the vertex
quiver `mapQuiver M`:

* `CutGlue.isDartPathFromTo_append_iff`: concatenation and splitting of dart paths;
* `CutGlue.exists_path_of_dartPath`: a dart path gives a quiver path of the same length;
* `CutGlue.exists_dartPath_of_path`: a quiver path gives a dart path of the same length.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem head_eq_tail_iff (M : DirectedMapWithMissing (Fin N)) (x y : Fin N) :
    M.rot.SameCycle (M.edgeInv x) y ↔ dartHeadVertex M x = dartTailVertex M y :=
  (Quotient.eq (r := Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot)).symm

theorem isDartPathFromTo_append_iff (s t : MapVertex M) (P₁ P₂ : List (Fin N)) :
    IsDartPathFromTo M s t (P₁ ++ P₂) ↔
      ∃ v, IsDartPathFromTo M s v P₁ ∧ IsDartPathFromTo M v t P₂ := by
  constructor
  · rintro ⟨⟨hpres, hchain⟩, hhead, hlast, hnil⟩
    rw [List.isChain_append] at hchain
    obtain ⟨hc1, hc2, hc12⟩ := hchain
    have hp1 : ∀ d ∈ P₁, ¬ M.missing d ∧ M.tail d := fun d hd => hpres d (List.mem_append_left _ hd)
    have hp2 : ∀ d ∈ P₂, ¬ M.missing d ∧ M.tail d := fun d hd => hpres d (List.mem_append_right _ hd)
    cases P₂ with
    | nil =>
      refine ⟨t, ⟨⟨hp1, hc1⟩, ?_, ?_, ?_⟩, ⟨⟨hp2, hc2⟩, by simp, by simp, fun _ => rfl⟩⟩
      · simpa using hhead
      · simpa using hlast
      · intro h1; exact hnil (by simp [h1])
    | cons d P₂' =>
      refine ⟨dartTailVertex M d, ⟨⟨hp1, hc1⟩, ?_, ?_, ?_⟩,
        ⟨⟨hp2, hc2⟩, by simp, ?_, fun h => by simp at h⟩⟩
      · intro d' hd'
        cases P₁ with
        | nil => simp at hd'
        | cons a l => exact hhead d' (by simpa using hd')
      · intro x hx
        have := hc12 x hx d (by simp)
        exact (head_eq_tail_iff M x d).mp this
      · intro h1
        subst h1
        simpa using (hhead d (by simp)).symm
      · intro x hx
        apply hlast x
        rw [List.getLast?_append]
        simpa using hx
  · rintro ⟨v, ⟨⟨hp1, hc1⟩, hh1, hl1, hn1⟩, ⟨⟨hp2, hc2⟩, hh2, hl2, hn2⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hp1 d h
      · exact hp2 d h
    · rw [List.isChain_append]
      refine ⟨hc1, hc2, fun x hx y hy => ?_⟩
      rw [head_eq_tail_iff]
      rw [hl1 x hx, hh2 y hy]
    · intro d hd
      cases P₁ with
      | nil =>
        rw [List.nil_append] at hd
        rw [hn1 rfl]
        exact hh2 d hd
      | cons a l => exact hh1 d (by simpa using hd)
    · intro d hd
      cases P₂ with
      | nil =>
        rw [List.append_nil] at hd
        rw [← hn2 rfl]
        exact hl1 d hd
      | cons a l =>
        apply hl2 d
        rw [List.getLast?_append] at hd
        simpa using hd
    · intro h
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
      rw [hn1 h1, hn2 h2]

/-- A single dart is a dart path from its tail vertex to its head vertex. -/
theorem isDartPathFromTo_single (d : Fin N) (hm : ¬ M.missing d) (ht : M.tail d) :
    IsDartPathFromTo M (dartTailVertex M d) (dartHeadVertex M d) [d] :=
  ⟨⟨by simpa using ⟨hm, ht⟩, by simp⟩, by simp, by simp, by simp⟩

theorem exists_path_of_dartPath :
    ∀ (P : List (Fin N)) (s t : MapVertex M), IsDartPathFromTo M s t P →
      ∃ p : Quiver.Path s t, p.length = P.length
  | [], s, t, h => by
    have := h.2.2.2 rfl
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | d :: P', s, t, h => by
    have h' : IsDartPathFromTo M s t ([d] ++ P') := by simpa using h
    obtain ⟨v, h1, h2⟩ := (isDartPathFromTo_append_iff s t [d] P').mp h'
    obtain ⟨hpres, -⟩ := h1.1
    have hd := hpres d (by simp)
    have hs : dartTailVertex M d = s := h1.2.1 d (by simp)
    have hv : dartHeadVertex M d = v := h1.2.2.1 d (by simp)
    subst hs hv
    obtain ⟨p, hp⟩ := exists_path_of_dartPath P' _ t h2
    let a : dartTailVertex M d ⟶ dartHeadVertex M d := ⟨⟨d, hd⟩, rfl, rfl⟩
    refine ⟨a.toPath.comp p, ?_⟩
    simp [hp, Quiver.Path.length_comp, add_comm]

theorem exists_dartPath_of_path {s t : MapVertex M} (p : Quiver.Path s t) :
    ∃ P : List (Fin N), IsDartPathFromTo M s t P ∧ P.length = p.length := by
  induction p with
  | nil => exact ⟨[], ⟨⟨by simp, by simp⟩, by simp, by simp, fun _ => rfl⟩, rfl⟩
  | @cons b c p e ih =>
    obtain ⟨P, hP, hl⟩ := ih
    refine ⟨P ++ [e.1.1], ?_, by simp [hl]⟩
    rw [isDartPathFromTo_append_iff]
    refine ⟨b, hP, ?_⟩
    have := isDartPathFromTo_single (M := M) e.1.1 e.1.2.1 e.1.2.2
    rwa [e.2.1, e.2.2] at this

end CutGlue

end BipolarBusemann
