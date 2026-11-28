module

public import Mathlib
public import BipolarBusemann.Internal.Section4.JordanPath

/-!
# Left connectivity along `β_n^L ∪ β_n` (packet B2b, Jordan fact, part 4)

* `chain_finite`: a chain of face adjacencies avoiding `P` crosses only finitely many edges, and every
  `ZMod 2`-valued function on faces which is constant across those edges takes equal values at its ends.
* `jordan_left_link_all`: the left faces of any two edges of `β_n^L ∪ β_n` are joined by such a chain
  (around each vertex of the path, the faces strictly between the incoming and the outgoing edge on the
  left are all separated by edges off the path, by simplicity).
-/

@[expose] public section

namespace BipolarBusemann

open Relation Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- `F` takes the same value on both sides of every edge of `S`. -/
def CutInv (ξ : ℤ → Step) (S : Finset ℤ) (F : ℤ → ZMod 2) : Prop :=
  ∀ s ∈ S, ∀ f g : ℤ, faceLeftOf ξ s = some f → faceRightOf ξ s = some g → F f = F g

theorem chain_finite {ξ : ℤ → Step} {P : Set ℤ} {x y : ℤ}
    (h : ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) x y) :
    ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ P) ∧ ∀ F : ℤ → ZMod 2, CutInv ξ S F → F x = F y := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, fun F _ => rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨S, hS, hF⟩ := ih
    rcases hstep with ⟨t, ht, hl, hr⟩ | ⟨t, ht, hl, hr⟩
    · refine ⟨insert t S, ?_, fun F hinv => ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ht
        · exact hS s hs
      · have h1 := hF F (fun s hs => hinv s (Finset.mem_insert_of_mem hs))
        have h2 := hinv t (Finset.mem_insert_self _ _) b c hl hr
        rw [h1, h2]
    · refine ⟨insert t S, ?_, fun F hinv => ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ht
        · exact hS s hs
      · have h1 := hF F (fun s hs => hinv s (Finset.mem_insert_of_mem hs))
        have h2 := hinv t (Finset.mem_insert_self _ _) c b hl hr
        rw [h1, h2]

theorem rtg_block {α : Type*} (N : α → α → Prop) (w z : α) (h : ReflTransGen N w z) :
    w = z ∨ ∃ y, ReflTransGen (fun d d' => N d d' ∧ d' ≠ w ∧ d' ≠ z) w y ∧ N y z := by
  have key : ∀ a, ReflTransGen N a z → a = z ∨ ∃ s y, (s = a ∨ s = w) ∧
      ReflTransGen (fun d d' => N d d' ∧ d' ≠ w ∧ d' ≠ z) s y ∧ N y z := by
    intro a ha
    induction ha using ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head a a1 hstep hrest ih =>
      by_cases h1 : a1 = z
      · subst h1
        exact Or.inr ⟨a, a, Or.inl rfl, ReflTransGen.refl, hstep⟩
      · rcases ih with ih | ⟨s, y, hs, hc, hy⟩
        · exact absurd ih h1
        · rcases hs with hs | hs
          · rw [hs] at hc
            by_cases h2 : a1 = w
            · exact Or.inr ⟨w, y, Or.inr rfl, h2 ▸ hc, hy⟩
            · exact Or.inr ⟨a, y, Or.inl rfl, ReflTransGen.head ⟨hstep, h2, h1⟩ hc, hy⟩
          · rw [hs] at hc
            exact Or.inr ⟨w, y, Or.inr rfl, hc, hy⟩
  rcases key w h with h1 | ⟨s, y, hs, hc, hy⟩
  · exact Or.inl h1
  · right
    have : s = w := by rcases hs with h | h <;> exact h
    subst this
    exact ⟨y, hc, hy⟩

section
variable {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) (n : ℤ)

include hO hV hA in
theorem jordan_left_link (m : ℤ) :
    ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ betaLSet ξ n ∪ betaVSet ξ n) ∧ ∀ F : ℤ → ZMod 2, CutInv ξ S F →
      ∀ f g : ℤ, faceLeftOf ξ (jEdge ξ n m) = some f → faceLeftOf ξ (jEdge ξ n (m + 1)) = some g →
        F f = F g := by
  classical
  obtain ⟨N, hN1, hN2, -, -⟩ := ring_exists hV (jEdge ξ n m) true
  set w : ℤ × Bool := (jEdge ξ n (m + 1), false) with hw
  set z : ℤ × Bool := (jEdge ξ n m, true) with hz
  have hxw : Quot.mk (Glue ξ) w = Quot.mk (Glue ξ) (jEdge ξ n m, true) := by
    rw [hw]
    show Quot.mk (Glue ξ) (jEdge ξ n (m + 1), false) = _
    rw [jEdge_tail hO hV n, jEdge_head hO hV n]
  have hch := hN2 w z hxw rfl
  -- darts at the vertex other than `w`, `z` are off the path
  have hoff : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (jEdge ξ n m, true) →
      d ≠ w → d ≠ z → d.1 ∉ betaLSet ξ n ∪ betaVSet ξ n := by
    intro d hd hdw hdz hmem
    obtain ⟨m', hm'⟩ := (mem_jEdge_range hO hV n).mp hmem
    obtain ⟨t, b⟩ := d
    simp only at hm'
    subst hm'
    have hx : Quot.mk (Glue ξ) (jEdge ξ n m, true) = jVtx ξ n (m + 1) := jEdge_head hO hV n m
    cases b
    · rw [jEdge_tail hO hV n] at hd
      have := jVtx_inj hO hV n hA (hd.trans hx)
      subst this
      exact hdw rfl
    · rw [jEdge_head hO hV n] at hd
      have := jVtx_inj hO hV n hA (hd.trans hx)
      have : m' = m := by omega
      subst this
      exact hdz rfl
  rcases rtg_block N w z hch with hwz | ⟨y, hc, hy⟩
  · exact absurd (congrArg Prod.snd hwz) (by simp [hw, hz])
  · -- claim along the chain
    have claim : ∀ y', ReflTransGen (fun d d' => N d d' ∧ d' ≠ w ∧ d' ≠ z) w y' →
        ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ betaLSet ξ n ∪ betaVSet ξ n) ∧ ∀ F : ℤ → ZMod 2,
          CutInv ξ S F → ∀ f f' : ℤ, dartLeftFace ξ w = some f → dartLeftFace ξ y' = some f' →
            F f = F f' := by
      intro y' hy'
      induction hy' with
      | refl =>
        refine ⟨∅, by simp, fun F _ f f' h1 h2 => ?_⟩
        rw [h1] at h2; rw [Option.some.inj h2]
      | @tail b c _ hstep ih =>
        obtain ⟨hNbc, hcw, hcz⟩ := hstep
        obtain ⟨S, hS, hF⟩ := ih
        obtain ⟨hbv, hcv, g, hg1, hg2⟩ := hN1 b c hNbc
        have hcP := hoff c (hcv.trans (by rfl)) hcw hcz
        refine ⟨insert c.1 S, ?_, fun F hinv f f' h1 h2 => ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact hcP
          · exact hS s hs
        · have e1 := hF F (fun s hs => hinv s (Finset.mem_insert_of_mem hs)) f g h1 hg1
          obtain ⟨t, bb⟩ := c
          cases bb
          · have e2 := hinv t (Finset.mem_insert_self _ _) f' g h2 hg2
            rw [e1, e2]
          · have e2 := hinv t (Finset.mem_insert_self _ _) g f' hg2 h2
            rw [e1, e2]
    obtain ⟨S, hS, hF⟩ := claim y hc
    refine ⟨S, hS, fun F hinv f g hf hg => ?_⟩
    obtain ⟨-, -, f1, hf1, hf2⟩ := hN1 y z hy
    have h3 := hF F hinv g f1 hg hf1
    have hf3 : f1 = f := by
      have : dartRightFace ξ z = some f := hf
      rw [hf2] at this; exact Option.some.inj this
    rw [h3, hf3]

include hO hV hA in
theorem jordan_left_link_nat (i : ℤ) (d : ℕ) :
    ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ betaLSet ξ n ∪ betaVSet ξ n) ∧ ∀ F : ℤ → ZMod 2, CutInv ξ S F →
      ∀ f g : ℤ, faceLeftOf ξ (jEdge ξ n i) = some f → faceLeftOf ξ (jEdge ξ n (i + d)) = some g →
        F f = F g := by
  classical
  induction d with
  | zero =>
    refine ⟨∅, by simp, fun F _ f g hf hg => ?_⟩
    simp only [Nat.cast_zero, add_zero] at hg
    rw [hf] at hg; rw [Option.some.inj hg]
  | succ d ih =>
    obtain ⟨S, hS, hF⟩ := ih
    obtain ⟨S', hS', hF'⟩ := jordan_left_link hO hV hA n (i + d)
    refine ⟨S ∪ S', ?_, fun F hinv f g hf hg => ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact hS s h
      · exact hS' s h
    · obtain ⟨h, hh⟩ := faceLeftOf_exists hV (jEdge ξ n (i + d))
      have e1 := hF F (fun s hs => hinv s (Finset.mem_union_left _ hs)) f h hf hh
      have e2 := hF' F (fun s hs => hinv s (Finset.mem_union_right _ hs)) h g hh
        (by rw [show i + ((d + 1 : ℕ) : ℤ) = i + d + 1 by push_cast; ring] at hg; exact hg)
      rw [e1, e2]

include hO hV hA in
theorem jordan_left_link_all (i j : ℤ) :
    ∃ S : Finset ℤ, (∀ s ∈ S, s ∉ betaLSet ξ n ∪ betaVSet ξ n) ∧ ∀ F : ℤ → ZMod 2, CutInv ξ S F →
      ∀ f g : ℤ, faceLeftOf ξ (jEdge ξ n i) = some f → faceLeftOf ξ (jEdge ξ n j) = some g →
        F f = F g := by
  rcases le_total i j with h | h
  · obtain ⟨S, hS, hF⟩ := jordan_left_link_nat hO hV hA n i (j - i).toNat
    refine ⟨S, hS, fun F hinv f g hf hg => hF F hinv f g hf ?_⟩
    rw [show i + (((j - i).toNat : ℕ) : ℤ) = j by omega]; exact hg
  · obtain ⟨S, hS, hF⟩ := jordan_left_link_nat hO hV hA n j (i - j).toNat
    refine ⟨S, hS, fun F hinv f g hf hg => (hF F hinv g f hg ?_).symm⟩
    rw [show j + (((i - j).toNat : ℕ) : ℤ) = i by omega]; exact hf

end

end BipolarBusemann

end
