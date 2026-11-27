module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.GeoAcyc
public import BipolarBusemann.Internal.KMSW.KMapStep

/-!
# Stage embedding across starts: the relation `Emb` and its base case (packet LL-B1)

For a reachable state `s` (the stage from the start `a`) and a reachable state `S` (the stage from an
earlier start `a' ≤ a`, run for the same steps), `Emb s S π ψ` records that `s` embeds into `S`: an edge
map `π` and a vertex map `ψ` such that the upper-left boundary of `s` is a suffix of that of `S`, the
upper-right boundary of `s` is a prefix of that of `S`, the faces of `s` are the last faces of `S` (up
to `π`), and edge records correspond via `ψ`.  The relation is preserved by every step (files
`EmbEast`, `EmbFace`).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The dart map induced by an edge map. -/
def pD (π : ℕ → ℕ) (d : ℕ) : ℕ := 2 * π (d / 2) + d % 2

theorem pD_fwd (π : ℕ → ℕ) (e : ℕ) : pD π (2 * e) = 2 * π e := by
  unfold pD; simp

theorem pD_bwd (π : ℕ → ℕ) (e : ℕ) : pD π (2 * e + 1) = 2 * π e + 1 := by
  unfold pD
  have h1 : (2 * e + 1) / 2 = e := by omega
  have h2 : (2 * e + 1) % 2 = 1 := by omega
  rw [h1, h2]

theorem pD_div (π : ℕ → ℕ) (d : ℕ) : pD π d / 2 = π (d / 2) := by
  unfold pD; omega

theorem pD_mod (π : ℕ → ℕ) (d : ℕ) : pD π d % 2 = d % 2 := by
  unfold pD; omega

theorem pD_xor1 (π : ℕ → ℕ) (d : ℕ) : pD π (d ^^^ 1) = pD π d ^^^ 1 := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [xor1_even, pD_bwd, pD_fwd, xor1_even]
  · rw [xor1_odd, pD_fwd, pD_bwd, xor1_odd]

theorem pD_lt {π : ℕ → ℕ} {n N : ℕ} (h : ∀ e < n, π e < N) {d : ℕ} (hd : d < 2 * n) :
    pD π d < 2 * N := by
  have := h (d / 2) (by omega)
  unfold pD; omega

theorem pD_congr {π π' : ℕ → ℕ} {n : ℕ} (h : ∀ e < n, π' e = π e) {d : ℕ} (hd : d < 2 * n) :
    pD π' d = pD π d := by
  unfold pD; rw [h (d / 2) (by omega)]

/-- Apply an edge map to both boundaries of a face. -/
def mapFace (π : ℕ → ℕ) (rl : List ℕ × List ℕ) : List ℕ × List ℕ := (rl.1.map π, rl.2.map π)

/-- `s` embeds into `S` along the edge map `π` and the vertex map `ψ`. -/
structure Emb (s S : KState) (π ψ : ℕ → ℕ) : Prop where
  ul : ∃ P, S.UL = P ++ s.UL.map π
  ur : ∃ Q, S.UR = s.UR.map π ++ Q
  faces : ∃ F, S.faces = F ++ s.faces.map (mapFace π)
  lt : ∀ e < s.E.length, π e < S.E.length
  tail : ∀ e < s.E.length, (S.edge (π e)).tail = ψ (s.edge e).tail
  head : ∀ e < s.E.length, (S.edge (π e)).head = ψ (s.edge e).head
  pres : ∀ e < s.E.length, (s.edge e).missing = false → (S.edge (π e)).missing = false

/-- The local part of an embedding: what is needed to transport the structure at the vertices not on the
outer cycle.  The faces of `s` are mapped to a contiguous block of faces of `S` (possibly with extra faces
before and after). -/
structure Loc (s S : KState) (π ψ : ℕ → ℕ) : Prop where
  faces : ∃ F G, S.faces = F ++ (s.faces.map (mapFace π) ++ G)
  lt : ∀ e < s.E.length, π e < S.E.length
  tail : ∀ e < s.E.length, (S.edge (π e)).tail = ψ (s.edge e).tail
  head : ∀ e < s.E.length, (S.edge (π e)).head = ψ (s.edge e).head
  pres : ∀ e < s.E.length, (s.edge e).missing = false → (S.edge (π e)).missing = false

theorem Emb.loc {s S : KState} {π ψ : ℕ → ℕ} (h : Emb s S π ψ) : Loc s S π ψ := by
  obtain ⟨F, hF⟩ := h.faces
  exact ⟨⟨F, [], by rw [hF]; simp⟩, h.lt, h.tail, h.head, h.pres⟩

/-- The base case: the initial state embeds into every reachable state, sending the initial edge to the
active edge. -/
theorem Emb.init {T : KState} (hT : Good T) :
    Emb KState.init T (fun _ => T.active) (fun v => if v = 0 then (T.edge T.active).tail else (T.edge T.active).head) := by
  have hw := hT.inv.wf
  have hne := hw.ne
  have hact : T.active ∈ T.UL := hw.active_mem
  have hlt : T.active < T.E.length := hw.lt _ (by simp [hact])
  have hUL : T.UL = T.UL.dropLast ++ [T.active] := by
    unfold active
    rw [List.getLast?_eq_getLast_of_ne_nil hne]
    simp [List.dropLast_append_getLast hne]
  refine ⟨⟨T.UL.dropLast, by simpa [KState.init] using hUL⟩, ⟨T.UR, by simp [KState.init]⟩,
    ⟨T.faces, by simp [KState.init]⟩, ?_, ?_, ?_, ?_⟩
  · intro e he; exact hlt
  · intro e he
    have : e = 0 := by simpa [KState.init] using he
    subst this
    simp [KState.init, edge_def]
  · intro e he
    have : e = 0 := by simpa [KState.init] using he
    subst this
    simp [KState.init, edge_def]
  · intro e he _
    exact hw.ul _ hact

theorem edge_of_E_append (s s' : KState) (l : List ERec) (h : s'.E = s.E ++ l) {f : ℕ}
    (hf : f < s.E.length) : s'.edge f = s.edge f := by
  rw [edge_def, edge_def, h, List.getElem?_append_left hf]

theorem edge_of_E_append_new (s s' : KState) (l : List ERec) (h : s'.E = s.E ++ l) {i : ℕ}
    (hi : i < l.length) : s'.edge (s.E.length + i) = l[i] := by
  rw [edge_def, h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [hi]

/-- The active edge of the larger state is the image of the active edge. -/
theorem Emb.active_eq {s S : KState} {π ψ : ℕ → ℕ} (hs : WfP s) (h : Emb s S π ψ) :
    S.active = π s.active := by
  obtain ⟨P, hP⟩ := h.ul
  unfold active
  rw [hP, List.getLast?_append, List.getLast?_map]
  have : s.UL.getLast? ≠ none := by
    rw [Ne, List.getLast?_eq_none_iff]; exact hs.ne
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp this
  simp [ha]

theorem mapFace_congr {π π' : ℕ → ℕ} {n : ℕ} (hπ : ∀ e < n, π' e = π e) {faces : List (List ℕ × List ℕ)}
    (hf : ∀ rl ∈ faces, ∀ e ∈ rl.1 ++ rl.2, e < n) : faces.map (mapFace π') = faces.map (mapFace π) := by
  apply List.map_congr_left
  intro rl hrl
  have := hf rl hrl
  simp only [mapFace, Prod.mk.injEq]
  constructor
  · apply List.map_congr_left; intro e he; exact hπ e (this e (by simp [he]))
  · apply List.map_congr_left; intro e he; exact hπ e (this e (by simp [he]))

theorem map_congr_lt {π π' : ℕ → ℕ} {n : ℕ} (hπ : ∀ e < n, π' e = π e) {l : List ℕ}
    (hl : ∀ e ∈ l, e < n) : l.map π' = l.map π :=
  List.map_congr_left (fun e he => hπ e (hl e he))

end KState

end BipolarBusemann

end
