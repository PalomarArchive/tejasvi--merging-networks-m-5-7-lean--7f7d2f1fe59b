module

public import LTP.Kernel.Check

@[expose] public section

/-!
# Soundness of the sliced kernel checks

Kernel memory grows with the number of pairs checked inside one declaration, so a chunk `x` is split into slices:
slice `j` of width `k` takes the staircases `f` at positions `j k, …, j k + k - 1` of `chunkF a x`. The slices give the
chunk (`chunkP_of_slices`, `chunkD_of_slices`), and the chunks give the pair condition (`condPlain_of_chunks`,
`condDisjoint_of_chunks`).
-/

namespace LTP.Kernel

def sliceP (a : Nat) (den : Int) (w : List Nat → Int) (x k j : Nat) : Bool :=
  (((chunkF a x).drop (j * k)).take k).all (fun f =>
    (List.range (x + 1)).all (fun y => (chunkF a y).all (fun g => condOK den w f g)))

def sliceD (a b : Nat) (den : Int) (w : List Nat → Int) (x k j : Nat) : Bool :=
  (((chunkF a x).drop (j * k)).take k).all (fun f =>
    (List.range (x + 1)).all (fun y => (chunkF a y).all (fun g => condOKd a b den w f g)))

theorem all_of_slices {α : Type} (p : α → Bool) (k : Nat) :
    ∀ (J : Nat) (l : List α), l.length ≤ J * k → (∀ j, j < J → ((l.drop (j * k)).take k).all p = true) →
      l.all p = true
  | 0, l, hl, _ => by
    rw [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hl
    subst hl
    rfl
  | J + 1, l, hl, h => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    rw [Nat.add_mul, Nat.one_mul] at hl
    apply all_of_slices p k J (l.drop k) (by rw [List.length_drop]; omega)
    intro j hj
    rw [List.drop_drop]
    have := h (j + 1) (by omega)
    rwa [show (j + 1) * k = k + j * k by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at this

/-- One more slice: from the slices below `J` and slice `J` to the slices below `J + 1`. -/
theorem step {P : Nat → Prop} {J : Nat} (h : ∀ j, j < J → P j) (hJ : P J) : ∀ j, j < J + 1 → P j := by
  intro j hj
  by_cases h' : j < J
  · exact h j h'
  · have : j = J := by omega
    subst this
    exact hJ

theorem none_below {P : Nat → Prop} : ∀ j, j < 0 → P j := fun j hj => absurd hj (Nat.not_lt_zero j)

theorem chunkP_of_slices {a : Nat} {den : Int} {w : List Nat → Int} {x : Nat} (k J : Nat)
    (hl : (chunkF a x).length ≤ J * k) (h : ∀ j, j < J → sliceP a den w x k j = true) : chunkP a den w x = true :=
  all_of_slices _ k J _ hl h

theorem chunkD_of_slices {a b : Nat} {den : Int} {w : List Nat → Int} {x : Nat} (k J : Nat)
    (hl : (chunkF a x).length ≤ J * k) (h : ∀ j, j < J → sliceD a b den w x k j = true) :
    chunkD a b den w x = true :=
  all_of_slices _ k J _ hl h

theorem condPlain_of_chunks {a b : Nat} {den : Int} {w : List Nat → Int}
    (h : ∀ x, x < b + 2 → chunkP a den w x = true) : CondPlain a b den w := by
  intro f g hf hg hc
  obtain ⟨x, r, hx, hfe, hfm⟩ := mem_chunk_of_valid hf
  obtain ⟨y, s, hy, hge, hgm⟩ := mem_chunk_of_valid hg
  have key : condOK den w f g = true := by
    by_cases hyx : y ≤ x
    · have hch := h x hx
      unfold chunkP at hch
      have h1 := List.all_eq_true.mp hch f hfm
      have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr (by omega))
      exact List.all_eq_true.mp h2 g hgm
    · have hch := h y hy
      unfold chunkP at hch
      have h1 := List.all_eq_true.mp hch g hgm
      have h2 := List.all_eq_true.mp h1 x (List.mem_range.mpr (by omega))
      rw [LTP.Closed.condOK_comm]
      exact List.all_eq_true.mp h2 f hfm
  unfold condOK at key
  rw [hc, Bool.false_or] at key
  exact of_decide_eq_true key

theorem condDisjoint_of_chunks {a b : Nat} {den : Int} {w : List Nat → Int}
    (h : ∀ x, x < b + 2 → chunkD a b den w x = true) : CondDisjoint a b den w := by
  intro f g hf hg hc hs
  obtain ⟨x, r, hx, hfe, hfm⟩ := mem_chunk_of_valid hf
  obtain ⟨y, s, hy, hge, hgm⟩ := mem_chunk_of_valid hg
  have key : condOKd a b den w f g = true := by
    by_cases hyx : y ≤ x
    · have hch := h x hx
      unfold chunkD at hch
      have h1 := List.all_eq_true.mp hch f hfm
      have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr (by omega))
      exact List.all_eq_true.mp h2 g hgm
    · have hch := h y hy
      unfold chunkD at hch
      have h1 := List.all_eq_true.mp hch g hgm
      have h2 := List.all_eq_true.mp h1 x (List.mem_range.mpr (by omega))
      rw [condOKd_comm]
      exact List.all_eq_true.mp h2 f hfm
  unfold condOKd at key
  rw [hc, hs, Bool.false_or, Bool.false_or] at key
  exact of_decide_eq_true key

end LTP.Kernel
