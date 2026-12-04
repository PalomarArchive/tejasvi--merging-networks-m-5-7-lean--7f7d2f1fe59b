module

/-!
# Lead-pattern potentials and exact values of merging networks: `M(5, 7) = 18`, the statement

A standard comparator network on `m` lines (`LTP.Network m`) is a list of comparators `(lo, hi)` with `lo < hi < m`;
`Network.eval` applies them in order to a vector of natural numbers. `Merges a b N` says that `N` sorts every input
whose first `a` entries and whose next `b` entries are each nondecreasing. A general network (`GNetwork`) may put the
minimum on either line of a comparator and take its inputs and outputs in any order (the permutations `σ`, `ρ` of
`GMerges`). `MinMergeGen a b s` says that `s` is the least size of a general network that merges `a` and `b` inputs.
`Comparator`, `Network`, `Comparator.apply`, `Network.eval` and `Merges` are included for reference: the statement does
not use them, and `lake comparator` does not check them.

The statement below formalizes a result of the paper "Lead-pattern potentials and exact values of merging networks"
(version 5, doi:10.5281/zenodo.23756850): `LTP.KernelCerts.M_5_7`, `M(5, 7) = 18` for general networks (one of the
values of the paper's Theorem 1.1, with the reduction of its Section 9).

The definitions are copied verbatim from `LTP/Defs.lean` and `LTP/General.lean`, and the statement, with a docstring
written for this file, from `LTP/KernelCerts/M57.lean`.
-/

@[expose] public section

namespace LTP

/-- A standard comparator on `m` channels: minimum to `lo`, maximum to `hi`. -/
structure Comparator (m : Nat) where
  lo : Nat
  hi : Nat
  lt : lo < hi
  bound : hi < m

/-- A comparator network on `m` channels. Its size is its length. -/
abbrev Network (m : Nat) := List (Comparator m)

/-- Apply one comparator. -/
def Comparator.apply (c : Comparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.lo then min (v c.lo) (v c.hi) else if k = c.hi then max (v c.lo) (v c.hi) else v k

/-- Evaluate a network, first comparator first. -/
def Network.eval (N : Network m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- Nondecreasing on the channels `0, …, m-1`. -/
def Sorted (m : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j < m → v i ≤ v j

/-- The first `a` entries are nondecreasing and so are the entries `a, …, a+b-1`. -/
def TwoChain (a b : Nat) (v : Nat → Nat) : Prop :=
  (∀ i j : Nat, i ≤ j → j < a → v i ≤ v j) ∧ (∀ i j : Nat, a ≤ i → i ≤ j → j < a + b → v i ≤ v j)

/-- `N` merges `(a, b)`: it sorts every input made of two sorted chains of lengths `a` and `b`. -/
def Merges (a b : Nat) (N : Network (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (N.eval v)

/-- A permutation of the channels `0, …, m-1`, with its inverse. -/
structure Perm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hf : ∀ k, k < m → f k < m
  hg : ∀ k, k < m → g k < m
  gf : ∀ k, k < m → g (f k) = k
  fg : ∀ k, k < m → f (g k) = k

/-- A generalized comparator: minimum to `p`, maximum to `q`, in either direction. -/
structure GComparator (m : Nat) where
  p : Nat
  q : Nat
  ne : p ≠ q
  hp : p < m
  hq : q < m

/-- A general comparator network on `m` channels. Its size is its length. -/
abbrev GNetwork (m : Nat) := List (GComparator m)

def GComparator.apply (c : GComparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.p then min (v c.p) (v c.q) else if k = c.q then max (v c.p) (v c.q) else v k

def GNetwork.eval (N : GNetwork m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- `N` merges `(a, b)` with the input layout `σ` (input `k` on channel `σ k`) and the output order `ρ` (the `k`-th
smallest output on channel `ρ k`). -/
def GMerges (a b : Nat) (σ ρ : Perm (a + b)) (N : GNetwork (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (fun k => N.eval (fun c => v (σ.g c)) (ρ.f k))

/-- `s` is the least size of a general `(a, b)`-merging network (any comparator directions, input layout and output
order). -/
def MinMergeGen (a b s : Nat) : Prop :=
  (∀ σ ρ : Perm (a + b), ∀ N : GNetwork (a + b), GMerges a b σ ρ N → s ≤ N.length) ∧
  ∃ σ ρ : Perm (a + b), ∃ N : GNetwork (a + b), GMerges a b σ ρ N ∧ N.length = s

end LTP

namespace LTP.KernelCerts

/-- `M(5, 7) = 18` for general merging networks: some general network merges `5` and `7` inputs with `18`
comparators, and none with fewer. -/
theorem M_5_7 : MinMergeGen 5 7 18 := by
  sorry

end LTP.KernelCerts
