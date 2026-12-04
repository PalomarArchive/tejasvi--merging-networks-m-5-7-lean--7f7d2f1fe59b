module

public import LTP.Chunked

@[expose] public section

/-!
# Weights as a search tree in data

A weight function written as nested `if c < k` in a function body makes the kernel copy the whole body at every call
(the argument is substituted everywhere in it). Stored as an inductive tree and read through the recursor, a lookup
only walks one path of the tree. The kernel-only proof of Theorem 7.6 (`LTP.Closed.M5K`) and the kernel-only checks
of two certificates (LTP/KernelCerts) read their weights this way.
-/

namespace LTP.Kernel

inductive WTree where
  | nil
  | leaf (c : Nat) (w : Int)
  | node (k : Nat) (l r : WTree)

/-- The weight stored for code `c` (0 if none): keys `< k` are in `l`, the others in `r`. -/
noncomputable def WTree.find (c : Nat) (t : WTree) : Int :=
  WTree.rec (motive := fun _ => Int) 0 (fun k w => if c = k then w else 0) (fun k _ _ fl fr => if c < k then fl else fr) t

end LTP.Kernel
