module

public import LTP.Closed.ChunkP

@[expose] public section

/-!
# Chunk checks written for kernel evaluation

Used by the kernel-only checks of two certificates (LTP/KernelCerts). Chunk `x` tests every staircase `f` with first
entry `x` against every `g` with first entry `y ≤ x`; unlike `checkChunkPW` and `checkChunk1W`, the `g` are
enumerated by their first entry, so no staircase is visited only to be filtered out.
-/

namespace LTP.Kernel

def chunkP (a : Nat) (den : Int) (w : List Nat → Int) (x : Nat) : Bool :=
  (chunkF a x).all (fun f => (List.range (x + 1)).all (fun y => (chunkF a y).all (fun g => condOK den w f g)))

def chunkD (a b : Nat) (den : Int) (w : List Nat → Int) (x : Nat) : Bool :=
  (chunkF a x).all (fun f => (List.range (x + 1)).all (fun y => (chunkF a y).all (fun g => condOKd a b den w f g)))

end LTP.Kernel
