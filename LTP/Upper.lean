module

public import LTP.Batcher

@[expose] public section

/-!
# Upper bounds: Batcher's networks, checked by the kernel

For each pair, `batcher a b` merges (checked on the grid inputs by `decide +kernel`, without `native_decide`) and has
Batcher's size `C(a, b)` (`batcherC`), which equals the lower bound.
-/

namespace LTP.Upper

theorem upper_4_10 : ∃ N : Network (4 + 10), Merges 4 10 N ∧ N.length = 22 :=
  ⟨batcher 4 10, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_4_14 : ∃ N : Network (4 + 14), Merges 4 14 N ∧ N.length = 30 :=
  ⟨batcher 4 14, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_5_10 : ∃ N : Network (5 + 10), Merges 5 10 N ∧ N.length = 25 :=
  ⟨batcher 5 10, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_5_11 : ∃ N : Network (5 + 11), Merges 5 11 N ∧ N.length = 27 :=
  ⟨batcher 5 11, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_5_12 : ∃ N : Network (5 + 12), Merges 5 12 N ∧ N.length = 29 :=
  ⟨batcher 5 12, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_5_7 : ∃ N : Network (5 + 7), Merges 5 7 N ∧ N.length = 18 :=
  ⟨batcher 5 7, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_6_8 : ∃ N : Network (6 + 8), Merges 6 8 N ∧ N.length = 22 :=
  ⟨batcher 6 8, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_6_9 : ∃ N : Network (6 + 9), Merges 6 9 N ∧ N.length = 25 :=
  ⟨batcher 6 9, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_6_10 : ∃ N : Network (6 + 10), Merges 6 10 N ∧ N.length = 27 :=
  ⟨batcher 6 10, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_7_9 : ∃ N : Network (7 + 9), Merges 7 9 N ∧ N.length = 27 :=
  ⟨batcher 7 9, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_4_18 : ∃ N : Network (4 + 18), Merges 4 18 N ∧ N.length = 38 :=
  ⟨batcher 4 18, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_5_15 : ∃ N : Network (5 + 15), Merges 5 15 N ∧ N.length = 35 :=
  ⟨batcher 5 15, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩
theorem upper_8_9 : ∃ N : Network (8 + 9), Merges 8 9 N ∧ N.length = 29 :=
  ⟨batcher 8 9, merges_of_mergesGridL (by decide +kernel), by decide +kernel⟩

/-- The sizes above are Batcher's `C(a, b)`. -/
theorem sizes_are_batcherC :
    batcherC 14 4 10 = 22 ∧ batcherC 18 4 14 = 30 ∧ batcherC 15 5 10 = 25 ∧ batcherC 16 5 11 = 27 ∧
    batcherC 17 5 12 = 29 ∧ batcherC 12 5 7 = 18 ∧ batcherC 14 6 8 = 22 ∧ batcherC 15 6 9 = 25 ∧
    batcherC 16 6 10 = 27 ∧ batcherC 16 7 9 = 27 ∧ batcherC 22 4 18 = 38 ∧ batcherC 20 5 15 = 35 ∧
    batcherC 17 8 9 = 29 := by
  decide

end LTP.Upper
