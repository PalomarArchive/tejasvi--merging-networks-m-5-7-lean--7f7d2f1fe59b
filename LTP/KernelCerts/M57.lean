module

public import LTP.KernelCerts.D_M5_7
public import LTP.Upper
public import LTP.General

@[expose] public section

/-!
# `M(5, 7) = 18` without `native_decide`

The theorem `M_5_7` is copied from `LTP/KernelCerts/Values.lean` of the Lean record, which also states `M(4, 10) = 22`
from `LTP/KernelCerts/M4_10.lean`, not in this repository.
-/

namespace LTP.KernelCerts

/-- `M(5, 7) = 18`, also for general merging networks. -/
theorem M_5_7 : MinMergeGen 5 7 18 := minMerge_iff_gen.mp ⟨D_M5_7.merge_lower, Upper.upper_5_7⟩

end LTP.KernelCerts
