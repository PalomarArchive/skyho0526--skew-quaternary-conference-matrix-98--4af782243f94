module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem total_correlation7 (d : Plane7) :
    (∑ k : Fin 4, correlation (kernel7 k) d) = if d = 0 then 196 else 0 := by
  have h : ∀ d : Plane7, (∑ k : Fin 4, correlation (kernel7 k) d) = if d = 0 then 196 else 0 := by
    decide +kernel
  exact h d

end F12658i13
