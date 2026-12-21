module

public import F12658i13.Defs
public import F12658i13.N_A1

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem kernel7_sign (k : Fin 4) (x : Plane7) : IsSign (kernel7 k x) := by
  unfold IsSign
  rcases x with ⟨a, b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide +kernel

theorem kernel7_skew (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Plane7) :
    kernel7 k x + kernel7 k (-x) = if x = 0 then 2 else 0 := by
  rcases hk with rfl | rfl <;> rcases x with ⟨a, b⟩ <;>
    fin_cases a <;> fin_cases b <;> decide +kernel

end F12658i13
