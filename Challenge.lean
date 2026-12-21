module

public import Mathlib

@[expose] public section

namespace F12658i13

def QuaternaryConference (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ a, U a a = 0) ∧
  (∀ a b, a ≠ b → U a b = 1 ∨ U a b = -1 ∨ U a b = Complex.I ∨ U a b = -Complex.I) ∧
  U.transpose = -U ∧ U * U.conjTranspose = (n - 1 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem op_R1 : ∃ U : Matrix (Fin 98) (Fin 98) ℂ, QuaternaryConference 98 U := by
  sorry

end F12658i13
