module

public import F12658i13.Defs
public import F12658i13.N_A2
public import F12658i13.N_A3
public import F12658i13.N_A4

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem aux_A5_skew (k : Fin 4) (hk : k = 0 ∨ k = 1) :
    kernelMatrix (realKernel7 k) + (kernelMatrix (realKernel7 k)).transpose = (2 : ℝ) • 1 := by
  ext a b
  have h := kernel7_skew k hk (b - a)
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_add] at h'
  simpa [kernelMatrix, realKernel7, Matrix.add_apply, Matrix.transpose_apply,
    Function.swap, Matrix.smul_apply, Matrix.one_apply, sub_eq_zero, neg_sub, eq_comm] using h'

theorem realKernel7_properties :
    (∀ k x, IsSign (realKernel7 k x)) ∧
    InputSkew realKernel7 ∧ gramSum realKernel7 = (196 : ℝ) • 1 := by
  constructor
  · intro k x
    rcases kernel7_sign k x with h | h <;> simp [IsSign, realKernel7, h]
  constructor
  · exact ⟨aux_A5_skew 0 (Or.inl rfl), aux_A5_skew 1 (Or.inr rfl)⟩
  · ext a b
    have h := total_correlation7 (b - a)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_ofNat, Int.cast_zero] at h'
    simp only [gramSum, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, gram_entry_eq_correlation]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h'
    simp only [correlation, realKernel7, Int.cast_sum, Int.cast_mul] at h'
    simpa [correlation, realKernel7, sub_eq_zero, eq_comm, add_assoc] using h'

end F12658i13
