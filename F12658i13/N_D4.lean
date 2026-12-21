module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem two_block_products :
    twoBlockL * twoBlockL = (2 : ℝ) • 1 ∧ twoBlockN * twoBlockN = (2 : ℝ) • 1 ∧
    twoBlockL * twoBlockN = -(twoBlockN * twoBlockL) ∧
    twoBlockL * twoBlockN = !![0, -2; 2, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [twoBlockL, twoBlockN, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply,
      Matrix.one_apply, Matrix.neg_apply]

theorem pair_kronecker_form {ν : Type*} (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)
    (hBlock : PairBlockShape T) :
    T = pairPartReal T ⊗ₖ twoBlockL + pairPartImag T ⊗ₖ twoBlockN := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have h := hBlock a b
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.kronecker_apply, pairPartReal, pairPartImag, twoBlockL, twoBlockN] <;>
    linarith [h.1, h.2]

end F12658i13
