module

public import F12658i13.Defs
public import F12658i13.N_B1
public import F12658i13.N_B2

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem aux_B4_gram_transpose {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) :
    (kernelMatrix f).transpose * kernelMatrix f = kernelMatrix f * (kernelMatrix f).transpose := by
  rw [kernel_transpose]
  exact (kernel_commute (fun t => f (-t)) f).eq

theorem construction_gram_diagonal {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (i : Fin 4) :
    blockAt (constructionH f * (constructionH f).transpose) i i = gramSum f := by
  let M : Matrix (Fin 4) (Fin 4) (Matrix G G ℝ) :=
    !![ kernelMatrix (f 0), kernelMatrix (f 1) * reversal G, kernelMatrix (f 2) * reversal G, kernelMatrix (f 3) * reversal G;
       -(kernelMatrix (f 1) * reversal G), kernelMatrix (f 0), -((kernelMatrix (f 3)).transpose * reversal G), (kernelMatrix (f 2)).transpose * reversal G;
       -(kernelMatrix (f 2) * reversal G), (kernelMatrix (f 3)).transpose * reversal G, kernelMatrix (f 0), -((kernelMatrix (f 1)).transpose * reversal G);
       -(kernelMatrix (f 3) * reversal G), -((kernelMatrix (f 2)).transpose * reversal G), (kernelMatrix (f 1)).transpose * reversal G, kernelMatrix (f 0)]
  have hH : constructionH f = Matrix.compRingEquiv (Fin 4) G ℝ M := rfl
  have hT : ((Matrix.compRingEquiv (Fin 4) G ℝ) M).transpose =
      (Matrix.compRingEquiv (Fin 4) G ℝ) (M.transpose.map (·.transpose)) := rfl
  rw [hH, hT, ← map_mul]
  change (M * (M.transpose.map (·.transpose))) i i = gramSum f
  have hr (X : Matrix G G ℝ) : reversal G * (reversal G * X) = X := by
    rw [← Matrix.mul_assoc, (reversal_involutive G).2, Matrix.one_mul]
  fin_cases i <;> simp [M, Matrix.mul_apply, Fin.sum_univ_succ, gramSum,
    Matrix.transpose_neg, neg_mul, mul_neg, (reversal_involutive G).1, Matrix.mul_assoc, hr,
    aux_B4_gram_transpose]
  all_goals abel

end F12658i13
